#!/usr/bin/env python3
"""Lookup, remote sync and table export for the bundled Teochew homophone lexicon.

Commands: lookup / scan / validate (read-only), sync (updates assets/lexicon.txt
from the upstream GitHub file), table (renders references/lexicon-table.md).
Python 3 standard library only. Only sync touches the network.
"""

import argparse
from collections import Counter, defaultdict
from datetime import datetime, timezone
import hashlib
import json
import os
import re
from pathlib import Path
import sys
import tempfile
import urllib.error
import urllib.parse
import urllib.request


ROOT = Path(__file__).resolve().parents[1]
LEXICON = ROOT / "assets" / "lexicon.txt"            # 基线词表，由 sync 与上游保持一致
LOCAL = ROOT / "assets" / "lexicon.local.txt"        # 可选：用户本地补充，sync 不会触碰
PREV = ROOT / "assets" / "lexicon.prev.txt"          # 上一次 sync 覆盖前的备份
META = ROOT / "assets" / "lexicon.meta.json"
TABLE = ROOT / "references" / "lexicon-table.md"

DEFAULT_URL = ("https://github.com/p1an-lin-jung/teochew-g2p/blob/master/"
               "pypengim/data/word_dict/homophone_substitution.txt")
DOC_URL = ("https://github.com/p1an-lin-jung/teochew-g2p/blob/master/doc/pain_kuan.md")
DOC = ROOT / "references" / "painkuan-zi-table.md"   # painkuan 正字用字表（上游原文副本）
ALLOWED_HOSTS = {"github.com", "raw.githubusercontent.com"}
MAX_BYTES = 2_000_000


# ---------------------------------------------------------------- parsing

def parse_rows(text, label):
    """Return [(raw_line, (original, canonical, teochew, gloss))]; raise ValueError on bad rows."""
    rows, errors = [], []
    for number, raw in enumerate(text.splitlines(), 1):
        if not raw.strip() or raw.lstrip().startswith("%"):
            continue
        fields = raw.split("#")
        if len(fields) != 4 or any(not field.strip() for field in fields):
            errors.append(f"{label} 第 {number} 行：需要四个非空字段，使用三个 # 分隔")
            continue
        # 读取时统一写法，不改词表原文：
        # 1. 正字、潮拼两栏的全角竖线是 | 的笔误，改为半角（释义栏不动）；
        # 2. 上游拼音在 m / n / ng 声母后加了鼻化韵 n（man1），本项目不用，统一为 ma1。
        unified = [project_pinyin(field.replace("｜", "|")) for field in fields[1:3]]
        if unified != fields[1:3]:
            fields[1:3] = unified
            raw = "#".join(fields)
        original, canonical, teochew, _ = fields
        if original != original.strip():
            errors.append(f"{label} 第 {number} 行：原写法首尾不应含空白")
            continue
        bad = False
        for name, field in (("正字", canonical), ("潮拼", teochew)):
            if any(not part.strip() for part in field.split("|")):
                errors.append(f"{label} 第 {number} 行：{name}字段含空备选项")
                bad = True
        if not bad:
            rows.append((raw.rstrip(), tuple(field.strip() for field in fields)))
    if not rows and not errors:
        errors.append(f"{label}：未找到有效词条")
    if errors:
        raise ValueError("\n".join(errors))
    return rows


VOWELS = "aeiouêô"
SYLLABLE = re.compile(r"(?<![A-Za-zêô])((?:ng|m|n)[a-zêô]*)(\d)(?!\d)")


def strip_nasal(base):
    """m / n / ng 声母后的鼻化韵尾 n 不标：ma1 而不是 man1，minh4 → mih4。ng、g、m 等真正的韵尾不动。"""
    if base.startswith("ng") and len(base) > 2 and base[2] in VOWELS:
        initial = "ng"
    elif base[:1] in ("m", "n"):
        initial = base[0]
    else:
        return base
    final = base[len(initial):]
    match = re.fullmatch(r"([a-zêô]*[aeiouêô])n(h?)", final)
    return initial + match.group(1) + match.group(2) if match else base


def project_pinyin(field):
    """把一栏里带声调数字的拼音音节转成本项目写法（只处理 m / n / ng 声母）。"""
    return SYLLABLE.sub(lambda m: strip_nasal(m.group(1)) + m.group(2), field)


def normalize(text):
    return text.replace("\r\n", "\n").replace("\r", "\n").strip("\n") + "\n"


def read_text(path):
    return normalize(path.read_text(encoding="utf-8-sig"))


def load_rows(base_path, use_local=True):
    """Base rows plus optional local overlay rows: [(raw, fields, source)]."""
    rows = [(raw, fields, "基线") for raw, fields in parse_rows(read_text(base_path), base_path.name)]
    if use_local and LOCAL.is_file():
        seen = {raw for raw, _, _ in rows}
        try:
            local = [(raw, fields) for raw, fields in parse_rows(read_text(LOCAL), LOCAL.name)
                     if raw not in seen]
        except ValueError as exc:
            print(f"警告：忽略本地补充词表\n{exc}", file=sys.stderr)
            return rows
        # 原写法和正字都相同的本地行，视为对基线该行的修订：替换，而不是并列
        revised = {(fields[0], fields[1]) for _, fields in local}
        rows = [row for row in rows if (row[1][0], row[1][1]) not in revised]
        rows += [(raw, fields, "本地") for raw, fields in local]
    return rows


def build_index(rows):
    index = defaultdict(list)
    for raw, fields, _ in rows:
        index[fields[0]].append(raw)
    return index


def ascii_word(char):
    return char.isascii() and (char.isalnum() or char == "_")


def scan_text(text, index):
    by_start = defaultdict(list)
    for key in index:
        by_start[key[0]].append(key)
    found = []
    for start, char in enumerate(text):
        for key in by_start.get(char, ()):
            if not text.startswith(key, start):
                continue
            end = start + len(key)
            if start and ascii_word(key[0]) and ascii_word(text[start - 1]):
                continue
            if end < len(text) and ascii_word(key[-1]) and ascii_word(text[end]):
                continue
            found.append((start, end, key))
    matches = []
    max_end = -1
    for start, end, key in sorted(found, key=lambda item: (item[0], -item[1])):
        matches.append({"start": start, "end": end, "original": key,
                        "nested": end <= max_end, "entries": index[key]})
        max_end = max(max_end, end)
    return matches


# ---------------------------------------------------------------- table & files

def cell(value):
    return value.replace("\\", "\\\\").replace("|", "\\|").replace("\n", " ")


def render_table(rows, meta):
    with_source = any(source != "基线" for _, _, source in rows)
    distinct = len({fields[0] for _, fields, _ in rows})
    lines = [
        "# 谐音字对照表",
        "",
        f"共 {len(rows)} 条，{distinct} 个不同的谐音写法。同一写法的不同义项分行保留，不按首列去重。",
        "",
        "- 本文件由 `scripts/lookup.py table` 自动生成，**不要手工修改**；"
        "要改词条请改上游表，或写入 `assets/lexicon.local.txt`。",
        "- 栏位对应原表 `谐音字#正字#拼音#普通话释义`；单元格里的 `\\|` 就是原表中的 `|`，"
        "表示兼容多种写法或读法，不是表格分隔。",
        "- 拼音通常为府城音，个别词条按释义里标注的地区口音；`{…}` 是原表保留的整体对应记法。",
        "- 「正字」列部分使用 painkuan 正字法，不一定是常见本字，见 `painkuan-orthography.md`。",
        "- 本表含低俗、色情、人身攻击类用语，仅供检索核对；向用户展示或引用时，"
        "按 `SKILL.md` 的规则保留语义并在必要时用 `*` 遮蔽，不要为遮蔽而改动本表。",
    ]
    if meta.get("source_url"):
        stamp = f"（{meta['updated_at'][:10]} 同步）" if meta.get("updated_at") else ""
        lines.append(f"- 基线来源：{meta['source_url']}{stamp}")
    lines.append("")
    header = ["序号", "谐音写法", "正字", "潮拼", "普通话释义"] + (["来源"] if with_source else [])
    lines.append("| " + " | ".join(header) + " |")
    lines.append("| " + " | ".join(["---"] * len(header)) + " |")
    for number, (_, fields, source) in enumerate(rows, 1):
        values = [str(number)] + [cell(field) for field in fields] + ([source] if with_source else [])
        lines.append("| " + " | ".join(values) + " |")
    return "\n".join(lines) + "\n"


def read_meta():
    try:
        return json.loads(META.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}


def atomic_write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=path.parent, prefix=path.name + ".", suffix=".tmp")
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as handle:
            handle.write(text)
        os.chmod(tmp, 0o644)
        os.replace(tmp, path)
    except BaseException:
        if os.path.exists(tmp):
            os.unlink(tmp)
        raise


# ---------------------------------------------------------------- sync

def raw_url(url):
    parsed = urllib.parse.urlparse(url)
    if parsed.scheme != "https" or parsed.hostname not in ALLOWED_HOSTS:
        raise ValueError("只允许 https 的 github.com / raw.githubusercontent.com 地址")
    parts = parsed.path.strip("/").split("/")
    if parsed.hostname == "github.com":
        if len(parts) < 5 or parts[2] != "blob":
            raise ValueError("github.com 地址需形如 /用户/仓库/blob/分支/路径")
        return "https://raw.githubusercontent.com/" + "/".join(parts[:2] + parts[3:])
    return url


def fetch(url, timeout):
    request = urllib.request.Request(url, headers={"User-Agent": "teochew-homophone-skill-sync/1.0"})
    with urllib.request.urlopen(request, timeout=timeout) as response:
        final = urllib.parse.urlparse(response.geturl())
        if final.scheme != "https" or final.hostname not in ALLOWED_HOSTS:
            raise ValueError("重定向到了不受信任的地址")
        data = response.read(MAX_BYTES + 1)
    if len(data) > MAX_BYTES:
        raise ValueError("远程文件超过 2 MB，疑似不是词表")
    return normalize(data.decode("utf-8-sig"))


def summarize(old_rows, new_rows):
    old = {raw for raw, _ in old_rows}
    new = {raw for raw, _ in new_rows}
    removed, added = sorted(old - new), sorted(new - old)
    changed = {raw.split("#")[0] for raw in added} & {raw.split("#")[0] for raw in removed}
    return {"added_rows": len(added), "removed_rows": len(removed),
            "originals_with_changed_rows": len(changed),
            "sample_added": added[:8], "sample_removed": removed[:8]}


def command_sync(args):
    now = datetime.now(timezone.utc).replace(microsecond=0).isoformat()
    try:
        url = raw_url(args.url)
    except ValueError as exc:
        return {"status": "rejected_kept_local", "reason": str(exc)}, 2
    try:
        old_text = read_text(LEXICON)
        old_rows = parse_rows(old_text, LEXICON.name)
    except (OSError, ValueError) as exc:
        old_text, old_rows = "", []
        print(f"警告：本地基线不可用，将直接采用远程词表\n{exc}", file=sys.stderr)
    try:
        new_text = fetch(url, args.timeout)
    except (OSError, ValueError, urllib.error.URLError) as exc:
        return {"status": "offline_kept_local", "reason": str(exc),
                "note": "未能连接远程，继续使用随包基线"}, 0
    try:
        new_rows = parse_rows(new_text, "远程词表")
    except ValueError as exc:
        return {"status": "rejected_kept_local", "reason": "远程文件格式校验未通过",
                "detail": str(exc).splitlines()[:5]}, 2
    if len(new_rows) < max(100, len(old_rows) // 2):
        return {"status": "rejected_kept_local",
                "reason": f"远程只有 {len(new_rows)} 条而本地有 {len(old_rows)} 条，疑似被截断，未采用"}, 2
    digest = hashlib.sha256(new_text.encode("utf-8")).hexdigest()
    changed = new_text != old_text
    result = {"status": "updated" if changed else "unchanged", "entries": len(new_rows),
              "sha256": digest[:12], "source": url}
    if changed:
        result["diff"] = summarize(old_rows, new_rows)
    if args.dry_run:
        result["dry_run"] = True
        return result, 0
    meta = read_meta()
    try:
        if changed:
            if old_text:
                atomic_write(PREV, old_text)
            atomic_write(LEXICON, new_text)
        meta.update({"source_url": args.url, "raw_url": url, "sha256": digest,
                     "entries": len(new_rows), "checked_at": now})
        if changed or "updated_at" not in meta:
            meta["updated_at"] = now
        atomic_write(META, json.dumps(meta, ensure_ascii=False, indent=2) + "\n")
        if changed or not TABLE.is_file():
            atomic_write(TABLE, render_table(load_rows(LEXICON), meta))
            result["table"] = str(TABLE.relative_to(ROOT))
    except OSError as exc:
        return {"status": "write_failed_kept_local", "reason": str(exc)}, 1
    return result, 0


def sync_doc(args):
    """Best-effort refresh of the painkuan character table; never blocks the lexicon sync."""
    try:
        url = raw_url(DOC_URL)
        text = fetch(url, args.timeout)
    except (OSError, ValueError, urllib.error.URLError) as exc:
        return {"status": "offline_kept_local", "reason": str(exc)}
    table_lines = [line for line in text.splitlines() if line.startswith("|")]
    if not text.lstrip().startswith("| 编号") or len(table_lines) < 100:
        return {"status": "rejected_kept_local", "reason": "格式不符或疑似被截断，未采用"}
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
    meta = read_meta()
    if digest == meta.get("doc_sha256") and DOC.is_file():
        return {"status": "unchanged", "rows": len(table_lines) - 2}
    if args.dry_run:
        return {"status": "updated", "rows": len(table_lines) - 2, "dry_run": True}
    stamp = datetime.now(timezone.utc).date().isoformat()
    header = (
        "# painkuan 正字用字表\n\n"
        f"上游原文副本，来源：{DOC_URL}（{stamp} 同步）。由 `scripts/lookup.py sync` 自动更新，不要手工修改。"
        "拼音是上游原文，没有按本项目的写法转换（m、n、ng 声母后不标鼻化韵 n），引用时按 `painkuan-orthography.md` 的规则改写。"
        "原文末尾标注“持续更新”；个别行（如 143、144 行）缺字，编号也有重复，均保持原样。\n\n"
    )
    try:
        atomic_write(DOC, header + text)
        meta["doc_sha256"] = digest
        meta["doc_updated_at"] = datetime.now(timezone.utc).replace(microsecond=0).isoformat()
        atomic_write(META, json.dumps(meta, ensure_ascii=False, indent=2) + "\n")
    except OSError as exc:
        return {"status": "write_failed_kept_local", "reason": str(exc)}
    return {"status": "updated", "rows": len(table_lines) - 2}


# ---------------------------------------------------------------- CLI

def emit(obj):
    print(json.dumps(obj, ensure_ascii=False, indent=2))


def main():
    parser = argparse.ArgumentParser(description="查询、扫描、同步或导出潮汕谐音词表")
    parser.add_argument("--lexicon", type=Path, default=LEXICON,
                        help="可选：指定其他 UTF-8 四字段词表（此时不合并本地补充）")
    modes = parser.add_subparsers(dest="command", required=True)
    lookup = modes.add_parser("lookup", help="按原写法精确查询，保留同形多义")
    lookup.add_argument("terms", nargs="+")
    scan = modes.add_parser("scan", help="扫描字面候选，位置为 Unicode 码点、左闭右开")
    scan.add_argument("text")
    modes.add_parser("validate", help="校验四字段结构并统计")
    sync = modes.add_parser("sync", help="检查远程词表，格式通过且有变化时更新基线并重生成表格")
    sync.add_argument("--url", default=DEFAULT_URL)
    sync.add_argument("--timeout", type=float, default=10.0)
    sync.add_argument("--dry-run", action="store_true", help="只比较，不写文件")
    table = modes.add_parser("table", help="由当前词表重新生成 references/lexicon-table.md")
    table.add_argument("--stdout", action="store_true", help="输出到标准输出而不写文件")
    args = parser.parse_args()

    if args.command == "sync":
        result, code = command_sync(args)
        if code == 0 and args.url == DEFAULT_URL:
            result["orthography_doc"] = sync_doc(args)
        emit(result)
        return code

    try:
        rows = load_rows(args.lexicon, use_local=args.lexicon == LEXICON)
    except (OSError, ValueError) as exc:
        print(str(exc), file=sys.stderr)
        return 1
    index = build_index(rows)
    if args.command == "lookup":
        emit([{"original": term, "entries": index.get(term, [])} for term in args.terms])
    elif args.command == "scan":
        emit(scan_text(args.text, index))
    elif args.command == "table":
        text = render_table(rows, read_meta())
        if args.stdout:
            sys.stdout.write(text)
        else:
            atomic_write(TABLE, text)
            emit({"table": str(TABLE.relative_to(ROOT)), "entries": len(rows)})
    else:
        counts = Counter(raw for raw, _, _ in rows)
        meta = read_meta()
        emit({"entries": len(rows), "distinct_originals": len(index),
              "multi_entry_originals": sum(len(set(entries)) > 1 for entries in index.values()),
              "duplicate_rows": sum(count - 1 for count in counts.values()),
              "local_overlay_entries": sum(source == "本地" for _, _, source in rows),
              "synced_at": meta.get("updated_at"), "checked_at": meta.get("checked_at")})
    return 0


if __name__ == "__main__":
    sys.exit(main())
