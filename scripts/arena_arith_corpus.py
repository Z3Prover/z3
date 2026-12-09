#!/usr/bin/env python3
"""Download pinned Zenodo arithmetic archives and extract a balanced bounded sample.

Requires Python 3.14+ for standard-library Zstandard decompression. No archive
paths are passed to extractall; only selected regular SMT2 members are copied.
"""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path, PurePosixPath
import tarfile
from urllib.request import Request, urlopen


RECORD = "16740866"
ARCHIVES = {
    "QF_LIA": (687461035, "6b78b5c578394cf7a72b22087279f34f"),
    "QF_NIA": (191228625, "6a3ae3b7eb10688070c44922ccd940aa"),
}


def digest(path, algorithm="sha256"):
    result = hashlib.new(algorithm)
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            result.update(block)
    return result.hexdigest()


def download(root, logic):
    size, checksum = ARCHIVES[logic]
    path = root / (logic + ".tar.zst")
    if path.is_file() and path.stat().st_size == size and digest(path, "md5") == checksum:
        return path
    url = f"https://zenodo.org/records/{RECORD}/files/{path.name}?download=1"
    temporary = path.with_suffix(path.suffix + ".part")
    print(f"Downloading {logic}: {size} bytes", flush=True)
    chunks = root / (path.name + ".chunks")
    chunks.mkdir(exist_ok=True)
    block_size = 8 * 1024 * 1024

    def fetch(index):
        start, end = index * block_size, min(size, (index + 1) * block_size) - 1
        chunk = chunks / str(index)
        if chunk.exists() and chunk.stat().st_size == end - start + 1:
            return chunk
        request = Request(url + f"&chunk={index}", headers={"Range": f"bytes={start}-{end}"})
        with urlopen(request, timeout=120) as source, chunk.open("wb") as target:
            if source.status != 206 or source.headers.get("Content-Range") != f"bytes {start}-{end}/{size}":
                raise RuntimeError("server did not honor requested archive range")
            remaining = end - start + 1
            while remaining:
                block = source.read(min(1024 * 1024, remaining))
                if not block:
                    raise RuntimeError("truncated archive range")
                target.write(block)
                remaining -= len(block)
        return chunk

    with ThreadPoolExecutor(max_workers=4) as workers, temporary.open("wb") as target:
        for chunk in workers.map(fetch, range((size + block_size - 1) // block_size)):
            with chunk.open("rb") as source:
                while block := source.read(1024 * 1024):
                    target.write(block)
    if temporary.stat().st_size != size or digest(temporary, "md5") != checksum:
        raise RuntimeError(f"archive checksum/size mismatch: {temporary}")
    temporary.replace(path)
    for chunk in chunks.iterdir():
        chunk.unlink()
    chunks.rmdir()
    return path


@contextmanager
def archive(path):
    from compression import zstd
    with zstd.open(path, "rb") as source, tarfile.open(fileobj=source, mode="r|") as members:
        yield members


def member_key(member, logic):
    path = PurePosixPath(member.name)
    parts = tuple(p for p in path.parts if p != ".")
    if not member.isfile() or path.is_absolute() or ".." in parts or not parts or not member.name.endswith(".smt2") or \
            any("\\" in part or ":" in part for part in parts):
        return None
    while parts and parts[0] in (logic, "non-incremental"):
        parts = parts[1:]
    return parts if parts else None


def select(entries, limit, seed):
    families = defaultdict(list)
    for entry in entries:
        families[entry["family"]].append(entry)
    for values in families.values():
        values.sort(key=lambda e: hashlib.sha256((seed + e["member"]).encode()).hexdigest())
    selected = []
    for rank in range(limit):
        for family in sorted(families):
            if rank < len(families[family]):
                selected.append(families[family][rank])
                if len(selected) == limit:
                    return selected
    return selected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(r"C:\smtlib-benchmarks"))
    parser.add_argument("--limit", type=int, default=200, help="maximum per logic, capped at 1000")
    parser.add_argument("--max-bytes", type=int, default=262144, help="maximum uncompressed input size")
    parser.add_argument("--seed", default="arena-arith-2026-12-08")
    args = parser.parse_args()
    if not 1 <= args.limit <= 1000 or args.max_bytes <= 0:
        parser.error("limit must be 1..1000 and max-bytes positive")
    args.root.mkdir(parents=True, exist_ok=True)
    manifest = {"zenodo_record": RECORD, "seed": args.seed, "limit_per_logic": args.limit,
                "max_bytes": args.max_bytes, "archives": {}, "files": []}
    for logic in ARCHIVES:
        path = download(args.root, logic)
        index_path = args.root / (logic + ".families.index.json")
        if index_path.exists():
            entries = json.loads(index_path.read_text(encoding="utf-8"))
        else:
            entries = []
            print(f"Indexing {logic} (streaming, no full extraction)", flush=True)
            with archive(path) as members:
                for member in members:
                    parts = member_key(member, logic)
                    if parts:
                        entries.append({"member": member.name, "relative": str(PurePosixPath(*parts)),
                                        "family": parts[0] if len(parts) > 1 else "root", "bytes": member.size})
            index_path.write_text(json.dumps(entries, sort_keys=True), encoding="utf-8")
        selected = select([e for e in entries if e["bytes"] <= args.max_bytes], args.limit, args.seed)
        wanted = {e["member"]: e for e in selected}
        print(f"Extracting {logic}: {len(selected)} of {len(entries)} inputs", flush=True)
        with archive(path) as members:
            for member in members:
                if member.name not in wanted:
                    continue
                entry = wanted.pop(member.name)
                parts = member_key(member, logic)
                if not parts or member.size != entry["bytes"]:
                    raise RuntimeError("archive index mismatch")
                target = args.root / "arena-arith-sample" / logic / Path(*parts)
                target.parent.mkdir(parents=True, exist_ok=True)
                with members.extractfile(member) as source, target.open("wb") as output:
                    while block := source.read(1024 * 1024):
                        output.write(block)
                manifest["files"].append(dict(entry, logic=logic, file=str(target.resolve()), sha256=digest(target)))
                if not wanted:
                    break
        if wanted:
            raise RuntimeError(f"missing archive members: {sorted(wanted)}")
        manifest["archives"][logic] = {"md5": ARCHIVES[logic][1], "bytes": ARCHIVES[logic][0],
                                      "total_inputs": len(entries),
                                      "eligible_inputs": sum(e["bytes"] <= args.max_bytes for e in entries),
                                      "families": dict(sorted(Counter(e["family"] for e in selected).items()))}
    output = args.root / "arena-arith-sample.json"
    output.write_text(json.dumps(manifest, indent=2, sort_keys=True), encoding="utf-8")
    print(f"Sample manifest: {output}", flush=True)


if __name__ == "__main__":
    main()
