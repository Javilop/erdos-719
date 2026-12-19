"""Verify the frozen bibliography. Optionally compare the publicly served PDFs."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import argparse
import json
import re
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]


def verify(record):
    name, commit, file, digest = (record[k] for k in ("repository", "commit", "file", "sha256"))
    if not (re.fullmatch(r"Javilop/erdos-719-[a-z0-9-]+", name)
            and re.fullmatch(r"[a-z0-9-]+\.pdf", file)
            and re.fullmatch(r"[a-f0-9]{40}", commit)
            and re.fullmatch(r"[a-f0-9]{64}", digest)):
        raise ValueError(f"malformed record for {name}")
    return name, commit, file, digest


def download(row):
    name, rev, file, digest = row
    with urlopen(f"https://raw.githubusercontent.com/{name}/{rev}/{file}", timeout=35) as f:
        pdf = f.read(12_000_000)
        if f.read(1) or not pdf.startswith(b"%PDF-") or sha256(pdf).hexdigest() != digest:
            raise ValueError(f"file mismatch for {name}/{file}")
    return f"{name}/{file} OK"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--download", action="store_true")
    parser.add_argument("--write-manifest", action="store_true",
                        help="regenerate MANIFEST.sha256 from the validated bibliography")
    args = parser.parse_args()
    rows = [verify(r) for r in json.loads((ROOT / "papers.json").read_text())]
    bib = (ROOT / "README.md").read_text()
    keys = {(n, f) for n, rev, f, digest in rows}
    repos = {n for n, _ in keys}
    if not rows or len(keys) != len(rows) or any((n, "paper.pdf") not in keys for n in repos):
        raise ValueError("empty, incomplete or duplicated bibliography")
    for n, rev, f, _ in rows:
        base = "https://github.com/" + n
        if f"{base}/blob/{rev}/{f}" not in bib or f"{base}/tree/{rev}" not in bib:
            raise ValueError(f"missing link for {n} at {rev}")
    manifest = ROOT / "MANIFEST.sha256"
    expected = "".join(
        f"{digest}  {name.split('/')[1]}/{file}\n"
        for name, _, file, digest in rows
    ).encode("ascii")
    if args.write_manifest:
        manifest.write_bytes(expected)
    if manifest.read_bytes() != expected:
        raise ValueError("MANIFEST.sha256 differs from papers.json")
    print(f"Index and MANIFEST.sha256 checked: {len(rows)} PDFs in {len(repos)} repositories.")
    if args.download:
        with ThreadPoolExecutor(max_workers=4) as pool:
            for status in pool.map(download, rows):
                print(status, flush=True)


if __name__ == "__main__":
    main()
