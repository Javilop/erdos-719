"""Check the article manifests and run each paper's local verification script."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
NAME = re.compile(r"[a-z0-9][a-z0-9-]*")
LINE = re.compile(r"([0-9a-f]{64})  (.+)")
REQUIRED = {"README.md", "paper.pdf", "paper.tex", "verify.sh"}


def validate(folder):
    if folder.is_symlink() or not folder.is_dir() or not NAME.fullmatch(folder.name):
        raise ValueError(f"invalid directory: {folder.name}")
    paths = list(folder.rglob("*"))
    if any(p.is_symlink() for p in paths):
        raise ValueError("symbolic link in article")
    files = {p.relative_to(folder).as_posix() for p in paths if p.is_file()}
    if not (REQUIRED | {"SHA256SUMS"}) <= files:
        raise ValueError("missing article files")
    seen = set()
    for line in (folder / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        match = LINE.fullmatch(line)
        if not match:
            raise ValueError("invalid digest line")
        digest, name = match.groups()
        if name not in files or name == "SHA256SUMS" or name in seen:
            raise ValueError(f"invalid or duplicate file: {name}")
        seen.add(name)
        if sha256((folder / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"wrong digest: {name}")
    if seen != files - {"SHA256SUMS"}:
        raise ValueError("incomplete manifest")
    return len(seen)


def controls():
    with TemporaryDirectory() as tmp:
        folder = Path(tmp) / "control"
        folder.mkdir()
        lines = []
        for name in sorted(REQUIRED):
            data = name.encode()
            (folder / name).write_bytes(data)
            lines.append(f"{sha256(data).hexdigest()}  {name}")
        manifest = folder / "SHA256SUMS"
        manifest.write_text("\n".join(lines))
        if validate(folder) != len(REQUIRED):
            raise RuntimeError("valid manifest rejected")
        failures = (lines[:-1], lines + lines[:1], ["0" * 64 + "  ../file"],
                    ["0" * 64 + lines[0][64:]] + lines[1:])
        for variant in failures:
            manifest.write_text("\n".join(variant))
            try:
                validate(folder)
            except ValueError:
                continue
            raise RuntimeError("bad manifest accepted")
    print("Manifest controls passed (one valid, four invalid).", flush=True)


def main():
    controls()
    base = ROOT / "supplements"
    if base.is_symlink():
        raise ValueError("unexpected symbolic link")
    groups = sorted(base.iterdir()) if base.exists() else []
    for folder in groups:
        count = validate(folder)
        print(f"{folder.name}: {count} file digests match", flush=True)
    for folder in groups:
        print(f"Running {folder.name}/verify.sh", flush=True)
        subprocess.run(["bash", "-euo", "pipefail", "verify.sh"], cwd=folder, check=True)
    print(f"Supplement check scripts completed: {len(groups)}.")


if __name__ == "__main__":
    main()
