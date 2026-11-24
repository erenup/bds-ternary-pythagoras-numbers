#!/usr/bin/env python3
"""Run every exact checker and authenticate its deterministic output."""

from __future__ import annotations

import hashlib
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True


CHECKERS = (
    (
        "uniform-baseline",
        Path("verification/core/checkers/baseline/BASELINE_CHECKER.py"),
        Path("verification/core/checkers/baseline/out_I.txt"),
        Path("verification/core/checkers/baseline/out_IO.txt"),
        "c5b9e62788584b3c2fa8d47f67727ccd89fb0d4590438ecff01342a96c482d55",
        "6600d6f10895ed043e3f134e781549a8ced3f823b1752d000ea0a66fe879e82d",
    ),
    (
        "uniform-final",
        Path("verification/core/checkers/final/FINAL_CHECKER.py"),
        Path("verification/core/checkers/final/out_I.txt"),
        Path("verification/core/checkers/final/out_IO.txt"),
        "d6d3e249e6b39e7c4cde58424c8ef547a3b6acdd5d55f97fb90309642de50e47",
        "e04dcdcb0e954784d06e2f7aa25597eac20e9113c60a38b0c5d0f26360b587d9",
    ),
    (
        "model-fourfold",
        Path("verification/core/checkers/extension/EXTENSION_CHECKER.py"),
        Path("verification/core/checkers/extension/out_plain.txt"),
        Path("verification/core/checkers/extension/out_IO.txt"),
        "3abc46a7511f137951642ae03e4db8f00056d344d76931f057557c3987d2b316",
        "9187b825c8746c6dcbf19c6a8d4fb86483628e9a3f787f8f5b0733a7b732323d",
    ),
    (
        "model-fourfold-lower-bound",
        Path("verification/core/checkers/extension/lower_bound.py"),
        Path("verification/core/checkers/extension/lower_bound_out_I.txt"),
        Path("verification/core/checkers/extension/lower_bound_out_IO.txt"),
        "e38965e3d3a3dfdc82f6781ae083ef59f0fcdb6811c958a32cd77c5e21b56c2c",
        "9a207ad892787066ca4b2fca178babd1316e46073bd4ac4c4881fc7332b2507a",
    ),
)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    failures = []
    for name, checker_rel, plain_rel, optimized_rel, expected_source_hash, expected_output_hash in CHECKERS:
        checker = root / checker_rel
        plain = root / plain_rel
        optimized = root / optimized_rel
        messages = []
        ok = True
        try:
            if not checker.is_file() or not plain.is_file() or not optimized.is_file():
                raise OSError("missing checker or recorded output")
            if digest(checker.read_bytes()) != expected_source_hash:
                raise ValueError("checker source hash mismatch")
            plain_bytes = plain.read_bytes()
            optimized_bytes = optimized.read_bytes()
            if digest(plain_bytes) != expected_output_hash or digest(optimized_bytes) != expected_output_hash:
                raise ValueError("recorded output hash mismatch")
            if plain_bytes != optimized_bytes:
                raise ValueError("recorded outputs differ")
            for optimization in ((), ("-O",)):
                completed = subprocess.run(
                    [sys.executable, "-B", "-I", *optimization, str(checker)],
                    cwd=checker.parent,
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    check=False,
                )
                if completed.returncode != 0:
                    raise RuntimeError("checker exited %d" % completed.returncode)
                if completed.stderr:
                    raise RuntimeError("checker wrote to stderr")
                if completed.stdout != plain_bytes:
                    raise ValueError("checker stdout differs from recorded output")
            messages.append("source sha256 " + expected_source_hash + "; output sha256 " + expected_output_hash)
        except (OSError, ValueError, RuntimeError) as exc:
            ok = False
            messages.append(str(exc))
        status = "PASS" if ok else "FAIL"
        print("[%s] %s: %s" % (status, name, "; ".join(messages)))
        if not ok:
            failures.append(name)
    if failures:
        print("RESULT: FAIL")
        return 1
    print("RESULT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
