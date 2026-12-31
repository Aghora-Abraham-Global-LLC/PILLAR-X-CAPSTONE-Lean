#!/usr/bin/env python3
"""Independent verification script for PILLAR-X-CAPSTONE-Lean."""

from __future__ import annotations

import json
import pathlib
import re
import sys


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent
    core = (root / "PillarX.lean").read_text(encoding="utf-8")
    ext = (root / "PillarXExt.lean").read_text(encoding="utf-8")
    audit = json.loads((root / "generated" / "lean-audit.json").read_text(encoding="utf-8"))

    core_thms = re.findall(r"^theorem\s+(pillar_x_t[1-8]_\S+)", core, re.M)
    ext_thms = re.findall(r"^theorem\s+(pillar_x_ext_g[1-6]_\S+)", ext, re.M)

    assert len(core_thms) == 128, f"expected 128 core, got {len(core_thms)}"
    assert len(ext_thms) == 48, f"expected 48 ext, got {len(ext_thms)}"
    assert len(set(core_thms) | set(ext_thms)) == 176, "duplicate theorem name"

    for label, txt in (("PillarX.lean", core), ("PillarXExt.lean", ext)):
        code_lines = [ln for ln in txt.splitlines() if not ln.lstrip().startswith(("--", "/-", "*"))]
        joined = "\n".join(code_lines)
        for bad in ("sorry", "native_decide", "axiom ", "admit", "unsafe ", "implemented_by"):
            assert bad not in joined, f"disallowed token {bad!r} in {label}"

    assert audit["status"] == "KERNEL_ONLY", f"bad status: {audit}"
    assert audit["core"]["theorems"] == 128 and audit["core"]["bad_axioms"] == 0
    assert audit["ext"]["theorems"] == 48 and audit["ext"]["bad_axioms"] == 0

    yml = (root / ".github" / "workflows" / "lean.yml").read_text(encoding="utf-8")
    assert "actions/checkout@v7" in yml and "@v4" not in yml, "CI must use actions/checkout@v7"

    print(
        f"VERIFY_PILLAR_X PASS: core={len(core_thms)} ext={len(ext_thms)} "
        f"total=176 status={audit['status']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
