# Pillar X: Sovereign Decagon Grand Capstone (Version 2.6, v2.6-Quad-Synced) -- Lean 4.36.0 Archive

- **Preprint DOI (LIVE):** https://doi.org/10.5281/zenodo.25719716 (`v2.6-Quad-Synced`, `.tex` SHA-256 `5f241cdedd38e0d0ce7a54947e83eba6133d9b682e14c24abcf7f84da9b05a46`)
- **Software DOI (LIVE):** https://doi.org/10.5281/zenodo.25829979 | **Lean DOI:** PENDING (assigned upon Zenodo deposit of this archive) | **TMD-Hash v13.0 Spec:** https://doi.org/10.5281/zenodo.25446698 (preprint-only)
- **Registry Seal:** `SEAL_REG_TMD13_PILLAR_X_CAPSTONE_E7277C92C039` (`pillar-x-v2.6-registry-seal.json`, file SHA-256 `aa299f20390747848d7fd5751c2612494823796aa8068c59dc79396b05d9e133`, token `tmd13-ivc:16c205fe5be1aeb44e46373ef8859376200f362b58050e62509f1814e8ef033c`)
- **Frozen Core Kernel Audit:** **128/128 `KERNEL_ONLY`** in `PillarX.*` (98 none, 4 propext, 0 Quot.sound, 26 propext+Quot.sound; 0 disallowed; 0 warnings); replayed via `lake env leanchecker PillarX`.
- **`PillarX.lean` SHA-256:** `2fccc5eaf80329c3d11da601ae6f91935b90c0d2efeae94c845094102724e3d1`
- **Standalone Addendum (`PillarXExt.lean`):** **48/48 `KERNEL_ONLY`** (33 none, 3 propext, 0 Quot.sound, 12 propext+Quot.sound; SHA-256 `3dc9a21a4e127b65075307c061881313f99b951c6d49e049f7ac9d6d8e1575e8`); replayed via `lake env leanchecker --fresh PillarXExt`.
- **Combined Verified Total:** **176/176 `KERNEL_ONLY`** (128 core `PillarX.*` + 48 standalone `PillarXExt`; 131 none, 7 propext, 0 Quot.sound, 38 propext+Quot.sound; Live Foundry remains 35 archives / 2,448 core / 2,616 total -> 36 archives / 2,576 core / 2,792 total upon post-preprint Zenodo deposit).
- **Audit Executable:** `PillarXAudit.lean` (SHA-256 `384975a19958a7a263f191e8645dd0ac334d6725f6087f9b2ac1a7d18421b29b`; outputs `generated/lean-audit.json`).
- **Disjointness:** Core uses `PillarX.{DecagonLedger, KunitaItoDrift, StieltjesV1Errata, CyclotomicSquierPB3, DualRegRy4Split, BekkerRimSpectra, NrhoEmFramePairing, SrifGivensAbiBridge}.pillar_x_t{1..8}_*`; standalone addendum uses `PillarXExt.pillar_x_ext_g{1..4}_*`. Verified disjoint from `SPDE-V7`, `Pillar V` (incl. `PillarVPocklington`), `Pillar VI` (incl. generic-ring Burau/Squier & CRC-24Q), `Pillar VII` (incl. Laplace & IAU2024 `L_TCL`), `Pillar VIII`, and `Pillar IX` (incl. `delta_c`, `MATH-02`, `P*q=0`, `PIX23-03/04`, `17` circuits).
- **Lean Proof Source Lineage:** `PillarX.lean` (128/128) is byte-identical to `v2.4-Lean-Ratified`; `PillarXAudit.lean` updated (`et == 48`); `PillarXExt.lean` adds `g5`+`g6` (32->48) for `v2.6-Quad-Synced`.
- **Supersedes:** Pillar X v1.0 (`10.5281/zenodo.23529386` / SW `10.5281/zenodo.23530902`), pre-audit v2.3 (`09673100`), earlier v2.3 (`91ee9607`), synced v2.3 (`314b16de`).
- **License:** CC-BY-4.0 | **Toolchain:** `leanprover/lean4:v4.36.0` (zero Mathlib) | **CI:** `actions/checkout@v7`.

## What Is Not Proven in Lean (`LEAN-SCOPE-01`)

This archive verifies exact finite-algebraic, cleared-denominator matrix, integer/rational-bracket, Sylvester-minor, and discrete invariant obligations in zero-Mathlib Lean 4.36.0 (`KERNEL_ONLY`: `propext` and `Quot.sound` only; zero `Classical.choice`, zero `native_decide`, zero `sorry`). It does not formalize:

- **Continuous SPDEs, SDEs & bifurcation theory:** Infinite-dimensional Kunita-Ito-Wentzell stochastic flows, Stuart-Landau supercritical Hopf limit cycles, or center-manifold existence (Lean checks exact Stratonovich-to-Ito skew/nonlinear drift identities and rational Taylor brackets).
- **Operator theory & integral transforms:** Continuous Stieltjes integral convergence of `s^-1/2` over `C` or infinite-dimensional Sz.-Nagy dilations.
- **Continuum mechanics & orbital ODEs:** Moreau-Jean plasticity PDEs, 16/17-body DE440 floating-point trajectories, or continuous 3D Gauss linking integrals.
- **Cryptographic hardness & runtime telemetry:** Post-quantum hardness of `ML-DSA-65`/`ML-KEM-768`, Relaxed-R1CS IVC soundness proofs, host JS throughput (`1.81-1.93e6 ops/s`), or compiled `wasm32-simd` timings.
- **Empirical / physical assumptions:** Surveyed lunar/planetary regolith constants, DE440 ephemeris fits, or external Zenodo deposit/seal signatures (registry seal JSON `pillar-x-v2.6-registry-seal.json` is included in this archive).

## Architecture

- **`PillarX.lean` (128/128):** `t1` DecagonLedger (16), `t2` KunitaItoDrift (16), `t3` StieltjesV1Errata (16), `t4` CyclotomicSquierPB3 (16), `t5` DualRegRy4Split (16), `t6` BekkerRimSpectra (16), `t7` NrhoEmFramePairing (16), `t8` SrifGivensAbiBridge (16).
- **`PillarXExt.lean` (48/48):** `g1` Squier unitarity / Sanov inverses / chained 3D Givens (8), `g2` terramechanics / RY4 / 40G (8), `g3` Pillar VIII & IV parity (8), `g4` 2026->2027 Option A / `V5-01` / `PX22-05` lineage (8), `g5` universal symbolic identities (8), `g6` `v2.5` exact brackets & errata locks (8).

## Reproduce & Verify

```bash
lake build PillarX && lake env leanchecker PillarX
lake build PillarXExt && lake env leanchecker --fresh PillarXExt
lake build pillar_x_audit && lake exe pillar_x_audit
python3 verify_pillar_x.py
sha256sum -c SHA256SUMS --quiet && echo OK
# PILLAR-X-CAPSTONE-Lean
