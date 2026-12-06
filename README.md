# The Burns--Matveev (2021) Lorentzian 3-sphere problem has a negative answer (Lean 4 Formalization)

Author: Dave Goel

This branch (`palomar/v2.02`) is the pure Apache-2.0 Lean 4 formalization and comparator snapshot for Palomar Registry submission (the full repository including the paper PDFs and LaTeX sources lives on `main` and at the links below).

## Papers (v1.05)

- **Focused paper (v1.05, 26 pp.):** *The Burns--Matveev (2021) Lorentzian 3-sphere problem has a negative answer*
  - Hexagon: https://hexagonmath.org/2612.00415
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24816938
- **Expanded companion (v1.05, 32 pp.):** *Expanded Version of "The Burns--Matveev (2021) Lorentzian 3-sphere problem has a negative answer"*
  - Hexagon: https://hexagonmath.org/2612.00416
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24816886

## Contents

- [lean/](lean/) — Partial Lean 4.35.0 formalization (library `BurnsMatveev`, built on Mathlib) with zero custom Lean axioms and zero proof holes anywhere in `lean/BurnsMatveev/` or `lean/RegistrySolution.lean`:
  - **Palomar Registry standalone 13-target unconditional counterexample suite (`RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`, `formalization.yaml`):** compares 13 genuinely unconditional declarations proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone without any global sphere-assumption records — covering the Switching and Sol sharpness counterexamples of **Proposition 1.3**, **Proposition 1.4**, and **Remark 7.1** (with off-Lean Myers--Steenrod Lie-group discreteness, Hurewicz/Poincaré duality, abstract quotient metric descent, and Scott 1983 non-Seifert bridges documented in `formalization.yaml` and `WHAT_TO_READ.md`).
  - **Companion 44-declaration library (`BurnsMatveev.Paper.Statements`):** additionally includes Remark 7.2 coordinate calculations (`rem_7_2_warped_product`, `rem_7_2_heisenberg_nil`), 17 standalone Sections 2--6 algebraic/ODE/analytic/ergodic cores, 1 constant-pair joint inhabitation witness, and 11 conditional global rigidity deduction checks for Theorem 1.1, Corollary 1.2, and Sections 3--6 (which assume both published inputs `PublishedInputsS3` and intermediate geometric conclusions `S3SmoothLorentzianFoundation` from the paper, and are therefore intentionally excluded from `RegistryChallenge.lean`). Start with [lean/README.md](lean/README.md), [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md), and [lean/AUDIT_NOTES.md](lean/AUDIT_NOTES.md).
- [comparator/](comparator/) — 44-target companion `lake comparator` challenge ([comparator/Challenge.lean](comparator/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 44 mapped declarations against `lean/`. See [comparator/README.md](comparator/README.md).

## License

Copyright (C) Dave Goel 2026--now. All files in this snapshot are licensed under the Apache License, Version 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
