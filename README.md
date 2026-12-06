# The Burns–Matveev (2021) Lorentzian 3-sphere problem has a negative answer

Author: Dave Goel

## Licensing

- Preprints (`paper/`, `tex/`): Copyright (C) Dave Goel 2026--now. All rights reserved.
- Lean 4 formalization and comparator (`lean/`, `comparator/`): Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0 (see [LICENSE](LICENSE) and [NOTICE](NOTICE)).

## Papers (v2.01)

- Focused paper (v2.01, 26 pp.): [Hexagon](https://hexagonmath.org/2612.00415) · [Zenodo](https://doi.org/10.5281/zenodo.24816938)
- Expanded version (v2.01, 32 pp.): [Hexagon](https://hexagonmath.org/2612.00416) · [Zenodo](https://doi.org/10.5281/zenodo.24816886)
- Palomar Registry entry (`PALOMAR-2026-12-06-000033`, version 1 — Propositions 1.3 and 1.4 and Remark 7.1): [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000033&version=1)

## Contents

- `paper/` — frozen PDFs of the focused paper (`Goel_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer.pdf`) and expanded version (`Goel_expanded_version_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer.pdf`).
- `tex/short/` — public LaTeX source for the focused paper.
- `tex/expanded/` — public LaTeX source for the expanded version.
- `lean/` — Partial Lean 4 formalization of the paper (zero custom Lean axioms and zero proof holes in `lean/`): proves from Lean's three standard axioms alone the explicit coordinate constructions, direct 3D Sinjukov PDE, collar pullbacks, covering/group-theoretic properties, upstairs geodesic completeness, and vanishing of smooth global common Killing fields for Propositions 1.3 and 1.4 and Remarks 7.1 and 7.2 (with off-Lean Lie-group discreteness, rational homology/Poincaré duality, Scott non-Seifert, and quotient-descent bridges documented in the guide), proves 17 algebraic, ODE, holomorphic, ergodic, and topological core lemmas from Sections 2–6, and checks the global logical deductions of Theorem 1.1, Corollary 1.2, and Sections 3–6 given both published results and intermediate geometric conclusions assumed from the paper. See [lean/README.md](lean/README.md), [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md), [lean/CLAIM_MAP.tsv](lean/CLAIM_MAP.tsv), and [lean/AUDIT_NOTES.md](lean/AUDIT_NOTES.md).
- `comparator/` — `lake comparator` challenge ([comparator/Challenge.lean](comparator/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 44 theorem statements against `lean/`. See [comparator/README.md](comparator/README.md).
