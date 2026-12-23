# The Burns–Matveev (2021) Lorentzian 3-sphere problem has a negative answer

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

## Licensing

- Preprints (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization and comparator (`lean/`, `comparator/`): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0 (see [LICENSE](LICENSE) and [NOTICE](NOTICE)).

## Papers (v3)

- Focused paper (v3, 27 pp.): [Hexagon](https://hexagonmath.org/2612.00415) · [Zenodo](https://doi.org/10.5281/zenodo.24816938) · [permanent record](https://mathpreprints.org/ZOWBE.OHDRV)
- Expanded version (v3, 32 pp., tag `expanded-v3`): [Hexagon](https://hexagonmath.org/2612.00416) · [Zenodo](https://doi.org/10.5281/zenodo.24816886) · [permanent record](https://mathpreprints.org/YEDTH.YLMJS)

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_burns-matveev-2021-lorentzian-3-sphere/tree/v2.03/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-06-000033` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000033&version=1 registers 13 selected statements, for Propositions 1.3 and 1.4 and Remark 7.1, on tag https://github.com/david44hello/paper_burns-matveev-2021-lorentzian-3-sphere/tree/v2.03/lean ). 33 of 44 checked statements are proved unconditionally (the formulas, parts of the topology, and absence of common Killing fields for Propositions 1.3 and 1.4, geodesic completeness of the lifted metrics for Proposition 1.4, coordinate versions of Remark 7.1, of the Heisenberg example in Remark 7.2, and of the warped one there for flat Riemannian surfaces and without completeness, a consistency example, and algebraic, analytic, and topological steps of Sections 2–6, in part for abstract data whose properties this paper proves by hand), and 11 (abstract versions of Theorem 1.1, Corollary 1.2, and nine results of Sections 3–6) are proved from cited results and geometric steps that this paper proves by hand, among them the main steps of Sections 3–6, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1.1, Corollary 1.2, Propositions 1.3 and 1.4, Remarks 7.1 and 7.2, and the numbered results of Sections 2–6 are not formalized as stated.

## Contents

- `paper/` — PDFs of the focused paper (`Goel_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer_v3.pdf`) and of the expanded version (`Goel_expanded_version_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer_v3.pdf`).
- `paper/` also has the LaTeX source of both papers, with their figures in `paper/figures/`.
- `lean/` — the Lean 4 formalization described above. Start with [lean/README.md](lean/README.md); [lean/CLAIM_MAP.tsv](lean/CLAIM_MAP.tsv) says for each statement what is proved and what stays in the paper.
- `SHA256SUMS` — checksums of the files.
- `comparator/` — `lake comparator` challenge ([comparator/Challenge.lean](comparator/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 44 theorem statements against `lean/`. See [comparator/README.md](comparator/README.md).
