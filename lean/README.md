# The Burns--Matveev (2021) Lorentzian 3-sphere problem has a negative answer

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_burns-matveev-2021-lorentzian-3-sphere). Propositions 1.3 and 1.4 and Remark 7.1 are also registered on the Palomar Registry at [PALOMAR-2026-12-06-000033 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000033&version=1) (tag `v2.03`).

This repository provides a partial Lean 4 formalization of the paper, with zero custom Lean axioms and zero proof holes in `lean/`. Thirty-three of the 44 mapped declarations depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) without the global sphere-interface records: these establish the explicit coordinate constructions, 3D Sinjukov PDE, smooth collar pullbacks, glued topology, covering/group-theoretic properties, upstairs geodesic completeness, and vanishing of smooth global common Killing fields for the counterexamples of Propositions 1.3 and 1.4 and Remarks 7.1 and 7.2 (while Lie-group discreteness of common isometries, rational homology / Poincaré duality, Scott's non-Seifert characterization, arbitrary complete warped-product surfaces, and cocompact Heisenberg quotient descent remain in the paper), together with 17 standalone algebraic, ODE, holomorphic, ergodic, and topological engines from Sections 2–6 and a constant-pair joint inhabitation witness. The remaining 11 declarations check the global logical deductions of Theorem 1.1, Corollary 1.2, and Sections 3–6 given explicit records supplying both published theorems (Bolsinov--Matveev 2011 and 2015, Matveev--Mounoud 2010, Frances 2020, Raymond 1968, and Morgan--Tian 2007 in the printed finite-cover step) and substantial intermediate geometric conclusions assumed from the paper (including the multiple-eigenvalue null cover in Theorem 4.1, global propagation alternatives in Theorem 6.4, and geometric obstruction/collar/chamber records). The zero-Euler Seifert remark in Remark 7.2 is marked not formalized.

The [guide](WHAT_TO_READ.md) documents the exact scope of every mapped statement, every assumed published or intermediate geometric hypothesis, every off-Lean geometric deduction, and the verification checks.

## How to verify

Install elan, Git, Bash and Python 3. From this directory run

```sh
bash scripts/check.sh
```

On success the last line reads

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
