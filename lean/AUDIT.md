# Kernel axiom audit

Lean reported dependencies for 44 distinct declarations in 50 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 3.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BurnsMatveev.Paper.cor_1_2_finite_pi1` | 30, 47, 48, 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.cor_4_2_simple_nonempty` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.lem_2_1_id_principle` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.lem_3_1_no_affine` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.lem_3_1_no_affine_linalg` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.lem_3_2_canonical_form_derivs` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.lem_3_2_canonical_form_nonnull` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.lem_3_3_no_rank1` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.lem_3_4_definite_isolated` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.lem_3_5_j3_identity` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.lem_5_1_collar_ode` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.lem_5_1_no_T2` | 17, 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.lem_6_2_L1_decay_and_attainment` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.lem_6_3_Gic_clopen` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.nonvacuity_s3_stdConstant` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.prop_1_3_collar_pullbacks` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.prop_1_3_flatBump_smooth` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.prop_1_3_manifold_topology` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.prop_1_3_noncompact_sharpness` | 36, 47, 48, 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.prop_1_3_sinjukov_verified` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.prop_1_3_tau_properties` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.prop_1_4_sol_discrete_symmetry` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.prop_1_4_sol_geodesic_complete` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.prop_1_4_sol_matrices` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.prop_1_4_sol_projective_nonaffine` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.prop_1_4_sol_sharp` | 42, 47, 48, 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.prop_1_4_sol_topology_and_cohomology` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.rem_7_1_flat_sol` | 43, 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.rem_7_2_heisenberg_nil` | 45, 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.rem_7_2_warped_product` | 44, 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.thm_1_1_burns_matveev_negative` | 29, 47, 48, 49, 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.thm_4_1_cayley_hamilton_adj` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.thm_4_1_indef_ode` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.thm_4_1_measure_zero` | 14, 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.thm_4_1_triple_bound` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.thm_5_2_axis_nonreal` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.thm_5_2_no_S1` | 20, 49, 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.thm_5_2_quartic_division` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.thm_5_3_no_global_const` | 22, 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.thm_5_3_prolongation_algebra` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.thm_6_1_chamber_const` | 25, 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.thm_6_1_gronwall_no_collision` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.thm_6_1_poincare_recurrence` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BurnsMatveev.Paper.thm_6_4_global_const` | 28, 49 | `Classical.choice`, `Quot.sound`, `propext` |
