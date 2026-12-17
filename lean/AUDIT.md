# Kernel axiom audit

Lean reported dependencies for 22 distinct declarations in 22 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 9.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BogomolovDrinfeld.lemma_2_1_height_comparison` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BogomolovDrinfeld.lemma_2_1_part1` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BogomolovDrinfeld.lemma_2_1_part2` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BogomolovDrinfeld.lemma_2_3` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BogomolovDrinfeld.lemma_4_2_coefficients_vanish` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `BogomolovDrinfeld.lemma_4_2_final_step` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `BogomolovDrinfeld.powers_injective` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `BogomolovDrinfeld.prop_1_3_part2_rank_classes` | 22 | `propext` |
| `BogomolovDrinfeld.prop_1_3_part3_equal_ranks` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `BogomolovDrinfeld.prop_4_3_part3_exponents` | 21 | `propext` |
| `BogomolovDrinfeld.prop_5_2` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BogomolovDrinfeld.setup_equal_degree` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BogomolovDrinfeld.step_3_3_power_mean` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `BogomolovDrinfeld.step_3_4_contradiction` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BogomolovDrinfeld.step_3_4_weight_bound` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BogomolovDrinfeld.step_4_2_1_frobenius_descent` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `BogomolovDrinfeld.tate_limit_polynomial` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `BogomolovDrinfeld.theorem_1_1_one_imp_three` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `BogomolovDrinfeld.theorem_1_1_small_differences` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `BogomolovDrinfeld.theorem_1_1_three_imp_one_of_inputs` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `BogomolovDrinfeld.theorem_1_2` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `BogomolovDrinfeld.theorem_5_1_of_inputs` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
