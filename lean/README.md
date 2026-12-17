# Lean proofs: A Bogomolov Theorem for Products of Drinfeld Modules of Arbitrary Ranks

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_bogomolov-conjecture-products-drinfeld-modules).

This folder proves in Lean 4, with Lean's mathematical library, the deductions of the paper that live in algebra, topology and real analysis. Proved outright: the exponent bookkeeping of Section 1, Lemma 2.1(1) for the paper's polynomial endomorphisms (the Tate limit exists), the finite weighted-sum step of Lemma 2.1(2), the counting steps of Theorem 3.1, a polynomial step of Lemma 4.2, the Frobenius descent identity of Step 4.2.1, the exponent computation of Proposition 4.3(3), and the arithmetic of Proposition 1.3(2)–(3). Proved from named facts outside the formalization (Northcott's theorem, the Weil height inequality, Denis's height facts, algebraic-group facts, the estimate the paper derives from Siu's inequality): the summation step of Lemma 2.1(3), Lemma 2.3, Theorem 5.1, Proposition 5.2 in an abstract form, the final step of Lemma 4.2, and the direction (3) ⇒ (1) of Theorem 1.1. The direction (1) ⇒ (3) of Theorem 1.1 is proved from Theorems 3.1 and 4.1 together with the height facts and the inputs of Theorem 5.1, and Theorem 1.2 from Theorem 1.1 and the density of torsion in the torsion translates of `S`-stable subgroups (Proposition 5.2). Theorems 3.1 and 4.1, Propositions 2.2 and 2.4 and Proposition 4.3(1)–(2) use non-archimedean analytic geometry and arithmetic intersection theory that are not in Lean's library; they are not formalized, so the main theorem is not formalized as a whole. Every theorem uses only Lean's three standard axioms.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 22 distinct declarations across 22 mapped rows (9 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
