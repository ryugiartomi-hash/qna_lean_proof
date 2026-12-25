# qna_lean_proof

![Static Badge](https://img.shields.io/badge/Lean-4_core-blue)
![Static Badge](https://img.shields.io/badge/deps-none-brightgreen)
![Static Badge](https://img.shields.io/badge/sorry-0-brightgreen)

Deductive validity checks and Lean 4 minimal modal logic K formalizations for the "Quantum Nomological Argument" quantum-vacuum paper.

Lean 4 (core only, zero external dependencies) formalization of the deductive structure in **Quantum Nomological Argument: Why Nothingness is Mathematically Undefined** by Ryu Pratama Giartomi.

## Build and Verify

Run from the repository root with Lean 4 installed:

```sh
lake build
```

A clean build compiles all modules (17 jobs) with no `sorry`, no `admit`, and no custom global `axiom` declarations.

## Module Structure

- `QNA.lean` — Root module importing all six submodules.
- `QNA/Modal.lean` — Minimal normal nomological modality (`BoxN`, `DiamondN`) relative to `satisfiesL`, proving only `(N-Nec)` (`n_nec`) and `(K)` (`axiom_k`), with no `T`, `4`, or `5` axioms.
- `QNA/CoreQFT.lean` — Abstract real scalar interface (`ScalarModel`), canonical commutation relations (`L1`), state normalization (`L2`), standard deviation (`stddevOf`), definitions `F` (`Df1`) and `Qf` (`Df2`), and documentation of Remark 1 (why the Mandelstam–Tamm energy–time relation is not used as a basic premise).
- `QNA/Derivation.lean` — Proofs of `P1` (`lemma_1`), `P1 → F` (`lemma_2`), `F → Qf` (`lemma_3` / `Ax1`), direct CCR derivation `Qf` (`corollary_1`), and the 7-step modal derivation `theorem_1` (`□N F ∧ □N (F → Qf) ∧ □N Qf`).
- `QNA/GroundBase.lean` — Planck scales (`Df3`), Ground Base regime (`Df4`), non-geometric predicate `reducesTo` (`Df5`, modeled as a primitive relation rather than material implication), the semiclassical extension `LStar` (`lemma_4`, `P4`), the 9-step derivation of `P3` (`theorem_P3`) and `boxN_P3`, and the separate ontological postulate `OntologicalPostulate` (`Ax2`).
- `QNA/Witness.lean` — Minimal toy inhabitants (`nonempty_NomologicalLaws`, `nonempty_LStar`) over `Nat` showing the structure premises are jointly satisfiable (not a physical Hilbert-space model).
- `QNA/Audit.lean` — Prints global kernel axiom dependencies for every main declaration via `#print axioms`.

## Axiom Audit

Output of `lake build`:

- Constructive (no axioms): `QNA.n_nec`, `QNA.axiom_k`, `QNA.lemma_1`, `QNA.lemma_2`, `QNA.theorem_P3`, `QNA.boxN_P3`.
- Standard Lean classical axioms only (`propext`, `Classical.choice`, `Quot.sound`): `QNA.lemma_3`, `QNA.corollary_1`, `QNA.theorem_1` (via `Classical.byContradiction`).

## Scope and Modeling Boundaries

Because this project uses core Lean 4 without Mathlib, `#print axioms` reports global kernel axioms only. Physical and structural assumptions are kept explicit as fields inside Lean `structure` types rather than global `axiom` declarations:

1. `NomologicalLaws` packages `ScalarModel`, `L1`, `L2`, the Robertson bound, and minimal non-degeneracy conditions (`witnessState`, `f0`, `g0`, `inner_ne`, `zero_phi_stddev`, `zero_phi_comm`, `scaleI_ne_zero`).
2. `LStar` separates the semiclassical order-of-magnitude estimate (`lemma_4`) and perturbative stability assumption (`P4`) from `L`, so `theorem_1` and `corollary_1` do not depend on quantum gravity.
3. `OntologicalPostulate` isolates `Ax2` from both `L` and `LStar`.
4. `QNA/Witness.lean` establishes logical satisfiability via a finite toy model over `Nat` rather than an infinite-dimensional QFT construction.

## Citation

```bibtex
@misc{giartomi2026qna,
  author       = {Giartomi, Ryu Pratama},
  title        = {Quantum Nomological Argument: Why Nothingness is Mathematically Undefined},
  year         = {2026},
  howpublished = {GitHub repository: ryugiartomi-hash/qna\_lean\_proof}
}
```
