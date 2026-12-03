# `DOCQuantumChannels` Library Modules

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

- `Defs.lean`: Core Choi-matrix, DOC channel, envelope comparison matrix (`envelopeMatrix`), `IsTCP2`, `coherenceRowSum`, `d = 5` Horn witness (`A_5`, `C_Horn5`, `hornWitnessFunctional`), and `d = 4` witness (`A_4`, `B_4`, `C_4`) definitions (`21` public definitions).
- `ChoiAlgebra.lean`: Theorem 1 — quantum channel, PPT, partial-transpose intertwining, and two-sided entanglement-breaking ideal composition algebra (`12` public theorems).
- `DOCEmbedding.lean`: Theorem 2 — `docChoi` linearity, partial-transpose swap `B ↔ C`, DOC composition formula, and exact `PosSemidef` / `IsPPTChannel` characterizations (`7` public theorems).
- `EnvelopeTCP2.lean`: Theorems 3, 4, and 5 — constructive Schur-complement scaling on PSD `Z`-matrices, 4-way `TCP_d^2` equivalence (pairwise norm bounds plus `M_env >= 0`), constructive `docChoi` separability, composed PPT DOC `M_env >= 0` characterization, active-edge `ℓ_1`-coherence test inside `TCP_d^2`, strict Nechita-Park subsumption by `M_env >= 0`, and hybrid core-plus-envelope separability (`12` public theorems).
- `WitnessesDim5Dim4.lean`: Theorems 6 and 7 — explicit rational `d = 5` (`C_Horn5`, 35-slot rational square decomposition) and `d = 4` (`C_4`, escaping `TCP_4^2`, 24-slot rational square decomposition) bound-entangled DOC separation witnesses (`11` public theorems).
- `Sanity.lean`: Affirmative and negative kernel-checked definition tests for all `21` public definitions plus canonical non-vacuity witnesses (`∃ ..., True`) for every binder-bearing compared theorem.
- `Verify.lean`: `#check` and `#print axioms` audit across all `63` public library declarations.
