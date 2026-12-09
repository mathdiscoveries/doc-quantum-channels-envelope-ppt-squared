# `DOCQuantumChannels` Library Modules

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

- `Defs.lean`: Core Choi-matrix, DOC channel, envelope comparison matrix (`envelopeMatrix`), `IsTCP2`, `coherenceRowSum`, Márquez González (2026) normalized correlation matrices and toroidalization factor (`mgSH`, `mgSK`, `mgQ`, `mgCorrR`, `mgCorrS`, `mgKappa`), `d = 5` Horn witness (`A_5`, `C_Horn5`, `hornWitnessFunctional`), and `d = 4` witness (`A_4`, `B_4`, `C_4`) definitions (`27` public definitions).
- `ChoiAlgebra.lean`: Part 1 — quantum channel, PPT, partial-transpose intertwining, and two-sided entanglement-breaking ideal composition algebra (`12` public theorems).
- `DOCEmbedding.lean`: Part 2 — `docChoi` linearity, partial-transpose swap `B ↔ C`, DOC composition formula, and exact `PosSemidef` / `IsPPTChannel` characterizations (`7` public theorems).
- `EnvelopeTCP2.lean`: Parts 3–5 — constructive Schur-complement scaling on PSD `Z`-matrices, 4-way `TCP_d^2` equivalence (pairwise norm bounds plus `M_env >= 0`), constructive `docChoi` separability, composed PPT DOC `M_env >= 0` characterization, active-edge `ℓ_1`-coherence test inside `TCP_d^2`, re-proof and strict subsumption of Nechita–Park (2025, Proposition 6.2) by `M_env >= 0`, and hybrid core-plus-envelope separability (`12` public theorems).
- `WitnessesDim5Dim4.lean`: Parts 6–7 — explicit rational `d = 5` (`C_Horn5`, 35-slot rational square decomposition) and `d = 4` (`C_4`, escaping `TCP_4^2`, 24-slot rational square decomposition) bound-entangled DOC separation witnesses (`11` public theorems).
- `Sanity.lean`: Affirmative and negative kernel-checked definition tests for all `27` public definitions plus canonical non-vacuity witnesses (`∃ ..., True`) for every binder-bearing compared theorem.
- `Verify.lean`: `#check` and `#print axioms` audit across the `69` explicitly listed core library declarations (`27` definitions in `Defs.lean` and `42` core theorems across `ChoiAlgebra`, `DOCEmbedding`, `EnvelopeTCP2`, and `WitnessesDim5Dim4`; the `88` public sanity theorems in `Sanity.lean` are verified separately and recorded in `receipt.json`).
