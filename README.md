# Envelope Comparison Matrices and PPT-Squared Separability Criteria for Diagonal-Orthogonal Covariant Quantum Channels

Pure-kernel Lean 4 + Mathlib formalization (`DOCQuantumChannels`, `42` compared theorems proved in `Solution.lean` and the audited library, `69` audited public library declarations explicitly listed in `DOCQuantumChannels/Verify.lean`, `0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only; `Challenge.lean` holds the intentional Palomar Comparator `sorry` placeholders against which Palomar Comparator checks `Solution.lean`) packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/doc-quantum-channels-envelope-ppt-squared
- **Repository:** https://github.com/mathdiscoveries/doc-quantum-channels-envelope-ppt-squared
- **License:** Apache-2.0

## Scope

- **100% pure-kernel Lean 4 + Mathlib coverage (`29 of 29` main results, `42 of 42` claims including `13 of 13` abstract-level claims, `42` compared theorems, `0` external barriers), grouped into seven parts:**
  1. **Part 1 (`DOCQuantumChannels/ChoiAlgebra.lean`):** Quantum channel (`IsChoiChannel`), PPT (`IsPPTChannel`), partial-transpose intertwining, and two-sided entanglement-breaking (`IsEntanglementBreaking`) composition algebra on `ChoiMatrix d`.
  2. **Part 2 (`DOCQuantumChannels/DOCEmbedding.lean`):** Exact Choi embedding `docChoi A B C`, partial-transpose duality `partialTranspose (docChoi A B C) = docChoi A C B`, composition formula, and block PPT characterization.
  3. **Part 3 (`DOCQuantumChannels/EnvelopeTCP2.lean`):** Constructive Schur-complement scaling on positive semidefinite `Z`-matrices (`zMatrix_psd_pos_scaling`), four-way equivalence characterizing `IsTCP2 A B C` (for common-diagonal `A >= 0`, Hermitian `B, C`) via off-diagonal pairwise norm bounds `max(||B_{ij}||^2, ||C_{ij}||^2) <= Re(A_{ij}) Re(A_{ji})` together with positive semidefiniteness of `envelopeMatrix A B C` (and equivalently positive scaling `u > 0` or weighted allocation `W`), and constructive entanglement-breaking synthesis (`tcp2_implies_docChoi_eb`, re-proving Singh–Nechita 2022, Theorems 3.9–3.10 and Proposition 3.12).
  4. **Part 4 (`DOCQuantumChannels/EnvelopeTCP2.lean`):** For compositions of two PPT DOC channels, positive semidefiniteness of `envelopeMatrix` is equivalent to membership in `TCP_d^2` (`doc_compose_tcp2_iff_envelope_psd`), together with an active-edge `ℓ_1`-coherence row-sum test inside `TCP_d^2` (`doc_compose_l1_coherence_eb`) and constructive re-proof and strict subsumption of Nechita–Park (2025, Proposition 6.2) by `M_env >= 0` (`nechita_park_implies_envelope_psd`).
  5. **Part 5 (`DOCQuantumChannels/EnvelopeTCP2.lean`):** Hybrid Core-Plus-Envelope Separability Theorem (`doc_core_plus_envelope_eb`).
  6. **Part 6 (`DOCQuantumChannels/WitnessesDim5Dim4.lean`):** Explicit rational `d = 5` Horn bound-entangled DOC witness `C_Horn5` (`IsPPTChannel`, `¬ IsEntanglementBreaking` via Diananda 1962 polynomial identity and Hall–Newman 1963 Horn copositivity, exact normalized correlation ranks `rank R = rank S = 5` and `κ = 2` with strict violations of Márquez González 2026 Corollary 2 and Nechita–Park 2025 Proposition 6.2 on `C_Horn5 ∘ C_Horn5`, and 35-slot rational rank-one product square decomposition).
  7. **Part 7 (`DOCQuantumChannels/WitnessesDim5Dim4.lean`):** Explicit rational `d = 4` bound-entangled DOC witness `C_4` (`IsPPTChannel`, `¬ IsEntanglementBreaking` via 3-cycle Cauchy-Schwarz equality rigidity, escape `¬ IsTCP2` with `e^T M_env e = -1/3`, exact normalized correlation ranks `rank R = rank S = 2` and `κ = 2` with strict violations of Márquez González 2026 Corollary 2 and Nechita–Park 2025 Proposition 6.2, and 24-slot rational rank-one product square decomposition).

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **Man-Duen Choi**, *"Completely positive linear maps on complex matrices"* (`https://doi.org/10.1016/0024-3795(75)90075-0`) — Abstract and bibliographic metadata read. Origin of the Choi-matrix characterization of complete positivity underlying `ChoiMatrix` and `IsPPTChannel`.
- **Asher Peres**, *"Separability criterion for density matrices"* (`https://doi.org/10.1103/PhysRevLett.77.1413`) — Abstract and bibliographic metadata read. Origin of the positive-partial-transpose condition used in `IsPPTChannel` and `partialTranspose`.
- **P. H. Diananda**, *"On non-negative forms in real variables some or all of which are non-negative"* (`https://doi.org/10.1017/S0305004100036185`) — Abstract and publisher bibliographic metadata read (full text paywalled). Source of the sum-of-squares identity for the 5×5 Horn form, re-proved from first principles by `horn_diananda_identity` (C32).
- **Marshall Hall Jr. and Morris Newman**, *"Copositive and completely positive quadratic forms"* (`https://doi.org/10.1017/S0305004100036951`) — Abstract and publisher bibliographic metadata read (full text paywalled). Presents the 5-variable Horn copositive form on which `A_5` / `C_Horn5` are modeled; its copositivity is re-proved from first principles by `horn_copositive` (C33).
- **Michael Horodecki, Peter W. Shor, and Mary Beth Ruskai**, *"Entanglement Breaking Channels"* (`https://doi.org/10.1142/S0129055X03001709`) — Abstract and bibliographic metadata read. Establishes the separability characterization of entanglement-breaking channels via the Choi matrix.
- **Matthias Christandl, Alexander Müller-Hermes, and Michael M. Wolf**, *"When Do Composed Maps Become Entanglement Breaking?"* (`https://doi.org/10.1007/s00023-019-00774-7`) — Abstract and bibliographic metadata read. Proves the PPT-squared conjecture in dimension d = 3.
- **Satvik Singh and Ion Nechita**, *"Diagonal unitary and orthogonal symmetries in quantum theory"* (`https://doi.org/10.22331/q-2021-08-09-519`) — Abstract and bibliographic metadata read. Introduces triplewise completely positive (TCP) matrix triples and diagonal orthogonal covariant (DOC) quantum channels.
- **Satvik Singh and Ion Nechita**, *"The PPT2 conjecture holds for all Choi-type maps"* (`https://doi.org/10.1007/s00023-022-01166-0`) — Full text consulted (`arXiv:2011.03809v2`). Theorems 3.9–3.10 and Proposition 3.12 prove `TCP_d^2 ⊆ EB` for DOC Choi matrices, re-proved constructively by `tcp2_implies_docChoi_eb` (C26); also characterizes factor-width-2 PSD and PCP cones via comparison matrices, leaves the `TCP_d^2` characterization gap resolved by the four-way equivalence in Part 3 (C25), and poses Conjecture 5.1.
- **Ion Nechita and Sang-Jun Park**, *"Random covariant quantum channels"* (`https://doi.org/10.1007/s00023-025-01558-y`, `Ann. Henri Poincaré 27(3) (2025), 847-907`, `arXiv:2403.03667v2`) — Full text consulted (`arXiv:2403.03667v2`). Proposition 6.2 (uniform `1/(d-1)` diagonal split implies entanglement breaking for composed PPT DOC channels) is re-proved from first principles by `nechita_park_implies_envelope_psd` (C29), which also places it strictly inside `TCP_d^2`; the rational witnesses in Parts 6–7 (C34–C42) separate it over `Q`.
- **Samuel Marquez Gonzalez**, *"Toroidal-Core Certificates for PPT-Squared Diagonal Orthogonal Covariant Channels"* (`https://arxiv.org/abs/2609.32979`) — Full text consulted (`arXiv:2609.32979v1`). Introduces toroidal-core sufficient conditions for DOC PPT-squared, unified with envelope-PSD residuals in Part 5 (C31) and separated by rational witnesses in Parts 6–7 (C34–C42).
- **Siddhartha Das, Stefan Bäuml, and Karol Horodecki**, *"The composition of any two PPT channels is key breaking"* (`https://arxiv.org/abs/2612.02372`) — Abstract and bibliographic metadata read. Proves key-breaking composition in all finite dimensions and surveys high-dimensional entanglement-breaking counterexamples.
- **Tejasvi Singh Tomar**, *"On the minimal dimension of range-criterion counterexamples to the PPT² conjecture"* (`https://doi.org/10.5281/zenodo.23715651`) — Abstract and bibliographic metadata read. Rules out range-criterion counterexamples to PPT-squared on `M_4` and `M_5`.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local Lean 4 kernel checks (`lake build`, `DOCQuantumChannels/Verify.lean`, and local specification comparisons recorded in `DOCQuantumChannels/receipt.json`) and an automated statement-fidelity assessment (`DOCQuantumChannels/fidelity.json`) have been run; independent Palomar Comparator verification of `Solution.lean` against `Challenge.lean` and automated editorial review take place in the Palomar submission pipeline after submission.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `source_sha256` records reader-copy edits, and `dossier_sha256` records Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
