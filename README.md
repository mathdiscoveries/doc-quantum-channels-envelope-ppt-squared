# Envelope Comparison Matrices and PPT-Squared Separability Criteria for Diagonal-Orthogonal Covariant Quantum Channels

Pure-kernel Lean 4 + Mathlib formalization (`DOCQuantumChannels`, `42` compared theorems across `Challenge.lean` / `Solution.lean` / `comparator.json`, `63` audited public library declarations in `DOCQuantumChannels/Verify.lean`, `0 sorry` outside `Challenge.lean`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/doc-quantum-channels-envelope-ppt-squared
- **Repository:** https://github.com/mathdiscoveries/doc-quantum-channels-envelope-ppt-squared
- **License:** Apache-2.0

## Scope

- **100% pure-kernel Lean 4 + Mathlib coverage (`7 of 7` analytical theorems, `42` compared theorems, `0` external barriers):**
  1. **Theorem 1 (`DOCQuantumChannels/ChoiAlgebra.lean`):** Quantum channel (`IsChoiChannel`), PPT (`IsPPTChannel`), partial-transpose intertwining, and two-sided entanglement-breaking (`IsEntanglementBreaking`) composition algebra on `ChoiMatrix d`.
  2. **Theorem 2 (`DOCQuantumChannels/DOCEmbedding.lean`):** Exact Choi embedding `docChoi A B C`, partial-transpose duality `partialTranspose (docChoi A B C) = docChoi A C B`, composition formula, and block PPT characterization.
  3. **Theorem 3 (`DOCQuantumChannels/EnvelopeTCP2.lean`):** Constructive Schur-complement scaling on positive semidefinite `Z`-matrices (`zMatrix_psd_pos_scaling`), four-way equivalence characterizing `IsTCP2 A B C` (for common-diagonal `A >= 0`, Hermitian `B, C`) via off-diagonal pairwise norm bounds `max(||B_{ij}||^2, ||C_{ij}||^2) <= Re(A_{ij}) Re(A_{ji})` together with positive semidefiniteness of `envelopeMatrix A B C` (and equivalently positive scaling `u > 0` or weighted allocation `W`), and constructive entanglement-breaking synthesis (`tcp2_implies_docChoi_eb`).
  4. **Theorem 4 (`DOCQuantumChannels/EnvelopeTCP2.lean`):** For compositions of two PPT DOC channels, positive semidefiniteness of `envelopeMatrix` is equivalent to membership in `TCP_d^2` (`doc_compose_tcp2_iff_envelope_psd`), together with an active-edge `ℓ_1`-coherence row-sum test inside `TCP_d^2` (`doc_compose_l1_coherence_eb`) and strict subsumption of Nechita-Park (2025, Proposition 6.2) by `M_env >= 0` (`nechita_park_implies_envelope_psd`).
  5. **Theorem 5 (`DOCQuantumChannels/EnvelopeTCP2.lean`):** Hybrid Core-Plus-Envelope Separability Theorem (`doc_core_plus_envelope_eb`).
  6. **Theorem 6 (`DOCQuantumChannels/WitnessesDim5Dim4.lean`):** Explicit rational `d = 5` Horn bound-entangled DOC witness `C_Horn5` (`IsPPTChannel`, `¬ IsEntanglementBreaking` via Diananda polynomial identity, strict violations of the stated inequalities of Marquez Gonzalez 2026 and Nechita-Park 2025 on `C_Horn5 ∘ C_Horn5`, and 35-slot rational rank-one product square decomposition).
  7. **Theorem 7 (`DOCQuantumChannels/WitnessesDim5Dim4.lean`):** Explicit rational `d = 4` bound-entangled DOC witness `C_4` (`IsPPTChannel`, `¬ IsEntanglementBreaking` via 3-cycle Cauchy-Schwarz equality rigidity, escape `¬ IsTCP2` with `e^T M_env e = -1/3`, strict violations of the stated inequalities of Marquez Gonzalez 2026 and Nechita-Park 2025, and 24-slot rational rank-one product square decomposition).

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **Michael Horodecki, Peter W. Shor, and Mary Beth Ruskai**, *"Entanglement Breaking Channels"* (`https://doi.org/10.1142/S0129055X03001709`) — Establishes the separability characterization of entanglement-breaking channels via the Choi matrix.
- **Matthias Christandl, Alexander Müller-Hermes, and Michael M. Wolf**, *"When Do Composed Maps Become Entanglement Breaking?"* (`https://doi.org/10.1007/s00023-019-00774-7`) — Full text consulted. Proves the PPT-squared conjecture in dimension d = 3.
- **Satvik Singh and Ion Nechita**, *"Diagonal unitary and orthogonal symmetries in quantum theory"* (`https://doi.org/10.22331/q-2021-08-09-519`) — Full text consulted. Introduces triplewise completely positive (TCP) matrix triples and diagonal orthogonal covariant (DOC) quantum channels.
- **Satvik Singh and Ion Nechita**, *"The PPT2 conjecture holds for all Choi-type maps"* (`https://doi.org/10.1007/s00023-022-01166-0`) — Full text consulted. Characterizes factor-width-2 PSD and PCP cones via comparison matrices, notes the characterization gap for TCP_d^2 resolved by Theorem 3 here, and poses Conjecture 5.1 for DOC channels.
- **Ion Nechita and Sang-Jun Park**, *"Random covariant quantum channels"* (`https://arxiv.org/abs/2403.03667`) — Full text consulted. Establishes Proposition 6.2 (uniform 1/(d-1) diagonal split for composed PPT DOC channels), which Theorem 4(3) (M_env >= 0) strictly subsumes and Theorems 6-7 separate over Q.
- **Samuel Marquez Gonzalez**, *"Toroidal-Core Certificates for PPT-Squared Diagonal Orthogonal Covariant Channels"* (`https://arxiv.org/abs/2609.32979`) — Full text consulted. Introduces toroidal-core sufficient conditions for DOC PPT-squared, unified with envelope-PSD residuals in Theorem 5 and separated by rational witnesses in Theorems 6-7.
- **Siddhartha Das, Stefan Bäuml, and Karol Horodecki**, *"The composition of any two PPT channels is key breaking"* (`https://arxiv.org/abs/2612.02372`) — Full text consulted. Proves key-breaking composition in all finite dimensions and surveys high-dimensional entanglement-breaking counterexamples.
- **Kias Henry**, *"An Exact Entanglement-Breaking Index for the Explicit 21-Dimensional PPT-Square Counterexample"* (`https://doi.org/10.5281/zenodo.23994843`) — Determines exact entanglement-breaking index 3 for the 21-dimensional PPT-squared counterexample.
- **Tejasvi Singh Tomar**, *"On the minimal dimension of range-criterion counterexamples to the PPT² conjecture"* (`https://doi.org/10.5281/zenodo.23715651`) — Full text consulted. Rules out range-criterion counterexamples to PPT-squared on M_4 and M_5.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Full pure-kernel Lean 4 checking, Palomar Comparator verification (`42/42` compared theorems), and an independent blind cross-family statement-fidelity audit are recorded in `DOCQuantumChannels/audit.md` and `DOCQuantumChannels/fidelity.json`; this package has not yet been submitted to the external Palomar Registry.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
