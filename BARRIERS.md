# External Compute Barriers and Max-Compared-Lean Audit (`doc-quantum-channels-envelope-ppt-squared`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Summary

All **42 of 42 cataloged claims** (all **29 of 29 main results**, including all **13 of 13 abstract-level claims**, plus **13 supporting lemmas**; 100%) of `doc-quantum-channels-envelope-ppt-squared` are proved completely in pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`; `Solution.lean` and the proved library contain zero `sorry`, zero `native_decide`, and standard axioms `{propext, Classical.choice, Quot.sound}` only, whereas `Challenge.lean` holds the `42` intentional Palomar Comparator `sorry` placeholders), exposed across **42 compared theorems** in `Challenge.lean` / `Solution.lean` / `comparator.json`, with **69 explicit axiom queries** for the core library in `DOCQuantumChannels/Verify.lean` (`27` definitions plus `42` core theorems; `DOCQuantumChannels/Sanity.lean` contains `88` additional public theorems with a separate verification record in `DOCQuantumChannels/receipt.json`; Palomar Registry submission is pending):

- **Complete in pure-kernel Lean 4 with zero external compute certificates (`29 of 29` main results, `42 of 42` cataloged claims, 100%):** Parts 1–7 below.
- **Split (`0 of 29` main results):** None.
- **Written-only (`0 of 29` main results):** None.
- **Open external compute barriers (`0`):** None.

| Part / Group | Status | Compared Declarations (`DOCQuantumChannels.*`) | External Compute Boundary (if any) |
|---|---|---|---|
| **Foundational Identity & Involution (`5`)** | Complete in Lean 4 | `partialTranspose_involutive`, `choiId_{isTracePreserving,posSemidef,isChoiChannel}`, `choiCompose_id_left_and_right` | None |
| **Part 1** (Choi channel, PPT, and two-sided EB ideal composition algebra) | Complete in Lean 4 | `choiCompose_{isTracePreserving,posSemidef,isChoiChannel,partialTranspose,isPPTChannel,eb_of_right,eb_of_left}` | None |
| **Part 2** (DOC Choi embedding, partial-transpose duality, composition for two triples each with a common diagonal, and PPT characterization for a common-diagonal triple) | Complete in Lean 4 | `docChoi_{add,partialTranspose,compose,isTracePreserving_iff,posSemidef_iff,isPPTChannel_iff}`, `docCompose_hasCommonDiag` | None |
| **Part 3** (Constructive Schur scaling & 4-way `TCP_d^2` equivalence via pairwise bounds and envelope PSD for common-diagonal triples with entrywise real nonnegative `A` and Hermitian `B, C` + EB synthesis) | Complete in Lean 4 | `zMatrix_psd_pos_scaling`, `tcp2_implies_envelope_psd_and_props`, `envelope_psd_iff_pos_scaling`, `pos_scaling_iff_weighted_split`, `tcp2_iff_envelope_psd`, `tcp2_four_way_equiv`, `tcp2_implies_docChoi_eb` | None |
| **Part 4** (Composition of PPT DOC channels given by common-diagonal triples. Under the composed pairwise bounds, the envelope criterion follows from the active-edge `ℓ_1` test or, for `d ≥ 2`, the Nechita–Park uniform split (2025, Prop. 6.2). The Horn square shows strictness for the split (C37–C38 and C21).) | Complete in Lean 4 | `doc_compose_tcp2_iff_envelope_psd`, `doc_compose_l1_coherence_eb`, `nechita_park_implies_envelope_psd` | None |
| **Part 5** (Hybrid Core-Plus-Envelope Separability Theorem) | Complete in Lean 4 | `isEntanglementBreaking_add`, `doc_core_plus_envelope_eb` | None |
| **Part 6** (Explicit rational `d = 5` Horn bound-entangled DOC witness `C_Horn5` & 35-term rational square decomposition) | Complete in Lean 4 | `horn_diananda_identity`, `horn_copositive`, `cHorn5_isPPTChannel`, `hornWitnessFunctional_nonneg_of_eb`, `cHorn5_not_eb`, `cHorn5_sq_fails_gonzalez_and_nechitaPark`, `cHorn5_sq_eb_35_terms` | None |
| **Part 7** (Explicit rational `d = 4` bound-entangled DOC witness `C_4` whose square has a composed triple outside `TCP_4^2` and a 24-slot rational product decomposition) | Complete in Lean 4 | `c4_isPPTChannel`, `c4_not_eb`, `c4_sq_not_tcp2_and_fails_prior`, `c4_sq_eb_24_terms` | None |

## Remaining External Compute-Scale Boundaries (`0`)

None. No custom `axiom` and no external computational certificate remain anywhere in the formalization (`29 of 29` main results, `42 of 42` cataloged claims = `100%` pure-kernel Lean 4). The companion paper's comparison with the Section V example of Márquez González (2026) (`a = 2`, `Z = J_4`) is an exact rational computation of the paper, outside the 42 cataloged claims. Auxiliary numerical seesaw explorations archived at `https://mathdiscoveries.org/results/doc-quantum-channels-envelope-ppt-squared` are exploratory context only and are not part of any theorem statement.
