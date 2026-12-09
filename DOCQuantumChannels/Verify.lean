/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DOCQuantumChannels

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Pure-Kernel Axiom & Signature Verification Audit for `DOCQuantumChannels`

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Checks `#check @...` and `#print axioms ...` on the 69 core library declarations explicitly
listed below (27 definitions in `DOCQuantumChannels.Defs` and 42 core theorems across
`ChoiAlgebra`, `DOCEmbedding`, `EnvelopeTCP2`, and `WitnessesDim5Dim4`; the 88 additional
public theorems in `DOCQuantumChannels/Sanity.lean` are verified separately and recorded in
`receipt.json`).
Every audited declaration must depend solely on `{propext, Classical.choice, Quot.sound}`.
-/

-- === DOCQuantumChannels.Defs (27 declarations) ===
#check @DOCQuantumChannels.ChoiMatrix
#print axioms DOCQuantumChannels.ChoiMatrix
#check @DOCQuantumChannels.partialTranspose
#print axioms DOCQuantumChannels.partialTranspose
#check @DOCQuantumChannels.IsTracePreserving
#print axioms DOCQuantumChannels.IsTracePreserving
#check @DOCQuantumChannels.IsChoiChannel
#print axioms DOCQuantumChannels.IsChoiChannel
#check @DOCQuantumChannels.IsPPTChannel
#print axioms DOCQuantumChannels.IsPPTChannel
#check @DOCQuantumChannels.choiCompose
#print axioms DOCQuantumChannels.choiCompose
#check @DOCQuantumChannels.choiId
#print axioms DOCQuantumChannels.choiId
#check @DOCQuantumChannels.IsEntanglementBreaking
#print axioms DOCQuantumChannels.IsEntanglementBreaking
#check @DOCQuantumChannels.HasCommonDiag
#print axioms DOCQuantumChannels.HasCommonDiag
#check @DOCQuantumChannels.docChoi
#print axioms DOCQuantumChannels.docChoi
#check @DOCQuantumChannels.docComposeH
#print axioms DOCQuantumChannels.docComposeH
#check @DOCQuantumChannels.docComposeK
#print axioms DOCQuantumChannels.docComposeK
#check @DOCQuantumChannels.envelopeMatrix
#print axioms DOCQuantumChannels.envelopeMatrix
#check @DOCQuantumChannels.IsTCP2
#print axioms DOCQuantumChannels.IsTCP2
#check @DOCQuantumChannels.coherenceRowSum
#print axioms DOCQuantumChannels.coherenceRowSum
#check @DOCQuantumChannels.mgSH
#print axioms DOCQuantumChannels.mgSH
#check @DOCQuantumChannels.mgSK
#print axioms DOCQuantumChannels.mgSK
#check @DOCQuantumChannels.mgQ
#print axioms DOCQuantumChannels.mgQ
#check @DOCQuantumChannels.mgCorrR
#print axioms DOCQuantumChannels.mgCorrR
#check @DOCQuantumChannels.mgCorrS
#print axioms DOCQuantumChannels.mgCorrS
#check @DOCQuantumChannels.mgKappa
#print axioms DOCQuantumChannels.mgKappa
#check @DOCQuantumChannels.A_5
#print axioms DOCQuantumChannels.A_5
#check @DOCQuantumChannels.C_Horn5
#print axioms DOCQuantumChannels.C_Horn5
#check @DOCQuantumChannels.hornWitnessFunctional
#print axioms DOCQuantumChannels.hornWitnessFunctional
#check @DOCQuantumChannels.A_4
#print axioms DOCQuantumChannels.A_4
#check @DOCQuantumChannels.B_4
#print axioms DOCQuantumChannels.B_4
#check @DOCQuantumChannels.C_4
#print axioms DOCQuantumChannels.C_4

-- === DOCQuantumChannels.ChoiAlgebra (12 declarations) ===
#check @DOCQuantumChannels.partialTranspose_involutive
#print axioms DOCQuantumChannels.partialTranspose_involutive
#check @DOCQuantumChannels.choiId_isTracePreserving
#print axioms DOCQuantumChannels.choiId_isTracePreserving
#check @DOCQuantumChannels.choiId_posSemidef
#print axioms DOCQuantumChannels.choiId_posSemidef
#check @DOCQuantumChannels.choiId_isChoiChannel
#print axioms DOCQuantumChannels.choiId_isChoiChannel
#check @DOCQuantumChannels.choiCompose_id_left_and_right
#print axioms DOCQuantumChannels.choiCompose_id_left_and_right
#check @DOCQuantumChannels.choiCompose_isTracePreserving
#print axioms DOCQuantumChannels.choiCompose_isTracePreserving
#check @DOCQuantumChannels.choiCompose_posSemidef
#print axioms DOCQuantumChannels.choiCompose_posSemidef
#check @DOCQuantumChannels.choiCompose_isChoiChannel
#print axioms DOCQuantumChannels.choiCompose_isChoiChannel
#check @DOCQuantumChannels.choiCompose_partialTranspose
#print axioms DOCQuantumChannels.choiCompose_partialTranspose
#check @DOCQuantumChannels.choiCompose_isPPTChannel
#print axioms DOCQuantumChannels.choiCompose_isPPTChannel
#check @DOCQuantumChannels.choiCompose_eb_of_right
#print axioms DOCQuantumChannels.choiCompose_eb_of_right
#check @DOCQuantumChannels.choiCompose_eb_of_left
#print axioms DOCQuantumChannels.choiCompose_eb_of_left

-- === DOCQuantumChannels.DOCEmbedding (7 declarations) ===
#check @DOCQuantumChannels.docChoi_add
#print axioms DOCQuantumChannels.docChoi_add
#check @DOCQuantumChannels.docCompose_hasCommonDiag
#print axioms DOCQuantumChannels.docCompose_hasCommonDiag
#check @DOCQuantumChannels.docChoi_partialTranspose
#print axioms DOCQuantumChannels.docChoi_partialTranspose
#check @DOCQuantumChannels.docChoi_compose
#print axioms DOCQuantumChannels.docChoi_compose
#check @DOCQuantumChannels.docChoi_isTracePreserving_iff
#print axioms DOCQuantumChannels.docChoi_isTracePreserving_iff
#check @DOCQuantumChannels.docChoi_posSemidef_iff
#print axioms DOCQuantumChannels.docChoi_posSemidef_iff
#check @DOCQuantumChannels.docChoi_isPPTChannel_iff
#print axioms DOCQuantumChannels.docChoi_isPPTChannel_iff

-- === DOCQuantumChannels.EnvelopeTCP2 (12 declarations) ===
#check @DOCQuantumChannels.zMatrix_psd_pos_scaling
#print axioms DOCQuantumChannels.zMatrix_psd_pos_scaling
#check @DOCQuantumChannels.tcp2_implies_envelope_psd_and_props
#print axioms DOCQuantumChannels.tcp2_implies_envelope_psd_and_props
#check @DOCQuantumChannels.envelope_psd_iff_pos_scaling
#print axioms DOCQuantumChannels.envelope_psd_iff_pos_scaling
#check @DOCQuantumChannels.pos_scaling_iff_weighted_split
#print axioms DOCQuantumChannels.pos_scaling_iff_weighted_split
#check @DOCQuantumChannels.tcp2_iff_envelope_psd
#print axioms DOCQuantumChannels.tcp2_iff_envelope_psd
#check @DOCQuantumChannels.tcp2_four_way_equiv
#print axioms DOCQuantumChannels.tcp2_four_way_equiv
#check @DOCQuantumChannels.tcp2_implies_docChoi_eb
#print axioms DOCQuantumChannels.tcp2_implies_docChoi_eb
#check @DOCQuantumChannels.doc_compose_tcp2_iff_envelope_psd
#print axioms DOCQuantumChannels.doc_compose_tcp2_iff_envelope_psd
#check @DOCQuantumChannels.doc_compose_l1_coherence_eb
#print axioms DOCQuantumChannels.doc_compose_l1_coherence_eb
#check @DOCQuantumChannels.nechita_park_implies_envelope_psd
#print axioms DOCQuantumChannels.nechita_park_implies_envelope_psd
#check @DOCQuantumChannels.isEntanglementBreaking_add
#print axioms DOCQuantumChannels.isEntanglementBreaking_add
#check @DOCQuantumChannels.doc_core_plus_envelope_eb
#print axioms DOCQuantumChannels.doc_core_plus_envelope_eb

-- === DOCQuantumChannels.WitnessesDim5Dim4 (11 declarations) ===
#check @DOCQuantumChannels.horn_diananda_identity
#print axioms DOCQuantumChannels.horn_diananda_identity
#check @DOCQuantumChannels.horn_copositive
#print axioms DOCQuantumChannels.horn_copositive
#check @DOCQuantumChannels.cHorn5_isPPTChannel
#print axioms DOCQuantumChannels.cHorn5_isPPTChannel
#check @DOCQuantumChannels.hornWitnessFunctional_nonneg_of_eb
#print axioms DOCQuantumChannels.hornWitnessFunctional_nonneg_of_eb
#check @DOCQuantumChannels.cHorn5_not_eb
#print axioms DOCQuantumChannels.cHorn5_not_eb
#check @DOCQuantumChannels.cHorn5_sq_fails_gonzalez_and_nechitaPark
#print axioms DOCQuantumChannels.cHorn5_sq_fails_gonzalez_and_nechitaPark
#check @DOCQuantumChannels.cHorn5_sq_eb_35_terms
#print axioms DOCQuantumChannels.cHorn5_sq_eb_35_terms
#check @DOCQuantumChannels.c4_isPPTChannel
#print axioms DOCQuantumChannels.c4_isPPTChannel
#check @DOCQuantumChannels.c4_not_eb
#print axioms DOCQuantumChannels.c4_not_eb
#check @DOCQuantumChannels.c4_sq_not_tcp2_and_fails_prior
#print axioms DOCQuantumChannels.c4_sq_not_tcp2_and_fails_prior
#check @DOCQuantumChannels.c4_sq_eb_24_terms
#print axioms DOCQuantumChannels.c4_sq_eb_24_terms
