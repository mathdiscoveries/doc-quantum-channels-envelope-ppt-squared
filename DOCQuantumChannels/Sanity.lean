/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DOCQuantumChannels
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Sanity Tests and Hypothesis-Satisfiability Witnesses (`DOCQuantumChannels.Sanity`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Exercises all `27` public definitions of `Challenge.lean` (`Defs.lean`) with both affirmative
and negative kernel-checked theorems, and supplies exact kernel-bound hypothesis-satisfiability witnesses
(`∃ ..., True`) for all `34` binder-bearing compared theorems (`8` compared theorems on `C_Horn5`
and `C_4` are `0`-binder closed statements).
-/

@[expose] public section

namespace DOCQuantumChannels.Sanity

open Matrix
open scoped BigOperators ComplexOrder

/-! ## 1. Affirmative and Negative Definition Tests (27 / 27 Definitions) -/

theorem choiMatrix_aff : (0 : ChoiMatrix 1) = (0 : ChoiMatrix 1) :=
  rfl

theorem choiMatrix_neg : (1 : ChoiMatrix 1) ≠ (0 : ChoiMatrix 1) := by
  intro h
  have h0 := congr_fun (congr_fun h (0, 0)) (0, 0)
  norm_num at h0

theorem partialTranspose_aff : partialTranspose (0 : ChoiMatrix 1) = 0 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rfl

theorem partialTranspose_neg : partialTranspose (choiId 2) ≠ choiId 2 := by
  intro h
  have h0 := congr_fun (congr_fun h (0, 0)) (1, 1)
  simp [partialTranspose, choiId] at h0

theorem choiId_aff : choiId 1 (0, 0) (0, 0) = 1 := by
  simp [choiId]

theorem choiId_neg : choiId 2 (0, 1) (0, 1) ≠ 1 := by
  simp [choiId]

theorem isTracePreserving_aff : IsTracePreserving (choiId 1) :=
  choiId_isTracePreserving 1

theorem isTracePreserving_neg : ¬ IsTracePreserving (0 : ChoiMatrix 1) := by
  intro h
  have h0 := h 0 0
  simp at h0

theorem isChoiChannel_aff : IsChoiChannel (choiId 1) :=
  choiId_isChoiChannel 1

theorem isChoiChannel_neg : ¬ IsChoiChannel (0 : ChoiMatrix 1) := by
  intro h
  exact isTracePreserving_neg h.2

theorem isPPTChannel_aff : IsPPTChannel C_4 :=
  c4_isPPTChannel.1

theorem isPPTChannel_neg : ¬ IsPPTChannel (choiId 2) := by
  intro h
  let ξ : Fin 2 × Fin 2 → ℂ := fun p =>
    if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  have hq := h.2.dotProduct_mulVec_nonneg ξ
  have hval : star ξ ⬝ᵥ (partialTranspose (choiId 2) *ᵥ ξ) = (-2 : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      partialTranspose, choiId, Matrix.of_apply, Pi.star_apply, ξ]
    norm_num
  rw [hval, RCLike.nonneg_iff] at hq
  norm_num at hq

theorem choiCompose_aff : choiCompose (choiId 1) (choiId 1) = choiId 1 :=
  (choiCompose_id_left_and_right (choiId 1)).1

theorem choiCompose_neg : choiCompose (0 : ChoiMatrix 1) (choiId 1) ≠ choiId 1 := by
  intro h
  have h0 := congr_fun (congr_fun h (0, 0)) (0, 0)
  simp [choiCompose, choiId] at h0

theorem isEntanglementBreaking_aff : IsEntanglementBreaking (0 : ChoiMatrix 1) :=
  ⟨0, Fin.elim0, Fin.elim0, fun t => Fin.elim0 t, fun _ _ _ _ => by simp⟩

theorem isEntanglementBreaking_neg : ¬ IsEntanglementBreaking C_4 :=
  c4_not_eb

theorem docChoi_aff : docChoi (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 0 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [docChoi]

theorem docChoi_neg : docChoi (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 ≠ 0 := by
  intro h
  have h0 := congr_fun (congr_fun h (0, 0)) (0, 0)
  simp [docChoi] at h0

theorem hasCommonDiag_aff : HasCommonDiag (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem hasCommonDiag_neg : ¬ HasCommonDiag (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
  intro h
  have h0 := h.1 0
  norm_num at h0

theorem docComposeH_aff :
    docComposeH (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 0 0 0 = 0 := by
  ext i j
  simp [docComposeH]

theorem docComposeH_neg :
    docComposeH (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 1 1 1 ≠ 0 := by
  intro h
  have h0 := congr_fun (congr_fun h 0) 0
  simp [docComposeH] at h0

theorem docComposeK_aff :
    docComposeK (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 0 0 0 = 0 := by
  ext i j
  simp [docComposeK]

theorem docComposeK_neg :
    docComposeK (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 1 1 1 ≠ 0 := by
  intro h
  have h0 := congr_fun (congr_fun h 0) 0
  simp [docComposeK] at h0

theorem envelopeMatrix_aff :
    envelopeMatrix (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 0 := by
  ext i j
  simp [envelopeMatrix]

theorem envelopeMatrix_neg :
    envelopeMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 ≠ 0 := by
  intro h
  have h0 := congr_fun (congr_fun h 0) 0
  simp [envelopeMatrix] at h0

theorem isTCP2_aff : IsTCP2 (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun t => Fin.elim0 t,
    fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩

theorem isTCP2_neg : ¬ IsTCP2 (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
  intro h
  have hd := (tcp2_implies_envelope_psd_and_props h).1.1 0
  norm_num at hd

theorem coherenceRowSum_aff :
    coherenceRowSum (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
  simp [coherenceRowSum]

theorem coherenceRowSum_neg :
    coherenceRowSum (Matrix.of fun (_ _ : Fin 2) => (1 : ℂ))
      (Matrix.of fun (_ _ : Fin 2) => (1 : ℂ)) 0 ≠ 0 := by
  simp [coherenceRowSum]

theorem mgSH_aff :
    mgSH (0 : Matrix (Fin 2) (Fin 2) ℂ) (Matrix.of fun (_ _ : Fin 2) => (1 : ℂ))
      0 (Matrix.of fun i j => if i = 1 ∧ j = 0 then (1 : ℂ) else 0) 0 1 = 1 := by
  simp [mgSH]

theorem mgSH_neg :
    mgSH (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 1 0 0 ≠ 0 := by
  simp [mgSH]

theorem mgSK_aff :
    mgSK (0 : Matrix (Fin 2) (Fin 2) ℂ) (Matrix.of fun (_ _ : Fin 2) => (1 : ℂ))
      (Matrix.of fun i j => if i = 1 ∧ j = 0 then (1 : ℂ) else 0) 0 0 1 = 1 := by
  simp [mgSK]

theorem mgSK_neg :
    mgSK (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 1 0 0 ≠ 0 := by
  simp [mgSK]

theorem mgQ_aff :
    0 < mgQ (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by
  simp only [mgQ, Matrix.one_apply_eq, Complex.one_re]
  positivity

theorem mgQ_neg :
    mgQ (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 1 := by
  simp [mgQ]

theorem mgCorrR_aff :
    mgCorrR (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 0 0 0 = 1 ∧
    mgCorrR (Matrix.of fun (_ _ : Fin 4) => (1 : ℂ))
      (Matrix.of fun (_ _ : Fin 4) => (1 : ℂ))
      (Matrix.of fun (_ _ : Fin 4) => (1 : ℂ))
      (Matrix.of fun (_ _ : Fin 4) => (1 : ℂ))
      (Matrix.of fun (_ _ : Fin 4) => (1 : ℂ))
      (Matrix.of fun (_ _ : Fin 4) => (1 : ℂ)) =
      Matrix.of fun (_ _ : Fin 4) => (1 : ℂ) := by
  constructor
  · ext i j
    simp [mgCorrR, mgQ, Matrix.one_apply]
  · ext i j
    have hq : mgQ (Matrix.of fun (_ _ : Fin 4) => (1 : ℂ))
        (Matrix.of fun (_ _ : Fin 4) => (1 : ℂ)) i = Real.sqrt 2 := by
      simp [mgQ]
    have hqj : mgQ (Matrix.of fun (_ _ : Fin 4) => (1 : ℂ))
        (Matrix.of fun (_ _ : Fin 4) => (1 : ℂ)) j = Real.sqrt 2 := by
      simp [mgQ]
    have hq_ne : Real.sqrt 2 ≠ 0 := by positivity
    simp only [mgCorrR, Matrix.of_apply, hq, hqj, hq_ne, ne_eq, not_false_eq_true, and_self,
      ↓reduceIte, mgSH]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [hsq]
    norm_num

theorem mgCorrR_neg :
    mgCorrR A_4 B_4 B_4 A_4 B_4 B_4 0 3 ≠ 1 := by
  intro h
  have hq0 : mgQ A_4 A_4 0 = Real.sqrt (8 / 81) := by
    dsimp [mgQ]
    have ha0 : (A_4 0 0).re = 2 / 9 := by simp [A_4]
    rw [ha0]
    congr 1
    norm_num
  have hq3 : mgQ A_4 A_4 3 = Real.sqrt (18 / 81) := by
    dsimp [mgQ]
    have ha3 : (A_4 3 3).re = 3 / 9 := by simp [A_4]
    rw [ha3]
    congr 1
    norm_num
  have hne0 : mgQ A_4 A_4 0 ≠ 0 := by rw [hq0]; positivity
  have hne3 : mgQ A_4 A_4 3 ≠ 0 := by rw [hq3]; positivity
  have hmul : mgQ A_4 A_4 0 * mgQ A_4 A_4 3 = 12 / 81 := by
    rw [hq0, hq3, ← Real.sqrt_mul (by norm_num)]
    have hsq : (8 / 81 : ℝ) * (18 / 81) = (12 / 81) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  dsimp only [mgCorrR, Matrix.of_apply] at h
  rw [ite_eq_left ⟨hne0, hne3⟩, hmul] at h
  simp [mgSH, B_4] at h
  norm_num at h

theorem mgCorrS_aff :
    mgCorrS (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 0 0 0 = 1 ∧
    mgCorrS (Matrix.of fun (_ _ : Fin 4) => (1 : ℂ))
      (Matrix.of fun (_ _ : Fin 4) => (1 : ℂ))
      (Matrix.of fun (_ _ : Fin 4) => (1 : ℂ))
      (Matrix.of fun (_ _ : Fin 4) => (1 : ℂ))
      (Matrix.of fun (_ _ : Fin 4) => (1 : ℂ))
      (Matrix.of fun (_ _ : Fin 4) => (1 : ℂ)) =
      Matrix.of fun (_ _ : Fin 4) => (1 : ℂ) := by
  constructor
  · ext i j
    simp [mgCorrS, mgQ, Matrix.one_apply]
  · ext i j
    have hq : mgQ (Matrix.of fun (_ _ : Fin 4) => (1 : ℂ))
        (Matrix.of fun (_ _ : Fin 4) => (1 : ℂ)) i = Real.sqrt 2 := by
      simp [mgQ]
    have hqj : mgQ (Matrix.of fun (_ _ : Fin 4) => (1 : ℂ))
        (Matrix.of fun (_ _ : Fin 4) => (1 : ℂ)) j = Real.sqrt 2 := by
      simp [mgQ]
    have hq_ne : Real.sqrt 2 ≠ 0 := by positivity
    simp only [mgCorrS, Matrix.of_apply, hq, hqj, hq_ne, ne_eq, not_false_eq_true, and_self,
      ↓reduceIte, mgSK]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [hsq]
    norm_num

theorem mgCorrS_neg :
    mgCorrS A_4 B_4 B_4 A_4 B_4 B_4 0 3 ≠ 1 := by
  have hEq : mgCorrR A_4 B_4 B_4 A_4 B_4 B_4 = mgCorrS A_4 B_4 B_4 A_4 B_4 B_4 :=
    c4_sq_not_tcp2_and_fails_prior.2.2.2.2.1
  rw [← hEq]
  exact mgCorrR_neg

theorem mgKappa_aff :
    let J4 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun _ _ => 1
    mgKappa J4 J4 J4 J4 J4 J4 = 1 := by
  intro J4
  have hR : mgCorrR J4 J4 J4 J4 J4 J4 = J4 := mgCorrR_aff.2
  have hS : mgCorrS J4 J4 J4 J4 J4 J4 = J4 := mgCorrS_aff.2
  let U1 : Matrix (Fin 4) (Fin 1) ℂ := Matrix.of fun _ _ => 1
  let V1 : Matrix (Fin 1) (Fin 4) ℂ := Matrix.of fun _ _ => 1
  have hfac : J4 = U1 * V1 := by
    ext i j
    simp [J4, U1, V1, Matrix.mul_apply]
  let L1 : Matrix (Fin 1) (Fin 4) ℂ := Matrix.of fun _ i => if i = 0 then 1 else 0
  let R1 : Matrix (Fin 4) (Fin 1) ℂ := Matrix.of fun i _ => if i = 0 then 1 else 0
  have hsub : L1 * (J4 * R1) = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [L1, R1, J4, Matrix.mul_apply]
  have hrank : J4.rank = 1 := by
    apply le_antisymm
    · calc J4.rank = (U1 * V1).rank := by rw [hfac]
        _ ≤ U1.rank := Matrix.rank_mul_le_left U1 V1
        _ ≤ 1 := Matrix.rank_le_width U1
    · calc (1 : ℕ) = Fintype.card (Fin 1) := (Fintype.card_fin 1).symm
        _ = (1 : Matrix (Fin 1) (Fin 1) ℂ).rank := Matrix.rank_one.symm
        _ = (L1 * (J4 * R1)).rank := by rw [hsub]
        _ ≤ (J4 * R1).rank := Matrix.rank_mul_le_right L1 (J4 * R1)
        _ ≤ J4.rank := Matrix.rank_mul_le_left J4 R1
  have hsqrt4 : Nat.sqrt 4 = 2 := by
    symm
    rw [Nat.eq_sqrt]
    omega
  dsimp only [mgKappa]
  rw [hR, hS, hsqrt4, hrank]
  decide

theorem mgKappa_neg :
    mgKappa A_4 B_4 B_4 A_4 B_4 B_4 ≠ 1 := by
  have h2 : mgKappa A_4 B_4 B_4 A_4 B_4 B_4 = 2 :=
    c4_sq_not_tcp2_and_fails_prior.2.2.2.2.2.2.2.1
  omega

theorem a5_aff : A_5 0 0 = (5 / 11 : ℂ) := by
  dsimp [A_5]

theorem a5_neg : A_5 0 2 ≠ (1 : ℂ) := by
  dsimp [A_5]
  exact zero_ne_one

theorem cHorn5_aff : IsPPTChannel C_Horn5 :=
  cHorn5_isPPTChannel.1

theorem cHorn5_neg : ¬ IsEntanglementBreaking C_Horn5 :=
  cHorn5_not_eb.2

theorem hornWitnessFunctional_aff : hornWitnessFunctional C_Horn5 = (-5 / 11 : ℂ) :=
  cHorn5_not_eb.1

theorem hornWitnessFunctional_neg : hornWitnessFunctional (0 : ChoiMatrix 5) ≠ (-5 / 11 : ℂ) := by
  simp only [hornWitnessFunctional, Matrix.zero_apply]
  norm_num

theorem a4_aff : A_4 0 0 = (2 / 9 : ℂ) := by
  dsimp [A_4]

theorem a4_neg : A_4 0 0 ≠ 0 := by
  dsimp [A_4]
  norm_num

theorem b4_aff : B_4 3 3 = (3 / 9 : ℂ) := by
  dsimp [B_4]

theorem b4_neg : B_4 0 1 ≠ 0 := by
  dsimp [B_4]
  norm_num

theorem c4_aff : IsPPTChannel C_4 :=
  c4_isPPTChannel.1

theorem c4_neg : ¬ IsEntanglementBreaking C_4 :=
  c4_not_eb

/-! ## 2. Private Helper: Classical Dephasing Channel in `d = 2` is PPT -/

private lemma docChoi_one_fin2_isPPTChannel :
    IsPPTChannel (docChoi (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1) := by
  have hdiag : HasCommonDiag (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 :=
    ⟨fun _ => rfl, fun _ => rfl⟩
  rw [docChoi_isPPTChannel_iff hdiag]
  refine ⟨?_, ?_, Matrix.PosSemidef.one, Matrix.PosSemidef.one, ?_⟩
  · intro i
    simp [Matrix.one_apply]
  · intro i j
    rw [RCLike.nonneg_iff]
    fin_cases i <;> fin_cases j <;> simp
  · intro i k hik
    fin_cases i <;> fin_cases k <;> simp at hik ⊢

/-! ## 3. Exact Kernel-Bound Hypothesis-Satisfiability Witnesses (34 / 34 Binder-Bearing Theorems) -/

set_option linter.unusedVariables false

theorem partialTranspose_involutive_nonvacuous :
    ∃ (d : ℕ) (C : ChoiMatrix d), True :=
  ⟨1, 0, trivial⟩

theorem choiId_isTracePreserving_nonvacuous :
    ∃ (d : ℕ) (i : Fin d) (k : Fin d), True :=
  ⟨1, 0, 0, trivial⟩

theorem choiId_posSemidef_nonvacuous :
    ∃ (d : ℕ), True :=
  ⟨1, trivial⟩

theorem choiId_isChoiChannel_nonvacuous :
    ∃ (d : ℕ), True :=
  ⟨1, trivial⟩

theorem choiCompose_id_left_and_right_nonvacuous :
    ∃ (d : ℕ) (C : ChoiMatrix d), True :=
  ⟨1, 0, trivial⟩

theorem choiCompose_isTracePreserving_nonvacuous :
    ∃ (d : ℕ) (C_psi : ChoiMatrix d) (C_phi : ChoiMatrix d)
      (_ : IsTracePreserving C_psi) (_ : IsTracePreserving C_phi)
      (i : Fin d) (k : Fin d), True :=
  ⟨1, choiId 1, choiId 1, choiId_isTracePreserving 1, choiId_isTracePreserving 1, 0, 0, trivial⟩

theorem choiCompose_posSemidef_nonvacuous :
    ∃ (d : ℕ) (C_psi : ChoiMatrix d) (C_phi : ChoiMatrix d)
      (_ : Matrix.PosSemidef C_psi) (_ : Matrix.PosSemidef C_phi), True :=
  ⟨1, choiId 1, choiId 1, choiId_posSemidef 1, choiId_posSemidef 1, trivial⟩

theorem choiCompose_isChoiChannel_nonvacuous :
    ∃ (d : ℕ) (C_psi : ChoiMatrix d) (C_phi : ChoiMatrix d)
      (_ : IsChoiChannel C_psi) (_ : IsChoiChannel C_phi), True :=
  ⟨1, choiId 1, choiId 1, choiId_isChoiChannel 1, choiId_isChoiChannel 1, trivial⟩

theorem choiCompose_partialTranspose_nonvacuous :
    ∃ (d : ℕ) (C_psi : ChoiMatrix d) (C_phi : ChoiMatrix d), True :=
  ⟨1, 0, 0, trivial⟩

theorem choiCompose_isPPTChannel_nonvacuous :
    ∃ (d : ℕ) (C_psi : ChoiMatrix d) (C_phi : ChoiMatrix d)
      (_ : IsPPTChannel C_psi) (_ : IsPPTChannel C_phi), True :=
  ⟨4, C_4, C_4, c4_isPPTChannel.1, c4_isPPTChannel.1, trivial⟩

theorem choiCompose_eb_of_right_nonvacuous :
    ∃ (d : ℕ) (C_psi : ChoiMatrix d) (C_phi : ChoiMatrix d)
      (_ : IsChoiChannel C_psi) (_ : IsEntanglementBreaking C_phi), True :=
  ⟨1, choiId 1, 0, choiId_isChoiChannel 1, isEntanglementBreaking_aff, trivial⟩

theorem choiCompose_eb_of_left_nonvacuous :
    ∃ (d : ℕ) (C_psi : ChoiMatrix d) (C_phi : ChoiMatrix d)
      (_ : IsEntanglementBreaking C_psi) (_ : IsChoiChannel C_phi), True :=
  ⟨1, 0, choiId 1, isEntanglementBreaking_aff, choiId_isChoiChannel 1, trivial⟩

theorem docChoi_add_nonvacuous :
    ∃ (d : ℕ) (A1 B1 C1 A2 B2 C2 : Matrix (Fin d) (Fin d) ℂ), True :=
  ⟨1, 0, 0, 0, 0, 0, 0, trivial⟩

theorem docCompose_hasCommonDiag_nonvacuous :
    ∃ (d : ℕ) (A B C D E F : Matrix (Fin d) (Fin d) ℂ), True :=
  ⟨1, 0, 0, 0, 0, 0, 0, trivial⟩

theorem docChoi_partialTranspose_nonvacuous :
    ∃ (d : ℕ) (A B C : Matrix (Fin d) (Fin d) ℂ), True :=
  ⟨1, 0, 0, 0, trivial⟩

theorem docChoi_compose_nonvacuous :
    ∃ (d : ℕ) (A B C D E F : Matrix (Fin d) (Fin d) ℂ)
      (_ : HasCommonDiag A B C) (_ : HasCommonDiag D E F), True :=
  ⟨1, 0, 0, 0, 0, 0, 0, ⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩, trivial⟩

theorem docChoi_isTracePreserving_iff_nonvacuous :
    ∃ (d : ℕ) (A B C : Matrix (Fin d) (Fin d) ℂ), True :=
  ⟨1, 0, 0, 0, trivial⟩

theorem docChoi_posSemidef_iff_nonvacuous :
    ∃ (d : ℕ) (A B C : Matrix (Fin d) (Fin d) ℂ) (_ : HasCommonDiag A B C), True :=
  ⟨1, 0, 0, 0, ⟨fun _ => rfl, fun _ => rfl⟩, trivial⟩

theorem docChoi_isPPTChannel_iff_nonvacuous :
    ∃ (d : ℕ) (A B C : Matrix (Fin d) (Fin d) ℂ) (_ : HasCommonDiag A B C), True :=
  ⟨1, 0, 0, 0, ⟨fun _ => rfl, fun _ => rfl⟩, trivial⟩

theorem zMatrix_psd_pos_scaling_nonvacuous :
    ∃ (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ)
      (_ : M.PosSemidef) (_ : ∀ (i j : Fin d), i ≠ j → M i j ≤ 0), True :=
  ⟨1, 0, Matrix.PosSemidef.zero, fun _ _ _ => by simp, trivial⟩

theorem tcp2_implies_envelope_psd_and_props_nonvacuous :
    ∃ (d : ℕ) (A B C : Matrix (Fin d) (Fin d) ℂ) (_ : IsTCP2 A B C), True :=
  ⟨1, 0, 0, 0, isTCP2_aff, trivial⟩

theorem envelope_psd_iff_pos_scaling_nonvacuous :
    ∃ (d : ℕ) (A B C : Matrix (Fin d) (Fin d) ℂ)
      (_ : B.IsHermitian) (_ : C.IsHermitian), True :=
  ⟨1, 0, 0, 0, Matrix.isHermitian_zero, Matrix.isHermitian_zero, trivial⟩

theorem pos_scaling_iff_weighted_split_nonvacuous :
    ∃ (d : ℕ) (A B C : Matrix (Fin d) (Fin d) ℂ)
      (_ : B.IsHermitian) (_ : C.IsHermitian), True :=
  ⟨1, 0, 0, 0, Matrix.isHermitian_zero, Matrix.isHermitian_zero, trivial⟩

theorem tcp2_iff_envelope_psd_nonvacuous :
    ∃ (d : ℕ) (A B C : Matrix (Fin d) (Fin d) ℂ)
      (_ : HasCommonDiag A B C) (_ : ∀ (i j : Fin d), 0 ≤ A i j)
      (_ : B.IsHermitian) (_ : C.IsHermitian), True :=
  ⟨1, 0, 0, 0, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ => le_rfl,
    Matrix.isHermitian_zero, Matrix.isHermitian_zero, trivial⟩

theorem tcp2_four_way_equiv_nonvacuous :
    ∃ (d : ℕ) (A B C : Matrix (Fin d) (Fin d) ℂ)
      (_ : HasCommonDiag A B C) (_ : ∀ (i j : Fin d), 0 ≤ A i j)
      (_ : B.IsHermitian) (_ : C.IsHermitian), True :=
  ⟨1, 0, 0, 0, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ => le_rfl,
    Matrix.isHermitian_zero, Matrix.isHermitian_zero, trivial⟩

theorem tcp2_implies_docChoi_eb_nonvacuous :
    ∃ (d : ℕ) (A B C : Matrix (Fin d) (Fin d) ℂ) (_ : IsTCP2 A B C), True :=
  ⟨1, 0, 0, 0, isTCP2_aff, trivial⟩

theorem doc_compose_tcp2_iff_envelope_psd_nonvacuous :
    ∃ (d : ℕ) (A B C D E F : Matrix (Fin d) (Fin d) ℂ)
      (_ : HasCommonDiag A B C) (_ : IsPPTChannel (docChoi A B C))
      (_ : HasCommonDiag D E F) (_ : IsPPTChannel (docChoi D E F)), True :=
  ⟨2, 1, 1, 1, 1, 1, 1,
    ⟨fun _ => rfl, fun _ => rfl⟩, docChoi_one_fin2_isPPTChannel,
    ⟨fun _ => rfl, fun _ => rfl⟩, docChoi_one_fin2_isPPTChannel, trivial⟩

theorem doc_compose_l1_coherence_eb_nonvacuous :
    ∃ (d : ℕ) (A B C D E F : Matrix (Fin d) (Fin d) ℂ)
      (_ : HasCommonDiag A B C) (_ : IsPPTChannel (docChoi A B C))
      (_ : HasCommonDiag D E F) (_ : IsPPTChannel (docChoi D E F))
      (_ : ∀ (i k : Fin d), i ≠ k →
        max (‖docComposeH A B C D E F i k‖ ^ 2) (‖docComposeK A B C D E F i k‖ ^ 2) ≤
          ((A * D) i k).re * ((A * D) k i).re)
      (_ : ∀ (i k : Fin d), i ≠ k →
        0 < max ‖docComposeH A B C D E F i k‖ ‖docComposeK A B C D E F i k‖ →
          coherenceRowSum (docComposeH A B C D E F) (docComposeK A B C D E F) i *
            coherenceRowSum (docComposeH A B C D E F) (docComposeK A B C D E F) k ≤
          ((A * D) i i).re * ((A * D) k k).re), True := by
  refine ⟨2, 1, 1, 1, 1, 1, 1,
    ⟨fun _ => rfl, fun _ => rfl⟩, docChoi_one_fin2_isPPTChannel,
    ⟨fun _ => rfl, fun _ => rfl⟩, docChoi_one_fin2_isPPTChannel, ?_, ?_, trivial⟩
  · intro i k hik
    fin_cases i <;> fin_cases k <;> simp [docComposeH, docComposeK] at hik ⊢
  · intro i k hik hpos
    exfalso
    fin_cases i <;> fin_cases k <;> simp [docComposeH, docComposeK] at hik hpos

theorem nechita_park_implies_envelope_psd_nonvacuous :
    ∃ (d : ℕ) (_ : 2 ≤ d) (A B C D E F : Matrix (Fin d) (Fin d) ℂ)
      (_ : HasCommonDiag A B C) (_ : IsPPTChannel (docChoi A B C))
      (_ : HasCommonDiag D E F) (_ : IsPPTChannel (docChoi D E F))
      (_ : ∀ (i k : Fin d), i ≠ k →
        max (‖docComposeH A B C D E F i k‖ ^ 2) (‖docComposeK A B C D E F i k‖ ^ 2) ≤
          ((A * D) i k).re * ((A * D) k i).re)
      (_ : ∀ (i k : Fin d), i ≠ k →
        max (‖docComposeH A B C D E F i k‖ ^ 2) (‖docComposeK A B C D E F i k‖ ^ 2) ≤
          ((A i i).re * (D i i).re / ((d : ℝ) - 1) + (A i k).re * (D k i).re) *
          ((A k k).re * (D k k).re / ((d : ℝ) - 1) + (A k i).re * (D i k).re)), True := by
  refine ⟨2, le_rfl, 1, 1, 1, 1, 1, 1,
    ⟨fun _ => rfl, fun _ => rfl⟩, docChoi_one_fin2_isPPTChannel,
    ⟨fun _ => rfl, fun _ => rfl⟩, docChoi_one_fin2_isPPTChannel, ?_, ?_, trivial⟩
  · intro i k hik
    fin_cases i <;> fin_cases k <;> simp [docComposeH, docComposeK] at hik ⊢
  · intro i k hik
    fin_cases i <;> fin_cases k <;> (try exact absurd rfl hik) <;>
      simp [docComposeH, docComposeK]

theorem isEntanglementBreaking_add_nonvacuous :
    ∃ (d : ℕ) (C0 C1 : ChoiMatrix d)
      (_ : IsEntanglementBreaking C0) (_ : IsEntanglementBreaking C1), True :=
  ⟨1, 0, 0, isEntanglementBreaking_aff, isEntanglementBreaking_aff, trivial⟩

theorem doc_core_plus_envelope_eb_nonvacuous :
    ∃ (d : ℕ) (G H K G0 H0 K0 G1 H1 K1 : Matrix (Fin d) (Fin d) ℂ)
      (_ : G = G0 + G1) (_ : H = H0 + H1) (_ : K = K0 + K1)
      (_ : IsEntanglementBreaking (docChoi G0 H0 K0))
      (_ : HasCommonDiag G1 H1 K1)
      (_ : ∀ (i j : Fin d), 0 ≤ G1 i j)
      (_ : H1.IsHermitian) (_ : K1.IsHermitian)
      (_ : ∀ (i k : Fin d), i ≠ k → max (‖H1 i k‖ ^ 2) (‖K1 i k‖ ^ 2) ≤ (G1 i k).re * (G1 k i).re)
      (_ : (envelopeMatrix G1 H1 K1).PosSemidef), True := by
  refine ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    by simp, by simp, by simp, ?_, ⟨fun _ => rfl, fun _ => rfl⟩,
    fun _ _ => le_rfl, Matrix.isHermitian_zero, Matrix.isHermitian_zero,
    fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, trivial⟩
  · rw [docChoi_aff]
    exact isEntanglementBreaking_aff
  · rw [envelopeMatrix_aff]
    exact Matrix.PosSemidef.zero

theorem horn_diananda_identity_nonvacuous :
    ∃ (x0 x1 x2 x3 x4 : ℝ), True :=
  ⟨0, 0, 0, 0, 0, trivial⟩

theorem horn_copositive_nonvacuous :
    ∃ (x0 x1 x2 x3 x4 : ℝ)
      (_ : 0 ≤ x0) (_ : 0 ≤ x1) (_ : 0 ≤ x2) (_ : 0 ≤ x3) (_ : 0 ≤ x4), True :=
  ⟨0, 0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, trivial⟩

theorem hornWitnessFunctional_nonneg_of_eb_nonvacuous :
    ∃ (C : ChoiMatrix 5) (_ : IsEntanglementBreaking C), True :=
  ⟨0, ⟨0, Fin.elim0, Fin.elim0, fun t => Fin.elim0 t, fun _ _ _ _ => by simp⟩, trivial⟩

end DOCQuantumChannels.Sanity
