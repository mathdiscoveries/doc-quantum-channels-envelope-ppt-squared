/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Palomar Challenge: Envelope Comparison Matrices and PPT-Squared Separability Criteria for Diagonal-Orthogonal Covariant Quantum Channels

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Standalone Palomar challenge specification exposing all 27 public definitions and all 42 compared
theorems of `DOCQuantumChannels` across Theorems 1-7 with zero proof-helper leakage and zero
tactic blocks inside definitions.
-/

@[expose] public section

namespace DOCQuantumChannels

open Matrix
open scoped BigOperators ComplexOrder

/-! ## Public Definitions -/

/-- Choi matrix of a linear map `M_d(ℂ) → M_d(ℂ)`. -/
abbrev ChoiMatrix (d : ℕ) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

/-- Output partial transpose `C^Γ((i, j), (k, l)) = C((i, l), (k, j))`. -/
def partialTranspose {d : ℕ} (C : ChoiMatrix d) : ChoiMatrix d :=
  Matrix.of fun (i, j) (k, l) => C (i, l) (k, j)

/-- Trace-preservation condition `Tr_B C = I_d`. -/
def IsTracePreserving {d : ℕ} (C : ChoiMatrix d) : Prop :=
  ∀ i k : Fin d, (∑ j : Fin d, C (i, j) (k, j)) = if i = k then 1 else 0

/-- Quantum channel (completely positive and trace-preserving) predicate on `ChoiMatrix d`. -/
def IsChoiChannel {d : ℕ} (C : ChoiMatrix d) : Prop :=
  C.PosSemidef ∧ IsTracePreserving C

/-- Positive-partial-transpose (PPT) quantum channel predicate (`C ⪰ 0`, `Tr_B C = I_d`, `C^Γ ⪰ 0`). -/
def IsPPTChannel {d : ℕ} (C : ChoiMatrix d) : Prop :=
  IsChoiChannel C ∧ (partialTranspose C).PosSemidef

/-- Choi matrix of the composition `Ψ ∘ Φ` given `C_Ψ` and `C_Φ`. -/
def choiCompose {d : ℕ} (C_psi C_phi : ChoiMatrix d) : ChoiMatrix d :=
  Matrix.of fun (i, j) (k, l) =>
    ∑ a : Fin d, ∑ b : Fin d, C_phi (i, a) (k, b) * C_psi (a, j) (b, l)

/-- Choi matrix of the identity channel `id : M_d(ℂ) → M_d(ℂ)`. -/
def choiId (d : ℕ) : ChoiMatrix d :=
  Matrix.of fun (i, j) (k, l) => if i = j ∧ k = l then 1 else 0

/-- Horodecki-Shor-Ruskai characterization: `Φ` is entanglement-breaking iff its Choi matrix
is separable (`∑_t P_t ⊗ Q_t` with `P_t, Q_t ⪰ 0`). -/
def IsEntanglementBreaking {d : ℕ} (C : ChoiMatrix d) : Prop :=
  ∃ (r : ℕ) (P Q : Fin r → Matrix (Fin d) (Fin d) ℂ),
    (∀ t, (P t).PosSemidef ∧ (Q t).PosSemidef) ∧
    ∀ i j k l : Fin d, C (i, j) (k, l) = ∑ t : Fin r, P t i k * Q t j l

/-- Common-diagonal condition `diag B = diag A` and `diag C = diag A` for a DOC matrix triple. -/
def HasCommonDiag {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ i : Fin d, B i i = A i i) ∧ (∀ i : Fin d, C i i = A i i)

/-- Embedding of a Diagonal-Orthogonal Covariant (DOC) triple `(A, B, C)` into `ChoiMatrix d`. -/
def docChoi {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) : ChoiMatrix d :=
  Matrix.of fun (i, j) (k, l) =>
    if i = k ∧ j = l then A j i
    else if i = j ∧ k = l ∧ i ≠ k then B i k
    else if i = l ∧ j = k ∧ i ≠ k then C i k
    else 0

/-- Phase-coherence matrix `H` of the composed DOC map `Φ_{A,B,C} ∘ Φ_{D,E,F}`. -/
def docComposeH {d : ℕ} (A B C D E F : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i k =>
    if i = k then (A * D) i i else B i k * E i k + C k i * F i k

/-- Transpose-coherence matrix `K` of the composed DOC map `Φ_{A,B,C} ∘ Φ_{D,E,F}`. -/
def docComposeK {d : ℕ} (A B C D E F : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i k =>
    if i = k then (A * D) i i else C i k * E i k + B k i * F i k

/-- Real envelope comparison matrix `M_env(A, B, C)` with diagonal `(A_{ii}).re` and
off-diagonal entries `-max(‖B_{ij}‖, ‖C_{ij}‖)`. It is symmetric for Hermitian `B, C`. -/
noncomputable def envelopeMatrix {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => if i = j then (A i i).re else -max ‖B i j‖ ‖C i j‖

/-- Factor-width-2 triplewise completely positive cone `TCP_d^2`: `(A, B, C)` admits a finite
decomposition over vector pairs `(v_t, w_t)` whose Hadamard product `v_t ⊙ w_t` is supported on
at most two coordinates. -/
def IsTCP2 {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (r : ℕ) (v w : Fin r → Fin d → ℂ),
    (∀ t : Fin r, ∃ S : Finset (Fin d), S.card ≤ 2 ∧ ∀ k : Fin d, v t k * w t k ≠ 0 → k ∈ S) ∧
    (∀ i j : Fin d, A i j = ∑ t : Fin r, ((‖v t i‖ ^ 2 * ‖w t j‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ i j : Fin d, B i j = ∑ t : Fin r, (v t i * w t i) * star (v t j * w t j)) ∧
    (∀ i j : Fin d, C i j = ∑ t : Fin r, (v t i * star (w t i)) * star (v t j * star (w t j)))

/-- Off-diagonal `ℓ_1` envelope coherence row sum `S_i = ∑_{k ≠ i} max(‖B_{ik}‖, ‖C_{ik}‖)`. -/
noncomputable def coherenceRowSum {d : ℕ} (B C : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, max ‖B i k‖ ‖C i k‖

/-- Márquez González (2026, Eq. (39)) coherence Schur sum `S_H = B ⊙ E + C ⊙ Fᵀ`. -/
def mgSH {d : ℕ} (B C E F : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => B i j * E i j + C i j * F j i

/-- Márquez González (2026, Eq. (39)) transpose-coherence Schur sum `S_K = B ⊙ F + C ⊙ Eᵀ`. -/
def mgSK {d : ℕ} (B C E F : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => B i j * F i j + C i j * E j i

/-- Márquez González (2026, Eq. (42)) diagonal normalization weight `q_i = √(2 Re(A_{ii}) Re(D_{ii}))`. -/
noncomputable def mgQ {d : ℕ} (A D : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) : ℝ :=
  Real.sqrt (2 * (A i i).re * (D i i).re)

/-- Márquez González (2026, Eq. (43)) normalized correlation matrix `R`:
`R_{ij} = (S_H)_{ij} / (q_i q_j)` on the nonzero support of `q`, extended by the identity block
(`1` on the diagonal, `0` off-diagonal) wherever `q_i = 0` or `q_j = 0`. -/
noncomputable def mgCorrR {d : ℕ} (A B C D E F : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j =>
    if mgQ A D i ≠ 0 ∧ mgQ A D j ≠ 0 then
      mgSH B C E F i j / ((mgQ A D i * mgQ A D j : ℝ) : ℂ)
    else if i = j then 1 else 0

/-- Márquez González (2026, Eq. (43)) normalized correlation matrix `S`:
`S_{ij} = (S_K)_{ij} / (q_i q_j)` on the nonzero support of `q`, extended by the identity block
(`1` on the diagonal, `0` off-diagonal) wherever `q_i = 0` or `q_j = 0`. -/
noncomputable def mgCorrS {d : ℕ} (A B C D E F : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j =>
    if mgQ A D i ≠ 0 ∧ mgQ A D j ≠ 0 then
      mgSK B C E F i j / ((mgQ A D i * mgQ A D j : ℝ) : ℂ)
    else if i = j then 1 else 0

/-- Rank factor `κ = min(⌊√d⌋, max(rank R, rank S))`, with `R` and `S` extended by the
identity block where `q_i = 0`. Márquez González (2026, Corollary 2, Eq. (55)) takes the
ranks on the nonzero support of `q`. For fixed Eq. (39) inputs, the two rank conventions agree
when every `q_i ≠ 0`. To apply Eq. (39) to `docChoi` coordinates, transpose `C` and `F` first.
These transposes are immaterial in both witnesses here, where every `q_i ≠ 0`. When some
`q_i = 0`, this conservative variant can give a larger `κ`. -/
noncomputable def mgKappa {d : ℕ} (A B C D E F : Matrix (Fin d) (Fin d) ℂ) : ℕ :=
  min (Nat.sqrt d) (max (mgCorrR A B C D E F).rank (mgCorrS A B C D E F).rank)

/-- Explicit rational `5 × 5` circulant Horn matrix `A_5 = (1/11) circ(5, 3, 0, 0, 3)`. -/
noncomputable def A_5 : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j =>
    if i = j then (5 / 11 : ℂ)
    else if j = i + 1 ∨ i = j + 1 then (3 / 11 : ℂ)
    else 0

/-- Explicit rational `d = 5` Horn bound-entangled DOC channel `C_{Horn,5} = docChoi A_5 A_5 A_5`. -/
noncomputable def C_Horn5 : ChoiMatrix 5 :=
  docChoi A_5 A_5 A_5

/-- Linear Horn entanglement-witness functional on `ChoiMatrix 5` (cyclic modulo `5`). -/
def hornWitnessFunctional (C : ChoiMatrix 5) : ℂ :=
  ∑ i : Fin 5,
    (C (i, i) (i, i) + C (i, i + 2) (i, i + 2) + C (i + 2, i) (i + 2, i) -
      C (i, i) (i + 1, i + 1) - C (i + 1, i + 1) (i, i))

/-- Explicit rational `4 × 4` bistochastic classical transition matrix `A_4`. -/
noncomputable def A_4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    if i = 3 ∧ j = 3 then (3 / 9 : ℂ)
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (4 / 9 : ℂ)
    else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then (1 / 9 : ℂ)
    else (2 / 9 : ℂ)

/-- Explicit rational `4 × 4` positive semidefinite coherence matrix `B_4` (`9 B_4 = 2 J_4 + E_{33}`). -/
noncomputable def B_4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    if i = 3 ∧ j = 3 then (3 / 9 : ℂ) else (2 / 9 : ℂ)

/-- Explicit rational `d = 4` bound-entangled DOC channel `C_4 = docChoi A_4 B_4 B_4`. -/
noncomputable def C_4 : ChoiMatrix 4 :=
  docChoi A_4 B_4 B_4

/-! ## Compared Theorems (42 Total) -/

theorem partialTranspose_involutive {d : ℕ} (C : ChoiMatrix d) :
    partialTranspose (partialTranspose C) = C := by sorry

theorem choiId_isTracePreserving (d : ℕ) : IsTracePreserving (choiId d) := by sorry

theorem choiId_posSemidef (d : ℕ) : (choiId d).PosSemidef := by sorry

theorem choiId_isChoiChannel (d : ℕ) : IsChoiChannel (choiId d) := by sorry

theorem choiCompose_id_left_and_right {d : ℕ} (C : ChoiMatrix d) :
    choiCompose (choiId d) C = C ∧ choiCompose C (choiId d) = C := by sorry

theorem choiCompose_isTracePreserving {d : ℕ} {C_psi C_phi : ChoiMatrix d}
    (h_psi : IsTracePreserving C_psi) (h_phi : IsTracePreserving C_phi) :
    IsTracePreserving (choiCompose C_psi C_phi) := by sorry

theorem choiCompose_posSemidef {d : ℕ} {C_psi C_phi : ChoiMatrix d}
    (h_psi : C_psi.PosSemidef) (h_phi : C_phi.PosSemidef) :
    (choiCompose C_psi C_phi).PosSemidef := by sorry

theorem choiCompose_isChoiChannel {d : ℕ} {C_psi C_phi : ChoiMatrix d}
    (h_psi : IsChoiChannel C_psi) (h_phi : IsChoiChannel C_phi) :
    IsChoiChannel (choiCompose C_psi C_phi) := by sorry

theorem choiCompose_partialTranspose {d : ℕ} (C_psi C_phi : ChoiMatrix d) :
    partialTranspose (choiCompose C_psi C_phi) =
    choiCompose (partialTranspose C_psi) C_phi := by sorry

theorem choiCompose_isPPTChannel {d : ℕ} {C_psi C_phi : ChoiMatrix d}
    (h_psi : IsPPTChannel C_psi) (h_phi : IsPPTChannel C_phi) :
    IsPPTChannel (choiCompose C_psi C_phi) := by sorry

theorem choiCompose_eb_of_right {d : ℕ} {C_psi C_phi : ChoiMatrix d}
    (h_psi : IsChoiChannel C_psi) (h_phi : IsEntanglementBreaking C_phi) :
    IsEntanglementBreaking (choiCompose C_psi C_phi) := by sorry

theorem choiCompose_eb_of_left {d : ℕ} {C_psi C_phi : ChoiMatrix d}
    (h_psi : IsEntanglementBreaking C_psi) (h_phi : IsChoiChannel C_phi) :
    IsEntanglementBreaking (choiCompose C_psi C_phi) := by sorry

theorem docChoi_add {d : ℕ} (A1 B1 C1 A2 B2 C2 : Matrix (Fin d) (Fin d) ℂ) :
    docChoi (A1 + A2) (B1 + B2) (C1 + C2) = docChoi A1 B1 C1 + docChoi A2 B2 C2 := by sorry

theorem docCompose_hasCommonDiag {d : ℕ} (A B C D E F : Matrix (Fin d) (Fin d) ℂ) :
    HasCommonDiag (A * D) (docComposeH A B C D E F) (docComposeK A B C D E F) := by sorry

theorem docChoi_partialTranspose {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) :
    partialTranspose (docChoi A B C) = docChoi A C B := by sorry

theorem docChoi_compose {d : ℕ} {A B C D E F : Matrix (Fin d) (Fin d) ℂ}
    (hABC : HasCommonDiag A B C) (hDEF : HasCommonDiag D E F) :
    choiCompose (docChoi A B C) (docChoi D E F) =
    docChoi (A * D) (docComposeH A B C D E F) (docComposeK A B C D E F) := by sorry

theorem docChoi_isTracePreserving_iff {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) :
    IsTracePreserving (docChoi A B C) ↔ ∀ i : Fin d, ∑ j : Fin d, A j i = 1 := by sorry

theorem docChoi_posSemidef_iff {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (hABC : HasCommonDiag A B C) :
    (docChoi A B C).PosSemidef ↔
    (∀ i j : Fin d, 0 ≤ A j i) ∧
    B.PosSemidef ∧
    C.IsHermitian ∧
    (∀ i k : Fin d, i ≠ k → ‖C i k‖ ^ 2 ≤ (A i k).re * (A k i).re) := by sorry

theorem docChoi_isPPTChannel_iff {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (hABC : HasCommonDiag A B C) :
    IsPPTChannel (docChoi A B C) ↔
    (∀ i : Fin d, ∑ j : Fin d, A j i = 1) ∧
    (∀ i j : Fin d, 0 ≤ A j i) ∧
    B.PosSemidef ∧
    C.PosSemidef ∧
    (∀ i k : Fin d, i ≠ k → max (‖B i k‖ ^ 2) (‖C i k‖ ^ 2) ≤ (A i k).re * (A k i).re) := by sorry

theorem zMatrix_psd_pos_scaling (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.PosSemidef) (hZ : ∀ i j : Fin d, i ≠ j → M i j ≤ 0) :
    ∃ u : Fin d → ℝ, (∀ i : Fin d, 0 < u i) ∧ (∀ i : Fin d, 0 ≤ (M *ᵥ u) i) := by sorry

theorem tcp2_implies_envelope_psd_and_props {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (h : IsTCP2 A B C) :
    HasCommonDiag A B C ∧
    (∀ i j : Fin d, 0 ≤ A i j) ∧
    B.IsHermitian ∧
    C.IsHermitian ∧
    (∀ i j : Fin d, i ≠ j → max (‖B i j‖ ^ 2) (‖C i j‖ ^ 2) ≤ (A i j).re * (A j i).re) ∧
    (envelopeMatrix A B C).PosSemidef := by sorry

theorem envelope_psd_iff_pos_scaling {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (hB_herm : B.IsHermitian) (hC_herm : C.IsHermitian) :
    (envelopeMatrix A B C).PosSemidef ↔
    ∃ u : Fin d → ℝ, (∀ i : Fin d, 0 < u i) ∧ (∀ i : Fin d, 0 ≤ (envelopeMatrix A B C *ᵥ u) i) := by
  sorry

theorem pos_scaling_iff_weighted_split {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (hB_herm : B.IsHermitian) (hC_herm : C.IsHermitian) :
    (∃ u : Fin d → ℝ, (∀ i : Fin d, 0 < u i) ∧ (∀ i : Fin d, 0 ≤ (envelopeMatrix A B C *ᵥ u) i)) ↔
    (∃ W : Matrix (Fin d) (Fin d) ℝ,
      (∀ i j : Fin d, 0 ≤ W i j) ∧
      (∀ i : Fin d, W i i = 0) ∧
      (∀ i : Fin d, ∑ j ∈ Finset.univ.erase i, W i j ≤ (A i i).re) ∧
      (∀ i j : Fin d, i ≠ j → max (‖B i j‖ ^ 2) (‖C i j‖ ^ 2) ≤ W i j * W j i)) := by sorry

theorem tcp2_iff_envelope_psd {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (h_diag : HasCommonDiag A B C)
    (hA_nonneg : ∀ i j : Fin d, 0 ≤ A i j)
    (hB_herm : B.IsHermitian)
    (hC_herm : C.IsHermitian) :
    IsTCP2 A B C ↔
    (∀ i j : Fin d, i ≠ j → max (‖B i j‖ ^ 2) (‖C i j‖ ^ 2) ≤ (A i j).re * (A j i).re) ∧
    (envelopeMatrix A B C).PosSemidef := by sorry

theorem tcp2_four_way_equiv {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (h_diag : HasCommonDiag A B C)
    (hA_nonneg : ∀ i j : Fin d, 0 ≤ A i j)
    (hB_herm : B.IsHermitian)
    (hC_herm : C.IsHermitian) :
    (IsTCP2 A B C ↔
      (∀ i j : Fin d, i ≠ j → max (‖B i j‖ ^ 2) (‖C i j‖ ^ 2) ≤ (A i j).re * (A j i).re) ∧
      (envelopeMatrix A B C).PosSemidef) ∧
    (((∀ i j : Fin d, i ≠ j → max (‖B i j‖ ^ 2) (‖C i j‖ ^ 2) ≤ (A i j).re * (A j i).re) ∧
      (envelopeMatrix A B C).PosSemidef) ↔
      (∀ i j : Fin d, i ≠ j → max (‖B i j‖ ^ 2) (‖C i j‖ ^ 2) ≤ (A i j).re * (A j i).re) ∧
      ∃ u : Fin d → ℝ, (∀ i : Fin d, 0 < u i) ∧ (∀ i : Fin d, 0 ≤ (envelopeMatrix A B C *ᵥ u) i)) ∧
    (((∀ i j : Fin d, i ≠ j → max (‖B i j‖ ^ 2) (‖C i j‖ ^ 2) ≤ (A i j).re * (A j i).re) ∧
      ∃ u : Fin d → ℝ, (∀ i : Fin d, 0 < u i) ∧ (∀ i : Fin d, 0 ≤ (envelopeMatrix A B C *ᵥ u) i)) ↔
      (∀ i j : Fin d, i ≠ j → max (‖B i j‖ ^ 2) (‖C i j‖ ^ 2) ≤ (A i j).re * (A j i).re) ∧
      ∃ W : Matrix (Fin d) (Fin d) ℝ,
        (∀ i j : Fin d, 0 ≤ W i j) ∧
        (∀ i : Fin d, W i i = 0) ∧
        (∀ i : Fin d, ∑ j ∈ Finset.univ.erase i, W i j ≤ (A i i).re) ∧
        (∀ i j : Fin d, i ≠ j → max (‖B i j‖ ^ 2) (‖C i j‖ ^ 2) ≤ W i j * W j i)) := by sorry

theorem tcp2_implies_docChoi_eb {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (h : IsTCP2 A B C) :
    IsEntanglementBreaking (docChoi A B C) := by sorry

theorem doc_compose_tcp2_iff_envelope_psd {d : ℕ} {A B C D E F : Matrix (Fin d) (Fin d) ℂ}
    (hABC : HasCommonDiag A B C) (hPPT1 : IsPPTChannel (docChoi A B C))
    (hDEF : HasCommonDiag D E F) (hPPT2 : IsPPTChannel (docChoi D E F)) :
    let G := A * D
    let H := docComposeH A B C D E F
    let K := docComposeK A B C D E F
    (IsTCP2 G H K ↔
      (∀ i k : Fin d, i ≠ k → max (‖H i k‖ ^ 2) (‖K i k‖ ^ 2) ≤ (G i k).re * (G k i).re) ∧
      (envelopeMatrix G H K).PosSemidef) ∧
    (IsTCP2 G H K → IsEntanglementBreaking (choiCompose (docChoi A B C) (docChoi D E F))) := by
  sorry

theorem doc_compose_l1_coherence_eb {d : ℕ} {A B C D E F : Matrix (Fin d) (Fin d) ℂ}
    (hABC : HasCommonDiag A B C) (hPPT1 : IsPPTChannel (docChoi A B C))
    (hDEF : HasCommonDiag D E F) (hPPT2 : IsPPTChannel (docChoi D E F))
    (h_pair : ∀ i k : Fin d, i ≠ k →
      max (‖docComposeH A B C D E F i k‖ ^ 2) (‖docComposeK A B C D E F i k‖ ^ 2) ≤
        ((A * D) i k).re * ((A * D) k i).re)
    (h_l1 : ∀ i k : Fin d, i ≠ k →
      0 < max ‖docComposeH A B C D E F i k‖ ‖docComposeK A B C D E F i k‖ →
      coherenceRowSum (docComposeH A B C D E F) (docComposeK A B C D E F) i *
        coherenceRowSum (docComposeH A B C D E F) (docComposeK A B C D E F) k ≤
        ((A * D) i i).re * ((A * D) k k).re) :
    IsTCP2 (A * D) (docComposeH A B C D E F) (docComposeK A B C D E F) ∧
    IsEntanglementBreaking (choiCompose (docChoi A B C) (docChoi D E F)) := by sorry

theorem nechita_park_implies_envelope_psd {d : ℕ} (hd : 2 ≤ d)
    {A B C D E F : Matrix (Fin d) (Fin d) ℂ}
    (hABC : HasCommonDiag A B C) (hPPT1 : IsPPTChannel (docChoi A B C))
    (hDEF : HasCommonDiag D E F) (hPPT2 : IsPPTChannel (docChoi D E F))
    (h_pair : ∀ i k : Fin d, i ≠ k →
      max (‖docComposeH A B C D E F i k‖ ^ 2) (‖docComposeK A B C D E F i k‖ ^ 2) ≤
        ((A * D) i k).re * ((A * D) k i).re)
    (h_np : ∀ i k : Fin d, i ≠ k →
      max (‖docComposeH A B C D E F i k‖ ^ 2) (‖docComposeK A B C D E F i k‖ ^ 2) ≤
        ((A i i).re * (D i i).re / ((d : ℝ) - 1) + (A i k).re * (D k i).re) *
        ((A k k).re * (D k k).re / ((d : ℝ) - 1) + (A k i).re * (D i k).re)) :
    IsTCP2 (A * D) (docComposeH A B C D E F) (docComposeK A B C D E F) ∧
    IsEntanglementBreaking (choiCompose (docChoi A B C) (docChoi D E F)) := by sorry

theorem isEntanglementBreaking_add {d : ℕ} {C0 C1 : ChoiMatrix d}
    (h0 : IsEntanglementBreaking C0) (h1 : IsEntanglementBreaking C1) :
    IsEntanglementBreaking (C0 + C1) := by sorry

theorem doc_core_plus_envelope_eb {d : ℕ}
    {G H K G0 H0 K0 G1 H1 K1 : Matrix (Fin d) (Fin d) ℂ}
    (hG : G = G0 + G1) (hH : H = H0 + H1) (hK : K = K0 + K1)
    (h_core : IsEntanglementBreaking (docChoi G0 H0 K0))
    (h_diag1 : HasCommonDiag G1 H1 K1)
    (hG1_nonneg : ∀ i j : Fin d, 0 ≤ G1 i j)
    (hH1_herm : H1.IsHermitian)
    (hK1_herm : K1.IsHermitian)
    (h_pair1 : ∀ i k : Fin d, i ≠ k → max (‖H1 i k‖ ^ 2) (‖K1 i k‖ ^ 2) ≤ (G1 i k).re * (G1 k i).re)
    (h_env1 : (envelopeMatrix G1 H1 K1).PosSemidef) :
    IsEntanglementBreaking (docChoi G H K) := by sorry

theorem horn_diananda_identity (x0 x1 x2 x3 x4 : ℝ) :
    (x0 + x1 + x2 + x3 + x4) *
      ((x0 ^ 2 - 2 * x0 * x1 + 2 * x0 * x2) +
       (x1 ^ 2 - 2 * x1 * x2 + 2 * x1 * x3) +
       (x2 ^ 2 - 2 * x2 * x3 + 2 * x2 * x4) +
       (x3 ^ 2 - 2 * x3 * x4 + 2 * x3 * x0) +
       (x4 ^ 2 - 2 * x4 * x0 + 2 * x4 * x1)) =
    x0 * (x0 - x1 + x2 + x3 - x4) ^ 2 +
    x1 * (x1 - x2 + x3 + x4 - x0) ^ 2 +
    x2 * (x2 - x3 + x4 + x0 - x1) ^ 2 +
    x3 * (x3 - x4 + x0 + x1 - x2) ^ 2 +
    x4 * (x4 - x0 + x1 + x2 - x3) ^ 2 +
    4 * (x0 * x1 * x3 + x1 * x2 * x4 + x2 * x3 * x0 + x3 * x4 * x1 + x4 * x0 * x2) := by sorry

theorem horn_copositive {x0 x1 x2 x3 x4 : ℝ}
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) :
    0 ≤ (x0 ^ 2 - 2 * x0 * x1 + 2 * x0 * x2) +
        (x1 ^ 2 - 2 * x1 * x2 + 2 * x1 * x3) +
        (x2 ^ 2 - 2 * x2 * x3 + 2 * x2 * x4) +
        (x3 ^ 2 - 2 * x3 * x4 + 2 * x3 * x0) +
        (x4 ^ 2 - 2 * x4 * x0 + 2 * x4 * x1) := by sorry

theorem cHorn5_isPPTChannel :
    IsPPTChannel C_Horn5 ∧
    partialTranspose C_Horn5 = C_Horn5 ∧
    (∀ i : Fin 5, ∑ j : Fin 5, A_5 i j = 1) ∧
    (∀ j : Fin 5, ∑ i : Fin 5, A_5 i j = 1) := by sorry

theorem hornWitnessFunctional_nonneg_of_eb {C : ChoiMatrix 5} (h : IsEntanglementBreaking C) :
    0 ≤ (hornWitnessFunctional C).re := by sorry

theorem cHorn5_not_eb :
    hornWitnessFunctional C_Horn5 = (-5 / 11 : ℂ) ∧ ¬ IsEntanglementBreaking C_Horn5 := by sorry

theorem cHorn5_sq_fails_gonzalez_and_nechitaPark :
    let G5 := A_5 * A_5
    let H5 := docComposeH A_5 A_5 A_5 A_5 A_5 A_5
    let R5 := mgCorrR A_5 A_5 A_5 A_5 A_5 A_5
    let S5 := mgCorrS A_5 A_5 A_5 A_5 A_5 A_5
    let κ5 := mgKappa A_5 A_5 A_5 A_5 A_5 A_5
    (∀ i : Fin 5, 0 < mgQ A_5 A_5 i) ∧
    R5 = S5 ∧
    R5.rank = 5 ∧
    S5.rank = 5 ∧
    κ5 = 2 ∧
    (G5 0 2).re = 9 / 121 ∧
    2 * (κ5 : ℝ) * (A_5 0 0).re * (A_5 2 2).re = 100 / 121 ∧
    (G5 0 2).re < 2 * (κ5 : ℝ) * (A_5 0 0).re * (A_5 2 2).re ∧
    ((A_5 0 0).re * (A_5 0 0).re / 4 + (A_5 0 1).re * (A_5 1 0).re) ^ 2 = 3721 / 234256 ∧
    ‖H5 0 1‖ ^ 2 = 324 / 14641 ∧
    ((A_5 0 0).re * (A_5 0 0).re / 4 + (A_5 0 1).re * (A_5 1 0).re) ^ 2 < ‖H5 0 1‖ ^ 2 := by sorry

theorem cHorn5_sq_eb_35_terms :
    let G5 := A_5 * A_5
    let H5 := docComposeH A_5 A_5 A_5 A_5 A_5 A_5
    let K5 := docComposeK A_5 A_5 A_5 A_5 A_5 A_5
    (∀ i : Fin 5, coherenceRowSum H5 K5 i = 36 / 121 ∧ (G5 i i).re = 43 / 121) ∧
    IsTCP2 G5 H5 K5 ∧
    IsEntanglementBreaking (choiCompose C_Horn5 C_Horn5) ∧
    ∃ (w : Fin 35 → ℚ) (u v : Fin 35 → Fin 5 → ℚ),
      (∀ t : Fin 35, 0 ≤ w t) ∧
      ∀ i j k l : Fin 5,
        choiCompose C_Horn5 C_Horn5 (i, j) (k, l) =
        ∑ t : Fin 35, ((w t * (u t i * u t k) * (v t j * v t l) : ℚ) : ℂ) := by sorry

theorem c4_isPPTChannel :
    IsPPTChannel C_4 ∧
    partialTranspose C_4 = C_4 ∧
    (∀ i : Fin 4, ∑ j : Fin 4, A_4 i j = 1) ∧
    (∀ j : Fin 4, ∑ i : Fin 4, A_4 i j = 1) := by sorry

theorem c4_not_eb : ¬ IsEntanglementBreaking C_4 := by sorry

theorem c4_sq_not_tcp2_and_fails_prior :
    let G4 := A_4 * A_4
    let H4 := docComposeH A_4 B_4 B_4 A_4 B_4 B_4
    let K4 := docComposeK A_4 B_4 B_4 A_4 B_4 B_4
    let R4 := mgCorrR A_4 B_4 B_4 A_4 B_4 B_4
    let S4 := mgCorrS A_4 B_4 B_4 A_4 B_4 B_4
    let κ4 := mgKappa A_4 B_4 B_4 A_4 B_4 B_4
    (∑ i : Fin 4, ∑ j : Fin 4, envelopeMatrix G4 H4 K4 i j) = -1 / 3 ∧
    ¬ (envelopeMatrix G4 H4 K4).PosSemidef ∧
    ¬ IsTCP2 G4 H4 K4 ∧
    (∀ i : Fin 4, 0 < mgQ A_4 A_4 i) ∧
    R4 = S4 ∧
    R4.rank = 2 ∧
    S4.rank = 2 ∧
    κ4 = 2 ∧
    (G4 3 3).re = 7 / 27 ∧
    2 * (κ4 : ℝ) * (A_4 3 3).re * (A_4 3 3).re = 4 / 9 ∧
    (G4 3 3).re < 2 * (κ4 : ℝ) * (A_4 3 3).re * (A_4 3 3).re ∧
    (G4 0 3).re = 20 / 81 ∧
    2 * (κ4 : ℝ) * (A_4 0 0).re * (A_4 3 3).re = 24 / 81 ∧
    (G4 0 3).re < 2 * (κ4 : ℝ) * (A_4 0 0).re * (A_4 3 3).re ∧
    ((A_4 0 0).re * (A_4 0 0).re / 3 + (A_4 0 1).re * (A_4 1 0).re) *
      ((A_4 1 1).re * (A_4 1 1).re / 3 + (A_4 1 0).re * (A_4 0 1).re) = 256 / 59049 ∧
    ‖H4 0 1‖ ^ 2 = 64 / 6561 ∧
    ((A_4 0 0).re * (A_4 0 0).re / 3 + (A_4 0 1).re * (A_4 1 0).re) *
      ((A_4 1 1).re * (A_4 1 1).re / 3 + (A_4 1 0).re * (A_4 0 1).re) < ‖H4 0 1‖ ^ 2 := by sorry

theorem c4_sq_eb_24_terms :
    IsEntanglementBreaking (choiCompose C_4 C_4) ∧
    ∃ (w : Fin 24 → ℚ) (u v : Fin 24 → Fin 4 → ℚ),
      (∀ t : Fin 24, 0 ≤ w t) ∧
      ∀ i j k l : Fin 4,
        choiCompose C_4 C_4 (i, j) (k, l) =
        ∑ t : Fin 24, ((w t * (u t i * u t k) * (v t j * v t l) : ℚ) : ℂ) := by sorry

end DOCQuantumChannels
