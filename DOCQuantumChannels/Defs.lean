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
# Core Definitions for Diagonal-Orthogonal Covariant Quantum Channels and PPT-Squared Criteria

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Defines the Choi-matrix quantum channel predicates (`ChoiMatrix`, `partialTranspose`,
`IsTracePreserving`, `IsChoiChannel`, `IsPPTChannel`, `choiCompose`, `choiId`,
`IsEntanglementBreaking`), Diagonal-Orthogonal Covariant (DOC) channel embeddings and
composition operators (`HasCommonDiag`, `docChoi`, `docComposeH`, `docComposeK`),
the real envelope comparison matrix (symmetric for Hermitian `B, C`) and
factor-width-2 triplewise completely positive
cone (`envelopeMatrix`, `IsTCP2`, `coherenceRowSum`), the normalized correlation matrices of
Márquez González (2026) (`mgSH`, `mgSK`, `mgQ`, `mgCorrR`, `mgCorrS`), a rank-sensitive factor
(`mgKappa`) computed after extending `R` and `S` by the identity where `q_i = 0`,
and the explicit rational bound-entangled
DOC witnesses in dimensions `d = 5` (`A_5`, `C_Horn5`, `hornWitnessFunctional`) and
`d = 4` (`A_4`, `B_4`, `C_4`).
-/

@[expose] public section

namespace DOCQuantumChannels

open Matrix
open scoped BigOperators ComplexOrder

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

/-- Explicit rational `4 × 4` bistochastic classical transition matrix `A_4` (`9 A_4` has `3` at
`(3,3)`, `4` on the 3-cycle `(0,1),(1,2),(2,0)`, `1` on the reverse 3-cycle, and `2` elsewhere). -/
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

end DOCQuantumChannels
