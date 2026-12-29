/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DOCQuantumChannels.EnvelopeTCP2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorems 6 and 7: Explicit Rational Bound-Entangled Separation Witnesses in `d = 5` and `d = 4`

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Establishes:
- **Theorem 6 (`horn_diananda_identity`, `horn_copositive`, `cHorn5_isPPTChannel`,
  `hornWitnessFunctional_nonneg_of_eb`, `cHorn5_not_eb`,
  `cHorn5_sq_fails_gonzalez_and_nechitaPark`, `cHorn5_sq_eb_35_terms`):**
  Explicit rational `d = 5` bistochastic Horn DOC channel `C_Horn5` (`11 A_5 = circ(5, 3, 0, 0, 3)`)
  that is PPT bound-entangled (witness value `-5/11 < 0`), defeats both Márquez González (2026)
  and Nechita-Park (2025) upon squaring, and satisfies `IsEntanglementBreaking (choiCompose C_Horn5 C_Horn5)`
  with an explicit 35-term rational rank-one product PSD decomposition.
- **Theorem 7 (`c4_isPPTChannel`, `c4_not_eb`, `c4_sq_not_tcp2_and_fails_prior`,
  `c4_sq_eb_24_terms`):**
  Explicit rational `d = 4` bistochastic DOC channel `C_4 : ChoiMatrix 4` that is PPT
  bound-entangled (proved via 3-cycle Cauchy-Schwarz equality rigidity), escapes `TCP_4^2`
  upon squaring (`e^T M_env e = -1/3 < 0`), defeats both Márquez González (2026) and
  Nechita-Park (2025), yet satisfies `IsEntanglementBreaking (choiCompose C_4 C_4)`, proved
  directly from an explicit 24-term rational rank-one product PSD certificate with the same
  core-plus-residual structure (8 sign-twirled core terms plus 16 computational-basis residual terms).
-/

@[expose] public section

namespace DOCQuantumChannels

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

/-! ## Section 1: Theorem 6 — Explicit Rational `d = 5` Horn Witness `C_Horn5` -/

/-- Diananda's polynomial identity for the `5 × 5` Horn form expresses the form times
the sum of the variables as weighted squares plus cubic products. -/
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
    4 * (x0 * x1 * x3 + x1 * x2 * x4 + x2 * x3 * x0 + x3 * x4 * x1 + x4 * x0 * x2) := by
  ring

/-- Copositivity of the `5 × 5` Horn quadratic form on the nonnegative orthant `ℝ_{≥ 0}^5`. -/
theorem horn_copositive {x0 x1 x2 x3 x4 : ℝ}
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) :
    0 ≤ (x0 ^ 2 - 2 * x0 * x1 + 2 * x0 * x2) +
        (x1 ^ 2 - 2 * x1 * x2 + 2 * x1 * x3) +
        (x2 ^ 2 - 2 * x2 * x3 + 2 * x2 * x4) +
        (x3 ^ 2 - 2 * x3 * x4 + 2 * x3 * x0) +
        (x4 ^ 2 - 2 * x4 * x0 + 2 * x4 * x1) := by
  by_cases hsum : x0 + x1 + x2 + x3 + x4 = 0
  · have hx0 : x0 = 0 := by linarith
    have hx1 : x1 = 0 := by linarith
    have hx2 : x2 = 0 := by linarith
    have hx3 : x3 = 0 := by linarith
    have hx4 : x4 = 0 := by linarith
    subst hx0 hx1 hx2 hx3 hx4
    norm_num
  · have hpos : 0 < x0 + x1 + x2 + x3 + x4 :=
      lt_of_le_of_ne (by linarith) (Ne.symm hsum)
    have hprod : 0 ≤ (x0 + x1 + x2 + x3 + x4) *
        ((x0 ^ 2 - 2 * x0 * x1 + 2 * x0 * x2) +
         (x1 ^ 2 - 2 * x1 * x2 + 2 * x1 * x3) +
         (x2 ^ 2 - 2 * x2 * x3 + 2 * x2 * x4) +
         (x3 ^ 2 - 2 * x3 * x4 + 2 * x3 * x0) +
         (x4 ^ 2 - 2 * x4 * x0 + 2 * x4 * x1)) := by
      rw [horn_diananda_identity]
      positivity
    exact nonneg_of_mul_nonneg_right hprod hpos

/-- Rational unit lower triangular factor `L` in `A_5 = L * Matrix.diagonal hornD5 * Lᴴ`. -/
private noncomputable def hornL5 : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 0 => 3 / 5
    | 1, 1 => 1
    | 2, 1 => 15 / 16
    | 2, 2 => 1
    | 3, 2 => 48 / 35
    | 3, 3 => 1
    | 4, 0 => 3 / 5
    | 4, 1 => -9 / 16
    | 4, 2 => 27 / 35
    | 4, 3 => 24 / 31
    | 4, 4 => 1
    | _, _ => 0

/-- Exact rational diagonal pivots `D` of `A_5 = L D L^†` (`5/11, 16/55, 35/176, 31/385, 11/341`). -/
private noncomputable def hornD5 : Fin 5 → ℂ :=
  fun i =>
    match i.val with
    | 0 => 5 / 11
    | 1 => 16 / 55
    | 2 => 35 / 176
    | 3 => 31 / 385
    | _ => 11 / 341

/-- Positive semidefiniteness of `A_5` via exact rational `L D L^†` factorization. -/
private lemma A5_posSemidef : A_5.PosSemidef := by
  have hD_nonneg : 0 ≤ hornD5 := by
    intro i
    change (0 : ℂ) ≤ hornD5 i
    rw [RCLike.nonneg_iff]
    fin_cases i <;> dsimp [hornD5] <;> norm_num
  have hD_psd : (Matrix.diagonal hornD5).PosSemidef := Matrix.PosSemidef.diagonal hD_nonneg
  have hLDL_psd : (hornL5 * Matrix.diagonal hornD5 * hornL5ᴴ).PosSemidef :=
    hD_psd.mul_mul_conjTranspose_same hornL5
  have h_eq : A_5 = hornL5 * Matrix.diagonal hornD5 * hornL5ᴴ := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;>
      dsimp only [A_5, hornL5, hornD5, Matrix.of_apply] <;> norm_num
  rwa [h_eq]

/-- Theorem 6(1): `C_Horn5` is a bistochastic PPT DOC channel fixed by output partial transpose. -/
theorem cHorn5_isPPTChannel :
    IsPPTChannel C_Horn5 ∧
    partialTranspose C_Horn5 = C_Horn5 ∧
    (∀ i : Fin 5, ∑ j : Fin 5, A_5 i j = 1) ∧
    (∀ j : Fin 5, ∑ i : Fin 5, A_5 i j = 1) := by
  have hdiag : HasCommonDiag A_5 A_5 A_5 := ⟨fun _ => rfl, fun _ => rfl⟩
  have hrow : ∀ i : Fin 5, ∑ j : Fin 5, A_5 i j = 1 := by
    intro i
    fin_cases i <;> simp [A_5, Fin.sum_univ_five] <;> norm_num
  have hcol : ∀ j : Fin 5, ∑ i : Fin 5, A_5 i j = 1 := by
    intro j
    fin_cases j <;> simp [A_5, Fin.sum_univ_five] <;> norm_num
  have h_nonneg : ∀ i j : Fin 5, 0 ≤ A_5 j i := by
    intro i j
    rw [RCLike.nonneg_iff]
    fin_cases i <;> fin_cases j <;> simp [A_5] <;> norm_num
  have h_pair : ∀ i k : Fin 5, i ≠ k → max (‖A_5 i k‖ ^ 2) (‖A_5 i k‖ ^ 2) ≤ (A_5 i k).re * (A_5 k i).re := by
    intro i k _
    rw [max_self]
    fin_cases i <;> fin_cases k <;> simp [A_5] <;> norm_num
  have hppt : IsPPTChannel C_Horn5 :=
    (docChoi_isPPTChannel_iff hdiag).mpr ⟨hcol, h_nonneg, A5_posSemidef, A5_posSemidef, h_pair⟩
  have hpt : partialTranspose C_Horn5 = C_Horn5 := docChoi_partialTranspose A_5 A_5 A_5
  exact ⟨hppt, hpt, hrow, hcol⟩

/-- Helper: `hornWitnessFunctional` has nonnegative real part on every rank-one product PSD term
`|u⟩⟨u| ⊗ |v⟩⟨v|`. -/
private lemma hornWitness_rankOne_nonneg (u v : Fin 5 → ℂ) :
    (0 : ℝ) ≤ (hornWitnessFunctional
      (Matrix.of fun (i, j) (k, l) => (u i * star (u k)) * (v j * star (v l)))).re := by
  let x : Fin 5 → ℝ := fun i => ‖u i‖ * ‖v i‖
  have hx : ∀ i : Fin 5, 0 ≤ x i := fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h_term : ∀ i : Fin 5,
      (((u i * star (u i)) * (v i * star (v i)) +
        (u i * star (u i)) * (v (i + 2) * star (v (i + 2))) +
        (u (i + 2) * star (u (i + 2))) * (v i * star (v i)) -
        (u i * star (u (i + 1))) * (v i * star (v (i + 1))) -
        (u (i + 1) * star (u i)) * (v (i + 1) * star (v i)))).re ≥
      x i ^ 2 - 2 * x i * x (i + 1) + 2 * x i * x (i + 2) := by
    intro i
    have hre_diag : ((u i * star (u i)) * (v i * star (v i))).re = x i ^ 2 := by
      have hc1 := Complex.mul_conj' (u i)
      have hc2 := Complex.mul_conj' (v i)
      rw [← Complex.star_def] at hc1 hc2
      rw [hc1, hc2, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      dsimp [x]
      ring
    have hre_p2a : ((u i * star (u i)) * (v (i + 2) * star (v (i + 2)))).re =
        ‖u i‖ ^ 2 * ‖v (i + 2)‖ ^ 2 := by
      have hc1 := Complex.mul_conj' (u i)
      have hc2 := Complex.mul_conj' (v (i + 2))
      rw [← Complex.star_def] at hc1 hc2
      rw [hc1, hc2, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have hre_p2b : ((u (i + 2) * star (u (i + 2))) * (v i * star (v i))).re =
        ‖u (i + 2)‖ ^ 2 * ‖v i‖ ^ 2 := by
      have hc1 := Complex.mul_conj' (u (i + 2))
      have hc2 := Complex.mul_conj' (v i)
      rw [← Complex.star_def] at hc1 hc2
      rw [hc1, hc2, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have h_amgm : 2 * x i * x (i + 2) ≤ ‖u i‖ ^ 2 * ‖v (i + 2)‖ ^ 2 + ‖u (i + 2)‖ ^ 2 * ‖v i‖ ^ 2 := by
      dsimp [x]
      nlinarith [sq_nonneg (‖u i‖ * ‖v (i + 2)‖ - ‖u (i + 2)‖ * ‖v i‖)]
    let z1 : ℂ := (u i * v i) * star (u (i + 1) * v (i + 1))
    have hz1_eq : (u i * star (u (i + 1))) * (v i * star (v (i + 1))) = z1 := by
      change (u i * star (u (i + 1))) * (v i * star (v (i + 1))) =
        (u i * v i) * star (u (i + 1) * v (i + 1))
      rw [star_mul']
      ring
    have hz2_eq : (u (i + 1) * star (u i)) * (v (i + 1) * star (v i)) = star z1 := by
      change (u (i + 1) * star (u i)) * (v (i + 1) * star (v i)) =
        star ((u i * v i) * star (u (i + 1) * v (i + 1)))
      simp only [star_mul', star_star]
      ring
    have hz_re_le : z1.re ≤ x i * x (i + 1) := by
      have h1 : z1.re ≤ ‖z1‖ := Complex.re_le_norm z1
      have h2 : ‖z1‖ = x i * x (i + 1) := by
        change ‖(u i * v i) * star (u (i + 1) * v (i + 1))‖ = (‖u i‖ * ‖v i‖) * (‖u (i + 1)‖ * ‖v (i + 1)‖)
        simp only [norm_mul, norm_star]
      linarith
    simp only [Complex.sub_re, Complex.add_re, hre_diag, hre_p2a, hre_p2b, hz1_eq, hz2_eq]
    rw [Complex.star_def, Complex.conj_re]
    linarith
  simp only [hornWitnessFunctional, Matrix.of_apply, Complex.re_sum]
  have hsum_ge := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h_term i
  rw [Fin.sum_univ_five] at hsum_ge
  have h_chain : (0 : Fin 5) + 1 = 1 ∧ (0 : Fin 5) + 2 = 2 ∧
      (1 : Fin 5) + 1 = 2 ∧ (1 : Fin 5) + 2 = 3 ∧
      (2 : Fin 5) + 1 = 3 ∧ (2 : Fin 5) + 2 = 4 ∧
      (3 : Fin 5) + 1 = 4 ∧ (3 : Fin 5) + 2 = 0 ∧
      (4 : Fin 5) + 1 = 0 ∧ (4 : Fin 5) + 2 = 1 := by decide
  rcases h_chain with ⟨h01, h02, h11, h12, h21, h22, h31, h32, h41, h42⟩
  rw [h01, h02, h11, h12, h21, h22, h31, h32, h41, h42] at hsum_ge
  have hcop := horn_copositive (hx 0) (hx 1) (hx 2) (hx 3) (hx 4)
  linarith

/-- Theorem 6(2a) proves that the real part of `hornWitnessFunctional` is nonnegative
on every entanglement-breaking Choi matrix in dimension five. -/
theorem hornWitnessFunctional_nonneg_of_eb {C : ChoiMatrix 5} (h : IsEntanglementBreaking C) :
    0 ≤ (hornWitnessFunctional C).re := by
  rcases h with ⟨r, P, Q, hPQ, hC⟩
  have h_factor : ∀ t : Fin r,
      ∃ (X Y : Matrix (Fin 5) (Fin 5) ℂ), P t = star X * X ∧ Q t = star Y * Y := by
    intro t
    obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hPQ t).1.nonneg
    obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hPQ t).2.nonneg
    exact ⟨X, Y, hX, hY⟩
  choose X Y hXY using h_factor
  have hC_expand : ∀ i j k l : Fin 5,
      C (i, j) (k, l) =
      ∑ t : Fin r, ∑ m : Fin 5, ∑ n : Fin 5,
        (star (X t m i) * X t m k) * (star (Y t n j) * Y t n l) := by
    intro i j k l
    rw [hC i j k l]
    refine Finset.sum_congr rfl fun t _ => ?_
    obtain ⟨hPt, hQt⟩ := hXY t
    have hp : P t i k = ∑ m : Fin 5, star (X t m i) * X t m k := by
      rw [hPt, Matrix.star_eq_conjTranspose, Matrix.mul_apply]; rfl
    have hq : Q t j l = ∑ n : Fin 5, star (Y t n j) * Y t n l := by
      rw [hQt, Matrix.star_eq_conjTranspose, Matrix.mul_apply]; rfl
    rw [hp, hq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
  let R1 : Fin r → Fin 5 → Fin 5 → ChoiMatrix 5 := fun t m n =>
    Matrix.of fun (i, j) (k, l) =>
      ((star (X t m i)) * star (star (X t m k))) * ((star (Y t n j)) * star (star (Y t n l)))
  have hW_eq :
      (hornWitnessFunctional C).re =
      ∑ t : Fin r, ∑ m : Fin 5, ∑ n : Fin 5, (hornWitnessFunctional (R1 t m n)).re := by
    have h_entry : ∀ i j k l : Fin 5,
        C (i, j) (k, l) = ∑ t : Fin r, ∑ m : Fin 5, ∑ n : Fin 5, R1 t m n (i, j) (k, l) := by
      intro i j k l
      rw [hC_expand]
      simp [R1]
    have h_lin : ∀ A B : ChoiMatrix 5,
        hornWitnessFunctional (A + B) = hornWitnessFunctional A + hornWitnessFunctional B := by
      intro A B
      simp only [hornWitnessFunctional, Matrix.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h_zero : hornWitnessFunctional 0 = 0 := by
      simp [hornWitnessFunctional]
    have h_sum_choi : C = ∑ t : Fin r, ∑ m : Fin 5, ∑ n : Fin 5, R1 t m n := by
      ext ⟨i, j⟩ ⟨k, l⟩
      rw [h_entry i j k l]
      simp [Matrix.sum_apply]
    let f : ChoiMatrix 5 →+ ℝ :=
      { toFun := fun M => (hornWitnessFunctional M).re
        map_zero' := by simp [h_zero]
        map_add' := fun A B => by rw [h_lin, Complex.add_re] }
    change f C = ∑ t : Fin r, ∑ m : Fin 5, ∑ n : Fin 5, f (R1 t m n)
    rw [h_sum_choi, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => map_sum f _ _
  rw [hW_eq]
  refine Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => ?_
  exact hornWitness_rankOne_nonneg (fun i => star (X t m i)) (fun j => star (Y t n j))

/-- Theorem 6(2b): `hornWitnessFunctional C_Horn5 = -5 / 11` and `¬ IsEntanglementBreaking C_Horn5`
(`C_Horn5` is strictly bound-entangled). -/
theorem cHorn5_not_eb :
    hornWitnessFunctional C_Horn5 = (-5 / 11 : ℂ) ∧ ¬ IsEntanglementBreaking C_Horn5 := by
  have hval : hornWitnessFunctional C_Horn5 = (-5 / 11 : ℂ) := by
    have hterm : ∀ i : Fin 5,
        C_Horn5 (i, i) (i, i) + C_Horn5 (i, i + 2) (i, i + 2) + C_Horn5 (i + 2, i) (i + 2, i) -
          C_Horn5 (i, i) (i + 1, i + 1) - C_Horn5 (i + 1, i + 1) (i, i) = (-1 / 11 : ℂ) := by
      intro i
      fin_cases i <;> simp [C_Horn5, docChoi, A_5] <;> norm_num
    simp only [hornWitnessFunctional, hterm, Fin.sum_univ_five]
    norm_num
  refine ⟨hval, fun heb => ?_⟩
  have hnonneg := hornWitnessFunctional_nonneg_of_eb heb
  rw [hval] at hnonneg
  norm_num at hnonneg

/-- Helper: Exact entries of `A_5 * A_5` (`121 A_5^2 = circ(43, 30, 9, 9, 30)`). -/
private lemma A5_sq_apply (i j : Fin 5) :
    (A_5 * A_5) i j =
    if j = i then (43 / 121 : ℂ)
    else if j = i + 1 ∨ i = j + 1 then (30 / 121 : ℂ)
    else (9 / 121 : ℂ) := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, A_5, Fin.sum_univ_five] <;> norm_num

/-- Helper: Exact entries of `docComposeH A_5 A_5 A_5 A_5 A_5 A_5` (`121 H_5 = circ(43, 18, 0, 0, 18)`). -/
private lemma H5_apply (i j : Fin 5) :
    docComposeH A_5 A_5 A_5 A_5 A_5 A_5 i j =
    if j = i then (43 / 121 : ℂ)
    else if j = i + 1 ∨ i = j + 1 then (18 / 121 : ℂ)
    else 0 := by
  rw [docComposeH]
  simp only [Matrix.of_apply, A5_sq_apply]
  fin_cases i <;> fin_cases j <;> simp [A_5] <;> norm_num

/-- Helper: `docComposeK` equals `docComposeH` on `(A_5, A_5, A_5)`. -/
private lemma K5_eq_H5 :
    docComposeK A_5 A_5 A_5 A_5 A_5 A_5 = docComposeH A_5 A_5 A_5 A_5 A_5 A_5 := by
  ext i j
  simp [docComposeK, docComposeH]

/-- Theorem 6(3): Both the Márquez González (2026, Corollary 2) rank-sensitive toroidal-core bound
(`rank R_5 = rank S_5 = 5`, `κ = 2`) and the Nechita-Park (2025, Proposition 6.2) uniform-split
bound fail strictly on `C_Horn5 ∘ C_Horn5`. -/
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
    ((A_5 0 0).re * (A_5 0 0).re / 4 + (A_5 0 1).re * (A_5 1 0).re) ^ 2 < ‖H5 0 1‖ ^ 2 := by
  intro G5 H5 R5 S5 κ5
  have hq5_pos : ∀ i : Fin 5, 0 < mgQ A_5 A_5 i := by
    intro i
    dsimp [mgQ]
    have hai : (A_5 i i).re = 5 / 11 := by fin_cases i <;> simp [A_5] <;> norm_num
    rw [hai]
    positivity
  have hq5_mul : ∀ i j : Fin 5,
      mgQ A_5 A_5 i * mgQ A_5 A_5 j = 2 * (A_5 i i).re * (A_5 j j).re := by
    intro i j
    have hi : 0 ≤ (A_5 i i).re := by fin_cases i <;> simp [A_5] <;> norm_num
    have hj : 0 ≤ (A_5 j j).re := by fin_cases j <;> simp [A_5] <;> norm_num
    dsimp [mgQ]
    rw [← Real.sqrt_mul (by positivity)]
    have hsq : 2 * (A_5 i i).re * (A_5 i i).re * (2 * (A_5 j j).re * (A_5 j j).re) =
        (2 * (A_5 i i).re * (A_5 j j).re) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hR5_eq_S5 : R5 = S5 := by
    ext i j
    simp [R5, S5, mgCorrR, mgCorrS, mgSH, mgSK]
  have hR5_apply : ∀ i j : Fin 5,
      R5 i j = if i = j then (1 : ℂ) else if j = i + 1 ∨ i = j + 1 then (9 / 25 : ℂ) else 0 := by
    intro i j
    dsimp only [R5, mgCorrR, Matrix.of_apply]
    rw [ite_eq_left ⟨ne_of_gt (hq5_pos i), ne_of_gt (hq5_pos j)⟩, hq5_mul i j]
    dsimp only [mgSH, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [A_5] <;> norm_num
  let R5_inv : Matrix (Fin 5) (Fin 5) ℂ :=
    Matrix.of fun i j =>
      if i = j then (19225 / 13717 : ℂ)
      else if j = i + 1 ∨ i = j + 1 then (-7650 / 13717 : ℂ)
      else (2025 / 13717 : ℂ)
  have hR5_left_inv : R5_inv * R5 = (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_five]
    simp_rw [hR5_apply]
    fin_cases i <;> fin_cases j <;> simp [R5_inv] <;> norm_num
  have hR5_rank : R5.rank = 5 := by
    apply le_antisymm
    · exact Matrix.rank_le_width R5
    · calc (5 : ℕ) = Fintype.card (Fin 5) := (Fintype.card_fin 5).symm
        _ = (1 : Matrix (Fin 5) (Fin 5) ℂ).rank := Matrix.rank_one.symm
        _ = (R5_inv * R5).rank := by rw [hR5_left_inv]
        _ ≤ R5.rank := Matrix.rank_mul_le_right R5_inv R5
  have hS5_rank : S5.rank = 5 := by
    rw [← hR5_eq_S5]
    exact hR5_rank
  have hsqrt5 : Nat.sqrt 5 = 2 := by
    symm
    rw [Nat.eq_sqrt]
    omega
  have hκ5 : κ5 = 2 := by
    dsimp only [κ5, mgKappa]
    change min (Nat.sqrt 5) (max R5.rank S5.rank) = 2
    rw [hsqrt5, hR5_rank, hS5_rank]
    decide
  have hg02 : (G5 0 2).re = 9 / 121 := by
    have h1 : G5 0 2 = (9 / 121 : ℂ) := by
      dsimp [G5]; rw [A5_sq_apply, ite_eq_right (by decide), ite_eq_right (by decide)]
    rw [h1]; norm_num
  have ha00 : (A_5 0 0).re = 5 / 11 := by dsimp [A_5]; norm_num
  have ha22 : (A_5 2 2).re = 5 / 11 := by dsimp [A_5]; norm_num
  have ha01 : (A_5 0 1).re = 3 / 11 := by dsimp [A_5]; norm_num
  have ha10 : (A_5 1 0).re = 3 / 11 := by dsimp [A_5]; norm_num
  have hh01 : ‖H5 0 1‖ ^ 2 = 324 / 14641 := by
    have h1 : H5 0 1 = ((18 / 121 : ℝ) : ℂ) := by
      dsimp [H5]; rw [H5_apply, ite_eq_right (by decide), ite_eq_left (by decide)]
      norm_num
    rw [h1, Complex.norm_of_nonneg (by norm_num)]
    norm_num
  refine ⟨hq5_pos, hR5_eq_S5, hR5_rank, hS5_rank, hκ5, hg02, ?_, ?_, ?_, hh01, ?_⟩
  · rw [hκ5, ha00, ha22]; norm_num
  · rw [hg02, hκ5, ha00, ha22]; norm_num
  · rw [ha00, ha01, ha10]; norm_num
  · rw [ha00, ha01, ha10, hh01]; norm_num

/-- Theorem 6(4): `C_Horn5 ∘ C_Horn5` satisfies Theorem 4(2) (`S_i = 36/121 < 43/121`), lies in
`TCP_5^2`, is entanglement-breaking, and admits an explicit 35-term rational rank-one product PSD
decomposition over `ℚ`. -/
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
        ∑ t : Fin 35, ((w t * (u t i * u t k) * (v t j * v t l) : ℚ) : ℂ) := by
  intro G5 H5 K5
  have hH_norm : ∀ i k : Fin 5,
      ‖H5 i k‖ = if k = i then 43 / 121 else if k = i + 1 ∨ i = k + 1 then 18 / 121 else 0 := by
    intro i k
    dsimp [H5]
    rw [H5_apply]
    split_ifs <;> norm_num
  have hK_eq : K5 = H5 := K5_eq_H5
  have hrow_sum : ∀ i : Fin 5, coherenceRowSum H5 K5 i = 36 / 121 ∧ (G5 i i).re = 43 / 121 := by
    intro i
    refine ⟨?_, ?_⟩
    · simp only [coherenceRowSum, hK_eq, max_self, hH_norm]
      fin_cases i <;>
        simp [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five] <;> norm_num
    · dsimp [G5]; rw [A5_sq_apply, ite_eq_left rfl]; norm_num
  have hdiag : HasCommonDiag A_5 A_5 A_5 := ⟨fun _ => rfl, fun _ => rfl⟩
  have hppt : IsPPTChannel (docChoi A_5 A_5 A_5) := cHorn5_isPPTChannel.1
  have h_pair : ∀ i k : Fin 5, i ≠ k →
      max (‖H5 i k‖ ^ 2) (‖K5 i k‖ ^ 2) ≤ (G5 i k).re * (G5 k i).re := by
    intro i k hik
    rw [hK_eq, max_self, hH_norm]
    dsimp [G5]
    rw [A5_sq_apply i k, A5_sq_apply k i]
    fin_cases i <;> fin_cases k <;> simp at hik ⊢ <;> norm_num
  have h_l1 : ∀ i k : Fin 5, i ≠ k →
      0 < max ‖H5 i k‖ ‖K5 i k‖ →
      coherenceRowSum H5 K5 i * coherenceRowSum H5 K5 k ≤ (G5 i i).re * (G5 k k).re := by
    intro i k _ _
    rw [(hrow_sum i).1, (hrow_sum k).1, (hrow_sum i).2, (hrow_sum k).2]
    norm_num
  obtain ⟨h_tcp, h_eb⟩ := doc_compose_l1_coherence_eb hdiag hppt hdiag hppt h_pair h_l1
  -- Explicit 35-term rational rank-1 product witness via (Fin 5 × Bool) ⊕ (Fin 5 × Fin 5) ≃ Fin 35
  let eq10 : Fin 5 × Bool ≃ Fin 10 :=
    (Equiv.prodCongr (Equiv.refl (Fin 5)) finTwoEquiv.symm).trans finProdFinEquiv
  let eq25 : Fin 5 × Fin 5 ≃ Fin 25 := finProdFinEquiv
  let eq35 : (Fin 5 × Bool) ⊕ (Fin 5 × Fin 5) ≃ Fin 35 :=
    (Equiv.sumCongr eq10 eq25).trans finSumFinEquiv
  let resZ : Fin 5 → Fin 5 → ℤ := fun a b =>
    if b = a then 7 else if b = a + 1 ∨ a = b + 1 then 12 else 9
  let u5Z : Fin 5 × Bool → Fin 5 → ℤ := fun p k =>
    if k = p.1 then 1 else if k = p.1 + 1 then (if p.2 then 1 else -1) else 0
  let resQ : Fin 5 → Fin 5 → ℚ := fun a b => (resZ a b : ℚ) / 121
  let w_sum : (Fin 5 × Bool) ⊕ (Fin 5 × Fin 5) → ℚ := fun idx =>
    match idx with
    | Sum.inl _ => 9 / 121
    | Sum.inr (i0, j0) => resQ j0 i0
  let u_sum : (Fin 5 × Bool) ⊕ (Fin 5 × Fin 5) → Fin 5 → ℚ := fun idx k =>
    match idx with
    | Sum.inl p => (u5Z p k : ℚ)
    | Sum.inr (i0, _j0) => if k = i0 then 1 else 0
  let v_sum : (Fin 5 × Bool) ⊕ (Fin 5 × Fin 5) → Fin 5 → ℚ := fun idx k =>
    match idx with
    | Sum.inl p => (u5Z p k : ℚ)
    | Sum.inr (_i0, j0) => if k = j0 then 1 else 0
  have hw_nonneg : ∀ t : Fin 35, 0 ≤ w_sum (eq35.symm t) := by
    intro t
    rcases eq35.symm t with ⟨_, _⟩ | ⟨i0, j0⟩
    · dsimp [w_sum]; norm_num
    · dsimp [w_sum, resQ, resZ]; split_ifs <;> norm_num
  -- Prove the 35-term identity over ℤ (zero-gcd kernel decide), then divide by 121 in ℚ and cast to ℂ
  let target5Z : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℤ := fun i j k l =>
    if i = k ∧ j = l then
      (if i = j then 43 else if i = j + 1 ∨ j = i + 1 then 30 else 9)
    else if (i = j ∧ k = l ∧ (k = i + 1 ∨ i = k + 1)) ∨
        (i = l ∧ j = k ∧ (k = i + 1 ∨ i = k + 1)) then 18
    else 0
  have hZ_eq : ∀ i j k l : Fin 5,
      target5Z i j k l =
      (∑ p : Fin 5 × Bool, 9 * (u5Z p i * u5Z p k) * (u5Z p j * u5Z p l)) +
      (if i = k ∧ j = l then resZ j i else 0) := by
    decide
  let targetQ : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℚ := fun i j k l => (target5Z i j k l : ℚ) / 121
  have hQ_eq : ∀ i j k l : Fin 5,
      targetQ i j k l =
      (∑ p : Fin 5 × Bool, w_sum (Sum.inl p) * (u_sum (Sum.inl p) i * u_sum (Sum.inl p) k) *
        (v_sum (Sum.inl p) j * v_sum (Sum.inl p) l)) +
      (if i = k ∧ j = l then resQ j i else 0) := by
    intro i j k l
    dsimp [targetQ]
    have hZ := congr_arg (fun z : ℤ => (z : ℚ) / 121) (hZ_eq i j k l)
    rw [hZ, Int.cast_add, add_div]
    congr 1
    · rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp [w_sum, u_sum, v_sum]
      push_cast
      ring
    · split_ifs <;> simp [resQ]
  refine ⟨hrow_sum, h_tcp, h_eb,
    fun t => w_sum (eq35.symm t), fun t => u_sum (eq35.symm t), fun t => v_sum (eq35.symm t),
    hw_nonneg, fun i j k l => ?_⟩
  rw [← eq35.sum_comp]
  dsimp only
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
  -- Collapse the 25-term classical basis sum symbolically
  have h_basis_sum :
      (∑ p : Fin 5 × Fin 5,
        ((w_sum (Sum.inr p) * (u_sum (Sum.inr p) i * u_sum (Sum.inr p) k) *
          (v_sum (Sum.inr p) j * v_sum (Sum.inr p) l) : ℚ) : ℂ)) =
      (((if i = k ∧ j = l then resQ j i else 0) : ℚ) : ℂ) := by
    rw [Fintype.sum_prod_type]
    by_cases h_eq : i = k ∧ j = l
    · rcases h_eq with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [w_sum, u_sum, v_sum]
        · intro b _ hbj; simp [v_sum, Ne.symm hbj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro a _ hai
        exact Finset.sum_eq_zero fun b _ => by simp [u_sum, Ne.symm hai]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [ite_eq_right h_eq]
      push_cast
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hia : i = a
      · subst hia
        by_cases hki : k = i
        · subst hki
          by_cases hjb : j = b
          · subst hjb
            have hlj : l ≠ j := fun h => h_eq ⟨rfl, h.symm⟩
            simp [v_sum, hlj]
          · simp [v_sum, hjb]
        · simp [u_sum, hki]
      · simp [u_sum, hia]
  rw [h_basis_sum, ← Rat.cast_sum, ← Rat.cast_add, ← hQ_eq i j k l]
  change choiCompose (docChoi A_5 A_5 A_5) (docChoi A_5 A_5 A_5) (i, j) (k, l) = (targetQ i j k l : ℂ)
  rw [docChoi_compose hdiag hdiag, K5_eq_H5]
  simp only [docChoi, Matrix.of_apply, targetQ, target5Z]
  by_cases h1 : i = k ∧ j = l
  · rcases h1 with ⟨rfl, rfl⟩
    fin_cases i <;> fin_cases j <;> simp [A5_sq_apply]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : i = j ∧ k = l ∧ i ≠ k
    · rcases h2 with ⟨rfl, rfl, hik⟩
      fin_cases i <;> fin_cases k <;> simp [H5_apply] at hik ⊢
    · rw [ite_eq_right h2]
      by_cases h3 : i = l ∧ j = k ∧ i ≠ k
      · rcases h3 with ⟨hil, hjk, hik⟩
        rw [← hil, hjk]
        fin_cases i <;> fin_cases k <;> simp [H5_apply] at hik ⊢
      · rw [ite_eq_right h3]
        have hn_adj : ¬ ((i = j ∧ k = l ∧ (k = i + 1 ∨ i = k + 1)) ∨
            (i = l ∧ j = k ∧ (k = i + 1 ∨ i = k + 1))) := by
          rintro (⟨hij, hkl, hadj⟩ | ⟨hil, hjk, hadj⟩)
          · refine h2 ⟨hij, hkl, fun hik => ?_⟩
            subst hik
            fin_cases i <;> simp at hadj
          · refine h3 ⟨hil, hjk, fun hik => ?_⟩
            subst hik
            fin_cases i <;> simp at hadj
        rw [ite_eq_right hn_adj]
        norm_num

/-! ## Section 2: Theorem 7 — Explicit Rational `d = 4` Witness `C_4` Escaping `TCP_4^2` -/

/-- Positive semidefiniteness of `B_4` (`9 B_4 = 2 J_4 + E_{33}`). -/
private lemma B4_posSemidef : B_4.PosSemidef := by
  let ones : Fin 4 → ℂ := fun _ => 1
  let e3 : Fin 4 → ℂ := fun i => if i = 3 then 1 else 0
  have h1 : (Matrix.vecMulVec ones (star ones)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star ones
  have h2 : (Matrix.vecMulVec e3 (star e3)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star e3
  have hsum : ((2 / 9 : ℝ) • Matrix.vecMulVec ones (star ones) +
      (1 / 9 : ℝ) • Matrix.vecMulVec e3 (star e3)).PosSemidef :=
    (h1.smul (by norm_num)).add (h2.smul (by norm_num))
  have heq : B_4 = (2 / 9 : ℝ) • Matrix.vecMulVec ones (star ones) +
      (1 / 9 : ℝ) • Matrix.vecMulVec e3 (star e3) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [B_4, ones, e3, Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, Pi.star_apply, Complex.real_smul]; norm_num)
  rwa [heq]

/-- Theorem 7(1): `C_4 : ChoiMatrix 4` is a bistochastic PPT DOC channel fixed by output partial transpose. -/
theorem c4_isPPTChannel :
    IsPPTChannel C_4 ∧
    partialTranspose C_4 = C_4 ∧
    (∀ i : Fin 4, ∑ j : Fin 4, A_4 i j = 1) ∧
    (∀ j : Fin 4, ∑ i : Fin 4, A_4 i j = 1) := by
  have hdiag : HasCommonDiag A_4 B_4 B_4 := by
    constructor <;> intro i <;> (fin_cases i <;> simp [A_4, B_4])
  have hrow : ∀ i : Fin 4, ∑ j : Fin 4, A_4 i j = 1 := by
    intro i
    fin_cases i <;> simp [A_4, Fin.sum_univ_four] <;> norm_num
  have hcol : ∀ j : Fin 4, ∑ i : Fin 4, A_4 i j = 1 := by
    intro j
    fin_cases j <;> simp [A_4, Fin.sum_univ_four] <;> norm_num
  have h_nonneg : ∀ i j : Fin 4, 0 ≤ A_4 j i := by
    intro i j
    rw [RCLike.nonneg_iff]
    fin_cases i <;> fin_cases j <;> simp [A_4] <;> norm_num
  have h_pair : ∀ i k : Fin 4, i ≠ k → max (‖B_4 i k‖ ^ 2) (‖B_4 i k‖ ^ 2) ≤ (A_4 i k).re * (A_4 k i).re := by
    intro i k hik
    rw [max_self]
    fin_cases i <;> fin_cases k <;> simp [A_4, B_4] at hik ⊢ <;> norm_num
  have hppt : IsPPTChannel C_4 :=
    (docChoi_isPPTChannel_iff hdiag).mpr ⟨hcol, h_nonneg, B4_posSemidef, B4_posSemidef, h_pair⟩
  have hpt : partialTranspose C_4 = C_4 := docChoi_partialTranspose A_4 B_4 B_4
  exact ⟨hppt, hpt, hrow, hcol⟩

/-- Theorem 7(2): `¬ IsEntanglementBreaking C_4` (`C_4` is strictly bound-entangled), proved via
3-cycle Cauchy-Schwarz equality rigidity `2 |v_i w_{i+1}| = |v_{i+1} w_i|` forcing `6 / 9 ≤ 3 / 9`. -/
theorem c4_not_eb : ¬ IsEntanglementBreaking C_4 := by
  rintro ⟨r, P, Q, hPQ, hC⟩
  have h_factor : ∀ t : Fin r,
      ∃ (X Y : Matrix (Fin 4) (Fin 4) ℂ), P t = star X * X ∧ Q t = star Y * Y := by
    intro t
    obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hPQ t).1.nonneg
    obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hPQ t).2.nonneg
    exact ⟨X, Y, hX, hY⟩
  choose X Y hXY using h_factor
  let Idx := Fin r × Fin 4 × Fin 4
  let v : Idx → Fin 4 → ℝ := fun α i => ‖X α.1 α.2.1 i‖
  let w : Idx → Fin 4 → ℝ := fun α j => ‖Y α.1 α.2.2 j‖
  let u : Idx → Fin 4 → ℝ := fun α i => v α i * w α i
  -- Entrywise norm-square sums equal (A_4 j i).re
  have hA_sum : ∀ i j : Fin 4, (∑ α : Idx, v α i ^ 2 * w α j ^ 2) = (A_4 j i).re := by
    intro i j
    have h1 := congr_arg Complex.re (hC i j i j)
    have h_lhs : (C_4 (i, j) (i, j)).re = (A_4 j i).re := by simp [C_4, docChoi]
    rw [h_lhs, Complex.re_sum] at h1
    rw [h1]
    dsimp only [Idx]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_prod_type]
    obtain ⟨hPt, hQt⟩ := hXY t
    have hp : P t i i = ∑ m : Fin 4, ((‖X t m i‖ ^ 2 : ℝ) : ℂ) := by
      rw [hPt, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hc := Complex.mul_conj' (X t m i)
      rw [← Complex.star_def, mul_comm, ← Complex.ofReal_pow] at hc
      exact hc
    have hq : Q t j j = ∑ n : Fin 4, ((‖Y t n j‖ ^ 2 : ℝ) : ℂ) := by
      rw [hQt, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hc := Complex.mul_conj' (Y t n j)
      rw [← Complex.star_def, mul_comm, ← Complex.ofReal_pow] at hc
      exact hc
    rw [hp, hq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  -- Off-diagonal coherence magnitude lower-bounds ∑ α, u α i * u α k
  have hB_bound : ∀ i k : Fin 4, i ≠ k → ‖B_4 i k‖ ≤ ∑ α : Idx, u α i * u α k := by
    intro i k hik
    have h1 := hC i i k k
    have h_lhs : C_4 (i, i) (k, k) = B_4 i k := by simp [C_4, docChoi, hik]
    rw [h_lhs] at h1
    have h_expand : B_4 i k =
        ∑ α : Idx, (star (X α.1 α.2.1 i) * X α.1 α.2.1 k) *
          (star (Y α.1 α.2.2 i) * Y α.1 α.2.2 k) := by
      rw [h1]
      dsimp only [Idx]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_prod_type]
      obtain ⟨hPt, hQt⟩ := hXY t
      have hp : P t i k = ∑ m : Fin 4, star (X t m i) * X t m k := by
        rw [hPt, Matrix.star_eq_conjTranspose, Matrix.mul_apply]; rfl
      have hq : Q t i k = ∑ n : Fin 4, star (Y t n i) * Y t n k := by
        rw [hQt, Matrix.star_eq_conjTranspose, Matrix.mul_apply]; rfl
      rw [hp, hq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
    rw [h_expand]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun α _ => ?_)
    simp only [norm_mul, norm_star, u, v, w]
    ring_nf
    exact le_rfl
  -- Cyclic sum-of-squares rigidity lemma along (0, 1), (1, 2), (2, 0)
  have h_edge_rigid : ∀ (a b : Fin 4), a ≠ b →
      (A_4 b a).re = 1 / 9 → (A_4 a b).re = 4 / 9 → ‖B_4 a b‖ = 2 / 9 →
      ∀ α : Idx, 2 * (v α a * w α b) = v α b * w α a := by
    intro a b hab hba hab_val hB_val
    have h_sos_le : (∑ α : Idx, (2 * (v α a * w α b) - v α b * w α a) ^ 2) ≤ 0 := by
      have h_id : ∀ α : Idx,
          (2 * (v α a * w α b) - v α b * w α a) ^ 2 =
          4 * (v α a ^ 2 * w α b ^ 2) + v α b ^ 2 * w α a ^ 2 - 4 * (u α a * u α b) := by
        intro α; dsimp [u]; ring
      simp_rw [h_id, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hA_sum a b, hA_sum b a, hba, hab_val]
      have hb_ge := hB_bound a b hab
      rw [hB_val] at hb_ge
      linarith
    have h_sos_zero : (∑ α : Idx, (2 * (v α a * w α b) - v α b * w α a) ^ 2) = 0 :=
      le_antisymm h_sos_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h_sos_zero
    intro α
    have h0 := sq_eq_zero_iff.mp (hall α (Finset.mem_univ α))
    linarith
  have hr01 : ∀ α : Idx, 2 * (v α 0 * w α 1) = v α 1 * w α 0 :=
    h_edge_rigid 0 1 (by decide) (by simp [A_4]) (by simp [A_4]) (by simp [B_4])
  have hr12 : ∀ α : Idx, 2 * (v α 1 * w α 2) = v α 2 * w α 1 :=
    h_edge_rigid 1 2 (by decide) (by simp [A_4]) (by simp [A_4]) (by simp [B_4])
  have hr20 : ∀ α : Idx, 2 * (v α 2 * w α 0) = v α 0 * w α 2 :=
    h_edge_rigid 2 0 (by decide) (by simp [A_4]) (by simp [A_4]) (by simp [B_4])
  -- Product of the three equalities forces u α 0 * u α 1 * u α 2 = 0
  have h_prod_zero : ∀ α : Idx, u α 0 = 0 ∨ u α 1 = 0 ∨ u α 2 = 0 := by
    intro α
    have h8 : 8 * (u α 0 * u α 1 * u α 2) = u α 0 * u α 1 * u α 2 := by
      calc 8 * (u α 0 * u α 1 * u α 2)
        _ = (2 * (v α 0 * w α 1)) * (2 * (v α 1 * w α 2)) * (2 * (v α 2 * w α 0)) := by
            dsimp [u]; ring
        _ = (v α 1 * w α 0) * (v α 2 * w α 1) * (v α 0 * w α 2) := by
            rw [hr01 α, hr12 α, hr20 α]
        _ = u α 0 * u α 1 * u α 2 := by dsimp [u]; ring
    have h0 : u α 0 * u α 1 * u α 2 = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h01 | h2
    · rcases mul_eq_zero.mp h01 with h00 | h11
      · exact Or.inl h00
      · exact Or.inr (Or.inl h11)
    · exact Or.inr (Or.inr h2)
  -- Whenever one of three reals is 0, ab + bc + ca ≤ (1/2)(a^2 + b^2 + c^2)
  have h_elem : ∀ α : Idx,
      u α 0 * u α 1 + u α 1 * u α 2 + u α 2 * u α 0 ≤
      (1 / 2 : ℝ) * (u α 0 ^ 2 + u α 1 ^ 2 + u α 2 ^ 2) := by
    intro α
    rcases h_prod_zero α with h0 | h1 | h2
    · rw [h0]; nlinarith [sq_nonneg (u α 1 - u α 2)]
    · rw [h1]; nlinarith [sq_nonneg (u α 2 - u α 0)]
    · rw [h2]; nlinarith [sq_nonneg (u α 0 - u α 1)]
  have h_sum_le := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => h_elem α
  have h_lhs_ge : (6 / 9 : ℝ) ≤ ∑ α : Idx, (u α 0 * u α 1 + u α 1 * u α 2 + u α 2 * u α 0) := by
    simp_rw [Finset.sum_add_distrib]
    have hb01 := hB_bound 0 1 (by decide)
    have hb12 := hB_bound 1 2 (by decide)
    have hb20 := hB_bound 2 0 (by decide)
    have hv01 : ‖B_4 0 1‖ = 2 / 9 := by simp [B_4]
    have hv12 : ‖B_4 1 2‖ = 2 / 9 := by simp [B_4]
    have hv20 : ‖B_4 2 0‖ = 2 / 9 := by simp [B_4]
    linarith
  have h_rhs_eq :
      (∑ α : Idx, (1 / 2 : ℝ) * (u α 0 ^ 2 + u α 1 ^ 2 + u α 2 ^ 2)) = 3 / 9 := by
    rw [← Finset.mul_sum]
    simp_rw [Finset.sum_add_distrib, u, mul_pow]
    rw [hA_sum 0 0, hA_sum 1 1, hA_sum 2 2]
    have ha00 : (A_4 0 0).re = 2 / 9 := by simp [A_4]
    have ha11 : (A_4 1 1).re = 2 / 9 := by simp [A_4]
    have ha22 : (A_4 2 2).re = 2 / 9 := by simp [A_4]
    rw [ha00, ha11, ha22]
    norm_num
  linarith

/-- Helper: Rational entries of `81 (A_4 * A_4)`. -/
private def G4_num (i j : Fin 4) : ℚ :=
  match i.val, j.val with
  | 0, 0 => 16 | 0, 1 => 21 | 0, 2 => 24 | 0, 3 => 20
  | 1, 0 => 24 | 1, 1 => 16 | 1, 2 => 21 | 1, 3 => 20
  | 2, 0 => 21 | 2, 1 => 24 | 2, 2 => 16 | 2, 3 => 20
  | _, 0 => 20 | _, 1 => 20 | _, 2 => 20 | _, _ => 21

private lemma A4_sq_apply (i j : Fin 4) :
    (A_4 * A_4) i j = ((G4_num i j / 81 : ℚ) : ℂ) := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, A_4, G4_num, Fin.sum_univ_four] <;> norm_num

private lemma H4_apply (i j : Fin 4) :
    docComposeH A_4 B_4 B_4 A_4 B_4 B_4 i j =
    if i = j then ((G4_num i i / 81 : ℚ) : ℂ) else (8 / 81 : ℂ) := by
  rw [docComposeH]
  simp only [Matrix.of_apply, A4_sq_apply]
  fin_cases i <;> fin_cases j <;> simp [B_4, G4_num] <;> norm_num

private lemma K4_eq_H4 :
    docComposeK A_4 B_4 B_4 A_4 B_4 B_4 = docComposeH A_4 B_4 B_4 A_4 B_4 B_4 := by
  ext i j
  simp [docComposeK, docComposeH]

/-- Theorem 7(3): The composed DOC triple `(A_4^2, H_4, K_4)` of `C_4 ∘ C_4` escapes `TCP_4^2`
(`e^T M_env e = -1 / 3 < 0`), and violates both Márquez González (2026, Corollary 2) with exact
normalized correlation rank `rank R_4 = rank S_4 = 2` (`κ = 2`) and Nechita-Park (2025,
Proposition 6.2). -/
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
      ((A_4 1 1).re * (A_4 1 1).re / 3 + (A_4 1 0).re * (A_4 0 1).re) < ‖H4 0 1‖ ^ 2 := by
  intro G4 H4 K4 R4 S4 κ4
  have hK_eq : K4 = H4 := K4_eq_H4
  have hH_off : ∀ i j : Fin 4, i ≠ j → ‖H4 i j‖ = 8 / 81 := by
    intro i j hij
    dsimp [H4]; rw [H4_apply, ite_eq_right hij]
    have h : (8 / 81 : ℂ) = ((8 / 81 : ℝ) : ℂ) := by norm_num
    rw [h, Complex.norm_of_nonneg (by norm_num)]
  have h_env_entry : ∀ i j : Fin 4,
      envelopeMatrix G4 H4 K4 i j =
      if i = j then (G4_num i i : ℝ) / 81 else -8 / 81 := by
    intro i j
    simp only [envelopeMatrix, Matrix.of_apply, hK_eq, max_self]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl]
      dsimp [G4]; rw [A4_sq_apply]
      norm_num
    · rw [ite_eq_right hij, ite_eq_right hij, hH_off i j hij]
      ring
  have h_sum_env : (∑ i : Fin 4, ∑ j : Fin 4, envelopeMatrix G4 H4 K4 i j) = -1 / 3 := by
    simp only [h_env_entry, Fin.sum_univ_four]
    norm_num [G4_num]
  have h_not_psd : ¬ (envelopeMatrix G4 H4 K4).PosSemidef := by
    intro hpsd
    let ones : Fin 4 → ℝ := fun _ => 1
    have hq := hpsd.dotProduct_mulVec_nonneg ones
    have hq_eq : star ones ⬝ᵥ (envelopeMatrix G4 H4 K4 *ᵥ ones) =
        ∑ i : Fin 4, ∑ j : Fin 4, envelopeMatrix G4 H4 K4 i j := by
      simp [dotProduct, Matrix.mulVec, ones]
    rw [hq_eq, h_sum_env] at hq
    norm_num at hq
  have h_not_tcp2 : ¬ IsTCP2 G4 H4 K4 :=
    fun htcp => h_not_psd (tcp2_implies_envelope_psd_and_props htcp).2.2.2.2.2
  have hq4_pos : ∀ i : Fin 4, 0 < mgQ A_4 A_4 i := by
    intro i
    dsimp [mgQ]
    fin_cases i <;> simp [A_4]
  have hq4_mul : ∀ i j : Fin 4,
      mgQ A_4 A_4 i * mgQ A_4 A_4 j = 2 * (A_4 i i).re * (A_4 j j).re := by
    intro i j
    have hi : 0 ≤ (A_4 i i).re := by fin_cases i <;> simp [A_4] <;> norm_num
    have hj : 0 ≤ (A_4 j j).re := by fin_cases j <;> simp [A_4] <;> norm_num
    dsimp [mgQ]
    rw [← Real.sqrt_mul (by positivity)]
    have hsq : 2 * (A_4 i i).re * (A_4 i i).re * (2 * (A_4 j j).re * (A_4 j j).re) =
        (2 * (A_4 i i).re * (A_4 j j).re) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hR4_eq_S4 : R4 = S4 := by
    ext i j
    simp [R4, S4, mgCorrR, mgCorrS, mgSH, mgSK]
  have hR4_apply : ∀ i j : Fin 4,
      R4 i j = if i = 3 ∧ j = 3 then (1 : ℂ)
        else if i = 3 ∨ j = 3 then (2 / 3 : ℂ)
        else (1 : ℂ) := by
    intro i j
    dsimp only [R4, mgCorrR, Matrix.of_apply]
    rw [ite_eq_left ⟨ne_of_gt (hq4_pos i), ne_of_gt (hq4_pos j)⟩, hq4_mul i j]
    dsimp only [mgSH, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [A_4, B_4] <;> norm_num
  let U4 : Matrix (Fin 4) (Fin 2) ℂ :=
    Matrix.of fun i k =>
      if k = 0 then (if i = 3 then 0 else 1) else (if i = 3 then 1 else 0)
  let V4 : Matrix (Fin 2) (Fin 4) ℂ :=
    Matrix.of fun k j =>
      if k = 0 then (if j = 3 then (2 / 3 : ℂ) else 1)
      else (if j = 3 then 1 else (2 / 3 : ℂ))
  have hR4_fac : R4 = U4 * V4 := by
    ext i j
    rw [hR4_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [U4, V4]
  let WQ4 : Matrix (Fin 2) (Fin 4) ℂ :=
    Matrix.of fun k i =>
      if k = 0 then (if i = 0 then (9 / 5 : ℂ) else if i = 3 then (-6 / 5 : ℂ) else 0)
      else (if i = 0 then (-6 / 5 : ℂ) else if i = 3 then (9 / 5 : ℂ) else 0)
  let P4 : Matrix (Fin 4) (Fin 2) ℂ :=
    Matrix.of fun j k =>
      if k = 0 then (if j = 0 then 1 else 0) else (if j = 3 then 1 else 0)
  have hR4_sub_inv : WQ4 * (R4 * P4) = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext k l
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp_rw [Matrix.mul_apply, Fin.sum_univ_four, hR4_apply]
    fin_cases k <;> fin_cases l <;> simp [WQ4, P4] <;> norm_num
  have hR4_rank : R4.rank = 2 := by
    apply le_antisymm
    · calc R4.rank = (U4 * V4).rank := by rw [hR4_fac]
        _ ≤ U4.rank := Matrix.rank_mul_le_left U4 V4
        _ ≤ 2 := Matrix.rank_le_width U4
    · calc (2 : ℕ) = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
        _ = (1 : Matrix (Fin 2) (Fin 2) ℂ).rank := Matrix.rank_one.symm
        _ = (WQ4 * (R4 * P4)).rank := by rw [hR4_sub_inv]
        _ ≤ (R4 * P4).rank := Matrix.rank_mul_le_right WQ4 (R4 * P4)
        _ ≤ R4.rank := Matrix.rank_mul_le_left R4 P4
  have hS4_rank : S4.rank = 2 := by
    rw [← hR4_eq_S4]
    exact hR4_rank
  have hsqrt4 : Nat.sqrt 4 = 2 := by
    symm
    rw [Nat.eq_sqrt]
    omega
  have hκ4 : κ4 = 2 := by
    dsimp only [κ4, mgKappa]
    change min (Nat.sqrt 4) (max R4.rank S4.rank) = 2
    rw [hsqrt4, hR4_rank, hS4_rank]
    decide
  have hg33 : (G4 3 3).re = 7 / 27 := by dsimp [G4]; rw [A4_sq_apply]; norm_num [G4_num]
  have hg03 : (G4 0 3).re = 20 / 81 := by dsimp [G4]; rw [A4_sq_apply]; norm_num [G4_num]
  have ha00 : (A_4 0 0).re = 2 / 9 := by simp [A_4]
  have ha11 : (A_4 1 1).re = 2 / 9 := by simp [A_4]
  have ha33 : (A_4 3 3).re = 3 / 9 := by simp [A_4]
  have ha01 : (A_4 0 1).re = 4 / 9 := by simp [A_4]
  have ha10 : (A_4 1 0).re = 1 / 9 := by simp [A_4]
  have hh01 : ‖H4 0 1‖ ^ 2 = 64 / 6561 := by
    rw [hH_off 0 1 (by decide)]; norm_num
  refine ⟨h_sum_env, h_not_psd, h_not_tcp2, hq4_pos, hR4_eq_S4, hR4_rank, hS4_rank, hκ4,
    hg33, ?_, ?_, hg03, ?_, ?_, ?_, hh01, ?_⟩
  · rw [hκ4, ha33]; norm_num
  · rw [hg33, hκ4, ha33]; norm_num
  · rw [hκ4, ha00, ha33]; norm_num
  · rw [hg03, hκ4, ha00, ha33]; norm_num
  · rw [ha00, ha11, ha01, ha10]; norm_num
  · rw [ha00, ha11, ha01, ha10, hh01]; norm_num

/-- Theorem 7(4): Despite escaping `TCP_4^2`, `choiCompose C_4 C_4` is entanglement-breaking and
admits an explicit 24-term rational rank-one product PSD decomposition over `ℚ`, proved directly
from that 24-term certificate with the same core-plus-residual structure (8 sign-twirled
all-ones core terms + 16 computational-basis residual terms). -/
theorem c4_sq_eb_24_terms :
    IsEntanglementBreaking (choiCompose C_4 C_4) ∧
    ∃ (w : Fin 24 → ℚ) (u v : Fin 24 → Fin 4 → ℚ),
      (∀ t : Fin 24, 0 ≤ w t) ∧
      ∀ i j k l : Fin 4,
        choiCompose C_4 C_4 (i, j) (k, l) =
        ∑ t : Fin 24, ((w t * (u t i * u t k) * (v t j * v t l) : ℚ) : ℂ) := by
  let eq2 : Bool ≃ Fin 2 := finTwoEquiv.symm
  let eq8 : (Bool × Bool) × Bool ≃ Fin 8 :=
    (Equiv.prodCongr ((Equiv.prodCongr eq2 eq2).trans finProdFinEquiv) eq2).trans finProdFinEquiv
  let eq16 : Fin 4 × Fin 4 ≃ Fin 16 := finProdFinEquiv
  let eq24 : ((Bool × Bool) × Bool) ⊕ (Fin 4 × Fin 4) ≃ Fin 24 :=
    (Equiv.sumCongr eq8 eq16).trans finSumFinEquiv
  let G4_int (a b : Fin 4) : ℤ :=
    match a.val, b.val with
    | 0, 0 => 16 | 0, 1 => 21 | 0, 2 => 24 | 0, 3 => 20
    | 1, 0 => 24 | 1, 1 => 16 | 1, 2 => 21 | 1, 3 => 20
    | 2, 0 => 21 | 2, 1 => 24 | 2, 2 => 16 | 2, 3 => 20
    | _, 0 => 20 | _, 1 => 20 | _, 2 => 20 | _, _ => 21
  let signVecZ : (Bool × Bool) × Bool → Fin 4 → ℤ := fun b k =>
    match k.val with
    | 0 => 1
    | 1 => if b.1.1 then 1 else -1
    | 2 => if b.1.2 then 1 else -1
    | _ => if b.2 then 1 else -1
  let L4Q : Fin 4 → Fin 4 → ℚ := fun a b => ((G4_int a b - 8 : ℤ) : ℚ) / 81
  let w_sum : ((Bool × Bool) × Bool) ⊕ (Fin 4 × Fin 4) → ℚ := fun idx =>
    match idx with
    | Sum.inl _ => 1 / 81
    | Sum.inr (i0, j0) => L4Q j0 i0
  let u_sum : ((Bool × Bool) × Bool) ⊕ (Fin 4 × Fin 4) → Fin 4 → ℚ := fun idx k =>
    match idx with
    | Sum.inl b => (signVecZ b k : ℚ)
    | Sum.inr (i0, _j0) => if k = i0 then 1 else 0
  let v_sum : ((Bool × Bool) × Bool) ⊕ (Fin 4 × Fin 4) → Fin 4 → ℚ := fun idx k =>
    match idx with
    | Sum.inl b => (signVecZ b k : ℚ)
    | Sum.inr (_i0, j0) => if k = j0 then 1 else 0
  have hw_nonneg : ∀ t : Fin 24, 0 ≤ w_sum (eq24.symm t) := by
    intro t
    rcases eq24.symm t with _ | ⟨i0, j0⟩
    · dsimp [w_sum]; norm_num
    · dsimp [w_sum, L4Q, G4_int]
      fin_cases i0 <;> fin_cases j0 <;> norm_num
  let target4Z : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℤ := fun i j k l =>
    if i = k ∧ j = l then G4_int j i
    else if (i = j ∧ k = l ∧ i ≠ k) ∨ (i = l ∧ j = k ∧ i ≠ k) then 8
    else 0
  have hZ4_eq : ∀ i j k l : Fin 4,
      target4Z i j k l =
      (∑ b : (Bool × Bool) × Bool, (signVecZ b i * signVecZ b k) * (signVecZ b j * signVecZ b l)) +
      (if i = k ∧ j = l then G4_int j i - 8 else 0) := by
    decide
  let target4Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℚ := fun i j k l => (target4Z i j k l : ℚ) / 81
  have hQ_eq : ∀ i j k l : Fin 4,
      target4Q i j k l =
      (∑ b : (Bool × Bool) × Bool, w_sum (Sum.inl b) * (u_sum (Sum.inl b) i * u_sum (Sum.inl b) k) *
        (v_sum (Sum.inl b) j * v_sum (Sum.inl b) l)) +
      (if i = k ∧ j = l then L4Q j i else 0) := by
    intro i j k l
    dsimp [target4Q]
    have hZ := congr_arg (fun z : ℤ => (z : ℚ) / 81) (hZ4_eq i j k l)
    rw [hZ, Int.cast_add, add_div]
    congr 1
    · rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp [w_sum, u_sum, v_sum]
      push_cast
      ring
    · split_ifs <;> simp [L4Q]
  have h_decomp : ∀ i j k l : Fin 4,
      choiCompose C_4 C_4 (i, j) (k, l) =
      ∑ t : Fin 24, ((w_sum (eq24.symm t) * (u_sum (eq24.symm t) i * u_sum (eq24.symm t) k) *
        (v_sum (eq24.symm t) j * v_sum (eq24.symm t) l) : ℚ) : ℂ) := by
    intro i j k l
    rw [← eq24.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
    have h_basis_sum :
        (∑ p : Fin 4 × Fin 4,
          ((w_sum (Sum.inr p) * (u_sum (Sum.inr p) i * u_sum (Sum.inr p) k) *
            (v_sum (Sum.inr p) j * v_sum (Sum.inr p) l) : ℚ) : ℂ)) =
        (((if i = k ∧ j = l then L4Q j i else 0) : ℚ) : ℂ) := by
      rw [Fintype.sum_prod_type]
      by_cases h_eq : i = k ∧ j = l
      · rcases h_eq with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp [w_sum, u_sum, v_sum]
          · intro b _ hbj; simp [v_sum, Ne.symm hbj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro a _ hai
          exact Finset.sum_eq_zero fun b _ => by simp [u_sum, Ne.symm hai]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · rw [ite_eq_right h_eq]
        push_cast
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases hia : i = a
        · subst hia
          by_cases hki : k = i
          · subst hki
            by_cases hjb : j = b
            · subst hjb
              have hlj : l ≠ j := fun h => h_eq ⟨rfl, h.symm⟩
              simp [v_sum, hlj]
            · simp [v_sum, hjb]
          · simp [u_sum, hki]
        · simp [u_sum, hia]
    rw [h_basis_sum, ← Rat.cast_sum, ← Rat.cast_add, ← hQ_eq i j k l]
    have hdiag : HasCommonDiag A_4 B_4 B_4 := by
      constructor <;> intro a <;> (fin_cases a <;> simp [A_4, B_4])
    change choiCompose (docChoi A_4 B_4 B_4) (docChoi A_4 B_4 B_4) (i, j) (k, l) = (target4Q i j k l : ℂ)
    rw [docChoi_compose hdiag hdiag, K4_eq_H4]
    simp only [docChoi, Matrix.of_apply, target4Q, target4Z]
    by_cases h1 : i = k ∧ j = l
    · rcases h1 with ⟨rfl, rfl⟩
      fin_cases i <;> fin_cases j <;> simp [A4_sq_apply, G4_num, G4_int]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : i = j ∧ k = l ∧ i ≠ k
      · rcases h2 with ⟨rfl, rfl, hik⟩
        rw [ite_eq_left ⟨rfl, rfl, hik⟩, ite_eq_left (Or.inl ⟨rfl, rfl, hik⟩)]
        rw [H4_apply, ite_eq_right hik]
        norm_num
      · rw [ite_eq_right h2]
        by_cases h3 : i = l ∧ j = k ∧ i ≠ k
        · rcases h3 with ⟨hil, hjk, hik⟩
          rw [ite_eq_left ⟨hil, hjk, hik⟩, ite_eq_left (Or.inr ⟨hil, hjk, hik⟩)]
          rw [H4_apply, ite_eq_right hik]
          norm_num
        · rw [ite_eq_right h3, ite_eq_right (fun h => h.elim h2 h3)]
          norm_num
  have h_eb : IsEntanglementBreaking (choiCompose C_4 C_4) := by
    let P : Fin 24 → Matrix (Fin 4) (Fin 4) ℂ := fun t =>
      ((w_sum (eq24.symm t) : ℝ) •
        Matrix.vecMulVec (fun k => ((u_sum (eq24.symm t) k : ℚ) : ℂ))
          (star fun k => ((u_sum (eq24.symm t) k : ℚ) : ℂ)))
    let Q : Fin 24 → Matrix (Fin 4) (Fin 4) ℂ := fun t =>
      Matrix.vecMulVec (fun k => ((v_sum (eq24.symm t) k : ℚ) : ℂ))
        (star fun k => ((v_sum (eq24.symm t) k : ℚ) : ℂ))
    refine ⟨24, P, Q, fun t => ?_, fun i j k l => ?_⟩
    · refine ⟨(Matrix.posSemidef_vecMulVec_self_star _).smul ?_,
        Matrix.posSemidef_vecMulVec_self_star _⟩
      exact_mod_cast hw_nonneg t
    · rw [h_decomp i j k l]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [P, Q, Matrix.vecMulVec_apply, Pi.star_apply, star_ratCast, Complex.real_smul,
        Matrix.smul_apply]
      push_cast
      ring
  exact ⟨h_eb,
    fun t => w_sum (eq24.symm t), fun t => u_sum (eq24.symm t), fun t => v_sum (eq24.symm t),
    hw_nonneg, h_decomp⟩

end DOCQuantumChannels
