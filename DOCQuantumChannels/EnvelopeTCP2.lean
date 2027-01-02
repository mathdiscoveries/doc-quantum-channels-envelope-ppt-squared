/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DOCQuantumChannels.DOCEmbedding
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorems 3, 4, and 5: Envelope Comparison Matrices, `TCP_d^2`, and Hybrid DOC Separability

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Establishes:
- **`zMatrix_psd_pos_scaling`:** Constructive Schur-complement induction on `d` proving that
  every real positive semidefinite `Z`-matrix `M` admits a strictly positive vector `u > 0`
  with `M u ≥ 0` entrywise (avoiding Perron-Frobenius spectral theory).
- **Theorem 3 (`tcp2_iff_envelope_psd`, `envelope_psd_iff_pos_scaling`,
  `pos_scaling_iff_weighted_split`, `tcp2_four_way_equiv`, `tcp2_implies_docChoi_eb`):**
  Exact 4-way equivalence characterizing `IsTCP2 A B C` (for common-diagonal triples with `A ≥ 0`
  entrywise and Hermitian `B, C`) via off-diagonal pairwise norm bounds together with any one of:
  `envelopeMatrix A B C` positive semidefinite, `envelopeMatrix A B C *ᵥ u ≥ 0` for some `u > 0`,
  or an allocation `W` meeting all four conditions in `pos_scaling_iff_weighted_split`.
  Every `IsTCP2` triple has an entanglement-breaking `docChoi A B C`, by explicit synthesis.
- **Theorem 4 (`doc_compose_tcp2_iff_envelope_psd`, `doc_compose_l1_coherence_eb`,
  `nechita_park_implies_envelope_psd`):** For two PPT DOC channels each given by a
  common-diagonal triple, the composed pairwise bounds and envelope PSD together
  characterize `TCP_d^2` membership. Under those bounds, the active-edge `ℓ_1` test
  or, for `d ≥ 2`, the Nechita–Park uniform split (2025, Proposition 6.2) implies
  membership and entanglement breaking. The Horn square in `WitnessesDim5Dim4`
  fails the split (C37) but lies in `TCP_5^2` (C38), so its envelope is PSD by C21.
- **Theorem 5 (`doc_core_plus_envelope_eb`):** Hybrid Core-Plus-Envelope Separability Theorem.
-/

@[expose] public section

namespace DOCQuantumChannels

open Matrix
open scoped BigOperators ComplexOrder

/-! ## Section 1: Elementary Real Cauchy-Schwarz and Algebraic Complex Phase Lemmas -/

/-- Elementary real Cauchy-Schwarz inequality over any `Finset`. -/
private lemma real_cauchy_schwarz_finset {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) := by
  have h_nonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h_expand :
      (∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2) =
      2 * ((∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) - (∑ i ∈ s, f i * g i) ^ 2) := by
    have h1 :
        (∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2) =
        (∑ i ∈ s, ∑ j ∈ s, f i ^ 2 * g j ^ 2) +
        (∑ i ∈ s, ∑ j ∈ s, f j ^ 2 * g i ^ 2) -
        2 * (∑ i ∈ s, ∑ j ∈ s, (f i * g i) * (f j * g j)) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : (∑ i ∈ s, ∑ j ∈ s, f i ^ 2 * g j ^ 2) = (∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have h3 : (∑ i ∈ s, ∑ j ∈ s, f j ^ 2 * g i ^ 2) = (∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) := by
      rw [Finset.sum_comm]
      exact h2
    have h4 :
        (∑ i ∈ s, ∑ j ∈ s, (f i * g i) * (f j * g j)) = (∑ i ∈ s, f i * g i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [h1, h2, h3, h4]
    ring
  linarith

/-- Every complex number `u` of modulus one has an explicit square root `z` of modulus one
(`‖z‖ = 1` and `z ^ 2 = u`), given here by a formula using real square roots. -/
private lemma exists_unit_sq_eq (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ 2 = u := by
  have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h1 : Complex.normSq u = 1 := by
      rw [Complex.normSq_eq_norm_sq, hu]
      norm_num
    rw [Complex.normSq_apply] at h1
    nlinarith
  by_cases hx : 0 ≤ u.re
  · let a : ℝ := Real.sqrt ((1 + u.re) / 2)
    let b : ℝ := u.im / (2 * a)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have ha_sq : a ^ 2 = (1 + u.re) / 2 := Real.sq_sqrt (by linarith)
    have hb_sq : b ^ 2 = (1 - u.re) / 2 := by
      dsimp [b]
      rw [div_pow, mul_pow, ha_sq]
      have him_sq : u.im ^ 2 = 1 - u.re ^ 2 := by linarith
      rw [him_sq]
      have hden : (1 + u.re) ≠ 0 := by linarith
      field_simp
      ring
    let z : ℂ := ⟨a, b⟩
    refine ⟨z, ?_, ?_⟩
    · have hnsq : ‖z‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        dsimp [z]
        nlinarith [ha_sq, hb_sq]
      nlinarith [norm_nonneg z]
    · apply Complex.ext
      · simp only [sq, Complex.mul_re, z]
        linarith [ha_sq, hb_sq]
      · simp only [sq, Complex.mul_im, z, b]
        field_simp [ha_ne]
        ring
  · push Not at hx
    let b : ℝ := Real.sqrt ((1 - u.re) / 2)
    let a : ℝ := u.im / (2 * b)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
    have hb_ne : b ≠ 0 := ne_of_gt hb_pos
    have hb_sq : b ^ 2 = (1 - u.re) / 2 := Real.sq_sqrt (by linarith)
    have ha_sq : a ^ 2 = (1 + u.re) / 2 := by
      dsimp [a]
      rw [div_pow, mul_pow, hb_sq]
      have him_sq : u.im ^ 2 = 1 - u.re ^ 2 := by linarith
      rw [him_sq]
      have hden : (1 - u.re) ≠ 0 := by linarith
      field_simp
      ring
    let z : ℂ := ⟨a, b⟩
    refine ⟨z, ?_, ?_⟩
    · have hnsq : ‖z‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        dsimp [z]
        nlinarith [ha_sq, hb_sq]
      nlinarith [norm_nonneg z]
    · apply Complex.ext
      · simp only [sq, Complex.mul_re, z]
        linarith [ha_sq, hb_sq]
      · simp only [sq, Complex.mul_im, z, a]
        field_simp [hb_ne]
        ring

/-- Every complex number `z` in the closed unit disk (`‖z‖ ≤ 1`) is the midpoint of two unit
complex numbers `u1, u2` (`‖u1‖ = ‖u2‖ = 1`). -/
private lemma exists_unit_avg_eq (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ u1 u2 : ℂ, ‖u1‖ = 1 ∧ ‖u2‖ = 1 ∧ (1 / 2 : ℂ) * (u1 + u2) = z := by
  by_cases hz0 : z = 0
  · subst hz0
    refine ⟨1, -1, norm_one, by simp, by ring⟩
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hnorm_pos
    have hsq_le : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    let t : ℝ := Real.sqrt ((1 - ‖z‖ ^ 2) / ‖z‖ ^ 2)
    have ht_sq : t ^ 2 = (1 - ‖z‖ ^ 2) / ‖z‖ ^ 2 :=
      Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hsq_pos))
    let u1 : ℂ := z * (1 + Complex.I * (t : ℂ))
    let u2 : ℂ := z * (1 - Complex.I * (t : ℂ))
    have h_factor_norm : ∀ s : ℝ, s ^ 2 = t ^ 2 → ‖(1 : ℂ) + Complex.I * (s : ℂ)‖ ^ 2 = 1 / ‖z‖ ^ 2 := by
      intro s hs
      rw [← Complex.normSq_eq_norm_sq]
      have hre : ((1 : ℂ) + Complex.I * (s : ℂ)).re = 1 := by simp
      have him : ((1 : ℂ) + Complex.I * (s : ℂ)).im = s := by simp
      rw [Complex.normSq_apply, hre, him]
      have hs2 : s * s = t ^ 2 := by nlinarith
      rw [one_mul, hs2, ht_sq]
      field_simp [ne_of_gt hsq_pos]
      ring
    refine ⟨u1, u2, ?_, ?_, by dsimp [u1, u2]; ring⟩
    · have h1 : ‖u1‖ ^ 2 = 1 := by
        dsimp [u1]
        rw [norm_mul, mul_pow, h_factor_norm t rfl]
        field_simp [ne_of_gt hsq_pos]
      nlinarith [norm_nonneg u1]
    · have h2 : ‖u2‖ ^ 2 = 1 := by
        have hu2_eq : u2 = z * (1 + Complex.I * ((-t : ℝ) : ℂ)) := by
          dsimp [u2]; push_cast; ring
        rw [hu2_eq, norm_mul, mul_pow, h_factor_norm (-t) (by ring)]
        field_simp [ne_of_gt hsq_pos]
      nlinarith [norm_nonneg u2]

/-- Simultaneous unit-phase factorization: for any unit `uh, uk ∈ ℂ`, there exist unit `α, β ∈ ℂ`
such that `α * β = uh` and `α * star β = uk`. -/
private lemma exists_unit_phase_pair (uh uk : ℂ) (huh : ‖uh‖ = 1) (huk : ‖uk‖ = 1) :
    ∃ α β : ℂ, ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ α * β = uh ∧ α * star β = uk := by
  have hprod : ‖uh * uk‖ = 1 := by rw [norm_mul, huh, huk, mul_one]
  obtain ⟨α, hα_norm, hα_sq⟩ := exists_unit_sq_eq (uh * uk) hprod
  let β : ℂ := star α * uh
  have hα_conj : α * star α = 1 := by
    have h := Complex.mul_conj' α
    rw [← Complex.star_def] at h
    rw [h, hα_norm]
    norm_num
  have huh_conj : uh * star uh = 1 := by
    have h := Complex.mul_conj' uh
    rw [← Complex.star_def] at h
    rw [h, huh]
    norm_num
  refine ⟨α, β, hα_norm, ?_, ?_, ?_⟩
  · change ‖star α * uh‖ = 1
    rw [norm_mul, norm_star, hα_norm, huh, mul_one]
  · change α * (star α * uh) = uh
    calc α * (star α * uh) = (α * star α) * uh := by ring
      _ = 1 * uh := by rw [hα_conj]
      _ = uh := one_mul uh
  · change α * star (star α * uh) = uk
    rw [star_mul', star_star]
    calc α * (α * star uh) = α ^ 2 * star uh := by ring
      _ = (uh * uk) * star uh := by rw [hα_sq]
      _ = (uh * star uh) * uk := by ring
      _ = 1 * uk := by rw [huh_conj]
      _ = uk := one_mul uk

/-! ## Section 2: Constructive Schur-Complement Scaling for PSD `Z`-Matrices -/

/-- Constructive Schur-complement induction on `d`: every real positive semidefinite `Z`-matrix
(`M_{ij} ≤ 0` for all `i ≠ j`) admits a strictly positive vector `u > 0` with `M u ≥ 0` entrywise. -/
theorem zMatrix_psd_pos_scaling (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.PosSemidef) (hZ : ∀ i j : Fin d, i ≠ j → M i j ≤ 0) :
    ∃ u : Fin d → ℝ, (∀ i : Fin d, 0 < u i) ∧ (∀ i : Fin d, 0 ≤ (M *ᵥ u) i) := by
  induction d with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    have hsymm : ∀ i j : Fin (n + 1), M j i = M i j := by
      intro i j
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM.isHermitian i) j
    have ha0_nonneg : 0 ≤ M 0 0 := hM.diag_nonneg (i := 0)
    by_cases ha0 : M 0 0 = 0
    · -- Zero-pivot case: off-diagonal row/col 0 must vanish identically
      have hrow0 : ∀ j : Fin n, M 0 j.succ = 0 := by
        intro j
        have hle : M 0 j.succ ≤ 0 := hZ 0 j.succ (Fin.succ_ne_zero j).symm
        by_contra hne
        let c : ℝ := M 0 j.succ
        have hc_neg : c < 0 := lt_of_le_of_ne hle hne
        let t : ℝ := (M j.succ j.succ + 1) / (-2 * c)
        let x : Fin (n + 1) → ℝ := fun k =>
          if k = 0 then t else if k = j.succ then 1 else 0
        have hquad_nonneg : 0 ≤ star x ⬝ᵥ (M *ᵥ x) := hM.dotProduct_mulVec_nonneg x
        have hquad_val : star x ⬝ᵥ (M *ᵥ x) = 2 * t * c + M j.succ j.succ := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
          rw [Fin.sum_univ_succ]
          have hx0 : x 0 = t := by simp [x]
          have hxj : ∀ k : Fin n, x k.succ = if k = j then 1 else 0 := by
            intro k
            simp only [x, Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
          rw [hx0]
          simp_rw [Fin.sum_univ_succ, hx0, hxj]
          have hsum1 : (∑ k : Fin n, M 0 k.succ * (if k = j then (1 : ℝ) else 0)) = M 0 j.succ := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hk; simp [hk]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          have hsum2 :
              (∑ i : Fin n, (if i = j then (1 : ℝ) else 0) *
                (M i.succ 0 * t + ∑ k : Fin n, M i.succ k.succ * (if k = j then (1 : ℝ) else 0))) =
              M j.succ 0 * t + M j.succ j.succ := by
            rw [Finset.sum_eq_single j]
            · simp only [↓reduceIte, one_mul]
              congr 1
              rw [Finset.sum_eq_single j]
              · simp
              · intro k _ hk; simp [hk]
              · intro hj; exact absurd (Finset.mem_univ j) hj
            · intro i _ hi; simp [hi]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          rw [hsum1, hsum2, ha0, hsymm 0 j.succ]
          dsimp [c]
          ring
        have hcalc : 2 * t * c + M j.succ j.succ = -1 := by
          dsimp [t]
          field_simp [ne_of_lt hc_neg]
          ring
        linarith
      let M' : Matrix (Fin n) (Fin n) ℝ := M.submatrix Fin.succ Fin.succ
      have hM'_psd : M'.PosSemidef := hM.submatrix Fin.succ
      have hM'_Z : ∀ i j : Fin n, i ≠ j → M' i j ≤ 0 :=
        fun i j hij => hZ i.succ j.succ (Fin.succ_injective n |>.ne hij)
      obtain ⟨u', hu'_pos, hu'_nonneg⟩ := ih M' hM'_psd hM'_Z
      let u : Fin (n + 1) → ℝ := Fin.cons 1 u'
      refine ⟨u, ?_, ?_⟩
      · refine Fin.cases (by simp [u]) (fun i => hu'_pos i)
      · refine Fin.cases ?_ (fun i => ?_)
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, u, Fin.cons_zero, Fin.cons_succ,
            ha0, hrow0, zero_mul, Finset.sum_const_zero, add_zero, le_refl]
        · have hm0 : M i.succ 0 = 0 := by rw [hsymm 0 i.succ, hrow0 i]
          have heq : (M *ᵥ u) i.succ = (M' *ᵥ u') i := by
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, u, M', hm0]
          rw [heq]
          exact hu'_nonneg i
    · -- Positive-pivot case: Schur complement on indices 1..n
      have ha0_pos : 0 < M 0 0 := lt_of_le_of_ne ha0_nonneg (Ne.symm ha0)
      let M' : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun i j => M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0
      have hM'_herm : M'.IsHermitian := by
        ext i j
        simp only [M', Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
        rw [hsymm i.succ j.succ, hsymm 0 j.succ, hsymm i.succ 0]
        ring
      have hM'_psd : M'.PosSemidef := by
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM'_herm fun y => ?_
        let s_y : ℝ := ∑ j : Fin n, M 0 j.succ * y j
        let x0 : ℝ := -s_y / M 0 0
        let x : Fin (n + 1) → ℝ := Fin.cons x0 y
        have hquad : 0 ≤ star x ⬝ᵥ (M *ᵥ x) := hM.dotProduct_mulVec_nonneg x
        have hrel : star x ⬝ᵥ (M *ᵥ x) = star y ⬝ᵥ (M' *ᵥ y) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
          rw [Fin.sum_univ_succ]
          simp_rw [Fin.sum_univ_succ, x, Fin.cons_zero, Fin.cons_succ]
          have hfirst : M 0 0 * x0 + (∑ j : Fin n, M 0 j.succ * y j) = 0 := by
            dsimp [x0, s_y]
            field_simp [ha0]
            ring
          rw [hfirst, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          simp only [M', Matrix.of_apply]
          dsimp [x0, s_y]
          have h_lhs :
              (∑ j : Fin n, -(M i.succ 0 * M 0 j.succ / M 0 0) * y j) =
              M i.succ 0 * (-(∑ j : Fin n, M 0 j.succ * y j) / M 0 0) := by
            simp_rw [div_eq_mul_inv]
            trans (∑ j : Fin n, (-(M i.succ 0 * (M 0 0)⁻¹)) * (M 0 j.succ * y j))
            · exact Finset.sum_congr rfl fun j _ => by ring
            · rw [← Finset.mul_sum]; ring
          rw [← h_lhs, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        linarith
      have hM'_Z : ∀ i j : Fin n, i ≠ j → M' i j ≤ 0 := by
        intro i j hij
        simp only [M', Matrix.of_apply]
        have h1 : M i.succ j.succ ≤ 0 := hZ i.succ j.succ (Fin.succ_injective n |>.ne hij)
        have h2 : M i.succ 0 ≤ 0 := hZ i.succ 0 (Fin.succ_ne_zero i)
        have h3 : M 0 j.succ ≤ 0 := hZ 0 j.succ (Fin.succ_ne_zero j).symm
        have hprod_nonneg : 0 ≤ M i.succ 0 * M 0 j.succ / M 0 0 :=
          div_nonneg (mul_nonneg_of_nonpos_of_nonpos h2 h3) (le_of_lt ha0_pos)
        linarith
      obtain ⟨u', hu'_pos, hu'_nonneg⟩ := ih M' hM'_psd hM'_Z
      let s : ℝ := ∑ j : Fin n, (-M 0 j.succ) * u' j
      have hs_nonneg : 0 ≤ s := by
        refine Finset.sum_nonneg fun j _ => ?_
        have hle : M 0 j.succ ≤ 0 := hZ 0 j.succ (Fin.succ_ne_zero j).symm
        exact mul_nonneg (by linarith) (le_of_lt (hu'_pos j))
      by_cases hs0 : s = 0
      · have hrow0 : ∀ j : Fin n, M 0 j.succ = 0 := by
          have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
            mul_nonneg (by linarith [hZ 0 j.succ (Fin.succ_ne_zero j).symm])
              (le_of_lt (hu'_pos j))).mp hs0
          intro j
          have hj := hall j (Finset.mem_univ j)
          rcases mul_eq_zero.mp hj with h_m | h_u
          · linarith
          · linarith [hu'_pos j]
        let u : Fin (n + 1) → ℝ := Fin.cons 1 u'
        refine ⟨u, Fin.cases (by simp [u]) (fun i => hu'_pos i), ?_⟩
        refine Fin.cases ?_ (fun i => ?_)
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, u, hrow0, le_of_lt ha0_pos]
        · have hm0 : M i.succ 0 = 0 := by rw [hsymm 0 i.succ, hrow0 i]
          have heq : (M *ᵥ u) i.succ = (M' *ᵥ u') i := by
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, u, M', hm0, hrow0]
          rw [heq]
          exact hu'_nonneg i
      · have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs0)
        let u0 : ℝ := s / M 0 0
        have hu0_pos : 0 < u0 := div_pos hs_pos ha0_pos
        let u : Fin (n + 1) → ℝ := Fin.cons u0 u'
        refine ⟨u, Fin.cases hu0_pos (fun i => hu'_pos i), ?_⟩
        refine Fin.cases ?_ (fun i => ?_)
        · have heq0 : (M *ᵥ u) 0 = 0 := by
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, u, Fin.cons_zero, Fin.cons_succ]
            dsimp [u0, s]
            have hsum_neg :
                (∑ j : Fin n, M 0 j.succ * u' j) = -(∑ j : Fin n, -M 0 j.succ * u' j) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
            rw [hsum_neg]
            field_simp [ha0]
            ring
          linarith
        · have heq_i : (M *ᵥ u) i.succ = (M' *ᵥ u') i := by
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, u, Fin.cons_zero,
              Fin.cons_succ, M', Matrix.of_apply]
            dsimp [u0, s]
            have h_expand :
                M i.succ 0 * ((∑ j : Fin n, -M 0 j.succ * u' j) / M 0 0) =
                ∑ j : Fin n, -(M i.succ 0 * M 0 j.succ / M 0 0) * u' j := by
              symm
              simp_rw [div_eq_mul_inv]
              trans (∑ j : Fin n, (M i.succ 0 * (M 0 0)⁻¹) * (-M 0 j.succ * u' j))
              · exact Finset.sum_congr rfl fun j _ => by ring
              · rw [← Finset.mul_sum]; ring
            rw [h_expand, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [heq_i]
          exact hu'_nonneg i

/-! ## Section 3: Constructive 2-Sparse Pair Synthesis and Choi Sign-Twirling -/

/-- Single-edge 2-sparse vector synthesis: given nonnegative weights `w1, w2, g1, g2` and complex
coherences `b, c` satisfying `max (‖b‖^2, ‖c‖^2) ≤ w1 * w2` and `≤ g1 * g2`, constructs two
vector pairs `(v1, u1)` and `(v2, u2)` supported on `{i, j}` reproducing `b` and `c` at `(i, j)`
while staying within `(w1, w2, g1, g2)`. -/
private lemma exists_edge_two_atoms {d : ℕ} (i j : Fin d) (hij : i ≠ j)
    (w1 w2 g1 g2 : ℝ) (b c : ℂ)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2)
    (h_w : max (‖b‖ ^ 2) (‖c‖ ^ 2) ≤ w1 * w2)
    (h_g : max (‖b‖ ^ 2) (‖c‖ ^ 2) ≤ g1 * g2) :
    ∃ (v1 u1 v2 u2 : Fin d → ℂ),
      (∀ k : Fin d, k ≠ i → k ≠ j → v1 k = 0 ∧ u1 k = 0 ∧ v2 k = 0 ∧ u2 k = 0) ∧
      (v1 i * u1 i) * star (v1 j * u1 j) + (v2 i * u2 i) * star (v2 j * u2 j) = b ∧
      (v1 i * star (u1 i)) * star (v1 j * star (u1 j)) +
        (v2 i * star (u2 i)) * star (v2 j * star (u2 j)) = c ∧
      ‖v1 i‖ ^ 2 * ‖u1 i‖ ^ 2 + ‖v2 i‖ ^ 2 * ‖u2 i‖ ^ 2 ≤ w1 ∧
      ‖v1 j‖ ^ 2 * ‖u1 j‖ ^ 2 + ‖v2 j‖ ^ 2 * ‖u2 j‖ ^ 2 ≤ w2 ∧
      ‖v1 i‖ ^ 2 * ‖u1 j‖ ^ 2 + ‖v2 i‖ ^ 2 * ‖u2 j‖ ^ 2 ≤ g1 ∧
      ‖v1 j‖ ^ 2 * ‖u1 i‖ ^ 2 + ‖v2 j‖ ^ 2 * ‖u2 i‖ ^ 2 ≤ g2 := by
  let m : ℝ := max ‖b‖ ‖c‖
  have hm_nonneg : 0 ≤ m := le_trans (norm_nonneg b) (le_max_left _ _)
  by_cases hm0 : m = 0
  · have hb_le : ‖b‖ ≤ 0 := by
      have : ‖b‖ ≤ m := le_max_left _ _
      linarith
    have hc_le : ‖c‖ ≤ 0 := by
      have : ‖c‖ ≤ m := le_max_right _ _
      linarith
    have hb0 : b = 0 := norm_le_zero_iff.mp hb_le
    have hc0 : c = 0 := norm_le_zero_iff.mp hc_le
    refine ⟨0, 0, 0, 0, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hb0]
    · simp [hc0]
    · simpa using hw1
    · simpa using hw2
    · simpa using hg1
    · simpa using hg2
  · have hm_pos : 0 < m := lt_of_le_of_ne hm_nonneg (Ne.symm hm0)
    have hm_sq_eq : m ^ 2 = max (‖b‖ ^ 2) (‖c‖ ^ 2) := by
      dsimp [m]
      rcases le_total ‖b‖ ‖c‖ with hbc | hcb
      · rw [max_eq_right hbc, max_eq_right (pow_le_pow_left₀ (norm_nonneg b) hbc 2)]
      · rw [max_eq_left hcb, max_eq_left (pow_le_pow_left₀ (norm_nonneg c) hcb 2)]
    have hm2_pos : 0 < m ^ 2 := sq_pos_of_pos hm_pos
    have hw_prod : m ^ 2 ≤ w1 * w2 := by linarith
    have hg_prod : m ^ 2 ≤ g1 * g2 := by linarith
    have hw1_pos : 0 < w1 := by
      by_contra h
      have hw10 : w1 = 0 := le_antisymm (not_lt.mp h) hw1
      rw [hw10, zero_mul] at hw_prod
      linarith
    have hg1_pos : 0 < g1 := by
      by_contra h
      have hg10 : g1 = 0 := le_antisymm (not_lt.mp h) hg1
      rw [hg10, zero_mul] at hg_prod
      linarith
    have hb_div_le : ‖b / (m : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_of_nonneg hm_nonneg]
      exact (div_le_one hm_pos).mpr (le_max_left _ _)
    have hc_div_le : ‖c / (m : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_of_nonneg hm_nonneg]
      exact (div_le_one hm_pos).mpr (le_max_right _ _)
    obtain ⟨uh1, uh2, huh1, huh2, h_avg_h⟩ := exists_unit_avg_eq (b / (m : ℂ)) hb_div_le
    obtain ⟨uk1, uk2, huk1, huk2, h_avg_k⟩ := exists_unit_avg_eq (c / (m : ℂ)) hc_div_le
    obtain ⟨α1, β1, hα1, hβ1, hαβ1, hαβc1⟩ := exists_unit_phase_pair uh1 uk1 huh1 huk1
    obtain ⟨α2, β2, hα2, hβ2, hαβ2, hαβc2⟩ := exists_unit_phase_pair uh2 uk2 huh2 huk2
    let s2 : ℝ := Real.sqrt 2
    have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
    have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    let ai : ℝ := Real.sqrt w1 / s2
    let aj : ℝ := m / (Real.sqrt g1 * s2)
    let bi : ℝ := 1
    let bj : ℝ := Real.sqrt (g1 / w1)
    have hai_sq : ai ^ 2 = w1 / 2 := by
      dsimp [ai]; rw [div_pow, Real.sq_sqrt hw1, hs2_sq]
    have haj_sq : aj ^ 2 = m ^ 2 / (2 * g1) := by
      dsimp [aj]; rw [div_pow, mul_pow, Real.sq_sqrt hg1, hs2_sq]; ring
    have hbj_sq : bj ^ 2 = g1 / w1 := Real.sq_sqrt (div_nonneg hg1 hw1)
    have h_prod_amp : ai * bi * (aj * bj) = m / 2 := by
      have hw1_sqrt_pos : 0 < Real.sqrt w1 := Real.sqrt_pos.mpr hw1_pos
      have hg1_sqrt_pos : 0 < Real.sqrt g1 := Real.sqrt_pos.mpr hg1_pos
      dsimp [ai, aj, bi, bj]
      rw [Real.sqrt_div hg1]
      field_simp [ne_of_gt hw1_sqrt_pos, ne_of_gt hg1_sqrt_pos, ne_of_gt hs2_pos]
      nlinarith [hs2_sq]
    let v1 : Fin d → ℂ := fun k => if k = i then (ai : ℂ) else if k = j then (aj : ℂ) * star α1 else 0
    let u1 : Fin d → ℂ := fun k => if k = i then (bi : ℂ) else if k = j then (bj : ℂ) * star β1 else 0
    let v2 : Fin d → ℂ := fun k => if k = i then (ai : ℂ) else if k = j then (aj : ℂ) * star α2 else 0
    let u2 : Fin d → ℂ := fun k => if k = i then (bi : ℂ) else if k = j then (bj : ℂ) * star β2 else 0
    have hji : j ≠ i := Ne.symm hij
    have hai_nonneg : 0 ≤ ai := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hs2_pos)
    have haj_nonneg : 0 ≤ aj := div_nonneg hm_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hs2_pos))
    have hbj_nonneg : 0 ≤ bj := Real.sqrt_nonneg _
    have hnorm_v1i : ‖v1 i‖ = ai := by simp [v1, abs_of_nonneg hai_nonneg]
    have hnorm_v2i : ‖v2 i‖ = ai := by simp [v2, abs_of_nonneg hai_nonneg]
    have hnorm_u1i : ‖u1 i‖ = 1 := by simp [u1, bi]
    have hnorm_u2i : ‖u2 i‖ = 1 := by simp [u2, bi]
    have hnorm_v1j : ‖v1 j‖ = aj := by simp [v1, hji, abs_of_nonneg haj_nonneg, hα1]
    have hnorm_v2j : ‖v2 j‖ = aj := by simp [v2, hji, abs_of_nonneg haj_nonneg, hα2]
    have hnorm_u1j : ‖u1 j‖ = bj := by simp [u1, hji, abs_of_nonneg hbj_nonneg, hβ1]
    have hnorm_u2j : ‖u2 j‖ = bj := by simp [u2, hji, abs_of_nonneg hbj_nonneg, hβ2]
    have hsr : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by
      rw [Complex.star_def, Complex.conj_ofReal]
    refine ⟨v1, u1, v2, u2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hki hkj
      simp [v1, u1, v2, u2, hki, hkj]
    · simp only [v1, u1, v2, u2, ↓reduceIte, hji, star_mul', star_star, hsr]
      have hcast : ((ai : ℂ) * (bi : ℂ)) * ((aj : ℂ) * (bj : ℂ)) = ((m / 2 : ℝ) : ℂ) := by
        exact_mod_cast h_prod_amp
      calc ((ai : ℂ) * (bi : ℂ)) * (((aj : ℂ) * α1) * ((bj : ℂ) * β1)) +
          ((ai : ℂ) * (bi : ℂ)) * (((aj : ℂ) * α2) * ((bj : ℂ) * β2))
        _ = (((ai : ℂ) * (bi : ℂ)) * ((aj : ℂ) * (bj : ℂ))) * (α1 * β1 + α2 * β2) := by ring
        _ = ((m / 2 : ℝ) : ℂ) * (uh1 + uh2) := by rw [hcast, hαβ1, hαβ2]
        _ = (m : ℂ) * ((1 / 2 : ℂ) * (uh1 + uh2)) := by push_cast; ring
        _ = (m : ℂ) * (b / (m : ℂ)) := by rw [h_avg_h]
        _ = b := by
          have hm_c : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hm_pos)
          field_simp [hm_c]
    · simp only [v1, u1, v2, u2, ↓reduceIte, hji, star_mul', star_star, hsr]
      have hcast : ((ai : ℂ) * (bi : ℂ)) * ((aj : ℂ) * (bj : ℂ)) = ((m / 2 : ℝ) : ℂ) := by
        exact_mod_cast h_prod_amp
      calc ((ai : ℂ) * (bi : ℂ)) * (((aj : ℂ) * α1) * ((bj : ℂ) * star β1)) +
          ((ai : ℂ) * (bi : ℂ)) * (((aj : ℂ) * α2) * ((bj : ℂ) * star β2))
        _ = (((ai : ℂ) * (bi : ℂ)) * ((aj : ℂ) * (bj : ℂ))) *
            (α1 * star β1 + α2 * star β2) := by ring
        _ = ((m / 2 : ℝ) : ℂ) * (uk1 + uk2) := by rw [hcast, hαβc1, hαβc2]
        _ = (m : ℂ) * ((1 / 2 : ℂ) * (uk1 + uk2)) := by push_cast; ring
        _ = (m : ℂ) * (c / (m : ℂ)) := by rw [h_avg_k]
        _ = c := by
          have hm_c : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hm_pos)
          field_simp [hm_c]
    · rw [hnorm_v1i, hnorm_v2i, hnorm_u1i, hnorm_u2i, hai_sq]
      linarith
    · rw [hnorm_v1j, hnorm_v2j, hnorm_u1j, hnorm_u2j, haj_sq, hbj_sq]
      have heq : 2 * (m ^ 2 / (2 * g1) * (g1 / w1)) = m ^ 2 / w1 := by
        field_simp [ne_of_gt hg1_pos, ne_of_gt hw1_pos]
      have hle : m ^ 2 / w1 ≤ w2 := (div_le_iff₀ hw1_pos).mpr (by linarith)
      linarith
    · rw [hnorm_v1i, hnorm_v2i, hnorm_u1j, hnorm_u2j, hai_sq, hbj_sq]
      have heq : 2 * (w1 / 2 * (g1 / w1)) = g1 := by
        field_simp [ne_of_gt hw1_pos]
      linarith
    · rw [hnorm_v1j, hnorm_v2j, hnorm_u1i, hnorm_u2i, haj_sq]
      have heq : m ^ 2 / (2 * g1) * 1 ^ 2 + m ^ 2 / (2 * g1) * 1 ^ 2 = m ^ 2 / g1 := by
        field_simp [ne_of_gt hg1_pos]; ring
      have hle : m ^ 2 / g1 ≤ g2 := (div_le_iff₀ hg1_pos).mpr (by linarith)
      linarith

/-- Two-sign twirl identity on `{u, v}`: for any vector pair `(p, q)` supported on `{u, v}` (`u ≠ v`),
averaging `|p⟩⟨p| ⊗ |q⟩⟨q|` with its sign-flipped partner at `v` yields `docChoi` of the
single-pair DOC triple. -/
private lemma twoSignTwirl_eq_docChoi {d : ℕ} (u v : Fin d) (huv : u ≠ v)
    (p q : Fin d → ℂ)
    (hsupp : ∀ k : Fin d, k ≠ u → k ≠ v → p k = 0 ∧ q k = 0) :
    let p_neg : Fin d → ℂ := fun k => if k = v then -p k else p k
    let q_neg : Fin d → ℂ := fun k => if k = v then -q k else q k
    let A_pq : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun a b => ((‖q a‖ ^ 2 * ‖p b‖ ^ 2 : ℝ) : ℂ)
    let B_pq : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun a c => (p a * q a) * star (p c * q c)
    let C_pq : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun a c => (p a * star (q a)) * star (p c * star (q c))
    ∀ i j k l : Fin d,
      docChoi A_pq B_pq C_pq (i, j) (k, l) =
      (1 / 2 : ℂ) * (p i * star (p k) * (q j * star (q l)) +
        p_neg i * star (p_neg k) * (q_neg j * star (q_neg l))) := by
  intro p_neg q_neg A_pq B_pq C_pq i j k l
  -- If any of i, j, k, l is outside {u, v}, both sides vanish
  have h_out : ∀ x : Fin d, x ≠ u ∧ x ≠ v → p x = 0 ∧ q x = 0 ∧ p_neg x = 0 ∧ q_neg x = 0 := by
    intro x ⟨hxu, hxv⟩
    obtain ⟨hp, hq⟩ := hsupp x hxu hxv
    exact ⟨hp, hq, by simp [p_neg, hxv, hp], by simp [q_neg, hxv, hq]⟩
  have hnorm_p : ∀ x : Fin d, ((‖p x‖ ^ 2 : ℝ) : ℂ) = p x * star (p x) := by
    intro x
    have h := (Complex.mul_conj' (p x)).symm
    rw [← Complex.star_def] at h
    exact_mod_cast h
  have hnorm_q : ∀ x : Fin d, ((‖q x‖ ^ 2 : ℝ) : ℂ) = q x * star (q x) := by
    intro x
    have h := (Complex.mul_conj' (q x)).symm
    rw [← Complex.star_def] at h
    exact_mod_cast h
  by_cases hi : i = u ∨ i = v
  · by_cases hj : j = u ∨ j = v
    · by_cases hk : k = u ∨ k = v
      · by_cases hl : l = u ∨ l = v
        · -- All four indices i, j, k, l lie in {u, v}; split into 16 cases
          have hvu : v ≠ u := Ne.symm huv
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
            rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;>
            simp [docChoi, A_pq, B_pq, C_pq, p_neg, q_neg, huv, hvu, hnorm_p, hnorm_q] <;> ring
        · push Not at hl
          obtain ⟨hpl, hql, hpnl, hqnl⟩ := h_out l hl
          have hdoc : docChoi A_pq B_pq C_pq (i, j) (k, l) = 0 := by
            simp only [docChoi, A_pq, B_pq, C_pq, Matrix.of_apply]
            split_ifs with h1 h2 h3
            · rcases h1 with ⟨_, hjl⟩; cases hjl; simp [hql]
            · rcases h2 with ⟨_, hkl, _⟩; cases hkl; simp [hpl]
            · rcases h3 with ⟨hil, _, _⟩; cases hil; simp [hpl]
            · rfl
          rw [hdoc, hql, hqnl]
          simp only [star_zero]
          ring
      · push Not at hk
        obtain ⟨hpk, hqk, hpnk, _⟩ := h_out k hk
        have hdoc : docChoi A_pq B_pq C_pq (i, j) (k, l) = 0 := by
          simp only [docChoi, A_pq, B_pq, C_pq, Matrix.of_apply]
          split_ifs with h1 h2 h3
          · rcases h1 with ⟨hik, _⟩; cases hik; simp [hpk]
          · simp [hpk]
          · simp [hpk]
          · rfl
        rw [hdoc, hpk, hpnk]
        simp only [star_zero]
        ring
    · push Not at hj
      obtain ⟨hpj, hqj, _, hqnj⟩ := h_out j hj
      have hdoc : docChoi A_pq B_pq C_pq (i, j) (k, l) = 0 := by
        simp only [docChoi, A_pq, B_pq, C_pq, Matrix.of_apply]
        split_ifs with h1 h2 h3
        · simp [hqj]
        · rcases h2 with ⟨hij, _, _⟩; cases hij; simp [hpj]
        · rcases h3 with ⟨_, hjk, _⟩; cases hjk.symm; simp [hpj]
        · rfl
      rw [hdoc, hqj, hqnj]
      ring
  · push Not at hi
    obtain ⟨hpi, _, hpni, _⟩ := h_out i hi
    have hdoc : docChoi A_pq B_pq C_pq (i, j) (k, l) = 0 := by
      simp only [docChoi, A_pq, B_pq, C_pq, Matrix.of_apply]
      split_ifs with h1 h2 h3
      · simp [hpi]
      · simp [hpi]
      · simp [hpi]
      · rfl
    rw [hdoc, hpi, hpni]
    ring

/-! ## Section 4: Theorem 3 — Exact 4-Way Equivalence for `TCP_d^2` -/

/-- Forward direction `(1) →` structural properties and `(2)`: any `IsTCP2 A B C` triple has
common diagonal, entrywise nonnegative real `A`, Hermitian `B` and `C`, pairwise norm bounds,
and positive semidefinite `envelopeMatrix A B C`. -/
theorem tcp2_implies_envelope_psd_and_props {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (h : IsTCP2 A B C) :
    HasCommonDiag A B C ∧
    (∀ i j : Fin d, 0 ≤ A i j) ∧
    B.IsHermitian ∧
    C.IsHermitian ∧
    (∀ i j : Fin d, i ≠ j → max (‖B i j‖ ^ 2) (‖C i j‖ ^ 2) ≤ (A i j).re * (A j i).re) ∧
    (envelopeMatrix A B C).PosSemidef := by
  rcases h with ⟨r, v, w, hsupp, hA, hB, hC⟩
  have hdiag : HasCommonDiag A B C := by
    constructor <;> intro i
    · rw [hB i i, hA i i]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hc := Complex.mul_conj' (v t i * w t i)
      rw [← Complex.star_def] at hc
      rw [hc, norm_mul]
      push_cast
      ring
    · rw [hC i i, hA i i]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hc := Complex.mul_conj' (v t i * star (w t i))
      rw [← Complex.star_def] at hc
      rw [hc, norm_mul, norm_star]
      push_cast
      ring
  have hA_nonneg : ∀ i j : Fin d, 0 ≤ A i j := by
    intro i j
    rw [hA i j]
    refine Finset.sum_nonneg fun t _ => ?_
    rw [RCLike.nonneg_iff]
    simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by positivity, trivial⟩
  have hB_herm : B.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, hB, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hC_herm : C.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, hC, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hA_re : ∀ i j : Fin d, (A i j).re = ∑ t : Fin r, ‖v t i‖ ^ 2 * ‖w t j‖ ^ 2 := by
    intro i j
    rw [hA i j, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have h_pair : ∀ i j : Fin d, i ≠ j → max (‖B i j‖ ^ 2) (‖C i j‖ ^ 2) ≤ (A i j).re * (A j i).re := by
    intro i j _hij
    rw [hA_re i j, hA_re j i]
    refine max_le ?_ ?_
    · have hle : ‖B i j‖ ≤ ∑ t : Fin r, (‖v t i‖ * ‖w t j‖) * (‖v t j‖ * ‖w t i‖) := by
        rw [hB i j]
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun t _ => ?_)
        simp only [norm_mul, norm_star]
        ring_nf
        exact le_rfl
      have hsq : ‖B i j‖ ^ 2 ≤ (∑ t : Fin r, (‖v t i‖ * ‖w t j‖) * (‖v t j‖ * ‖w t i‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hcs := real_cauchy_schwarz_finset Finset.univ
        (fun t => ‖v t i‖ * ‖w t j‖) (fun t => ‖v t j‖ * ‖w t i‖)
      simp_rw [mul_pow] at hcs
      linarith
    · have hle : ‖C i j‖ ≤ ∑ t : Fin r, (‖v t i‖ * ‖w t j‖) * (‖v t j‖ * ‖w t i‖) := by
        rw [hC i j]
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun t _ => ?_)
        simp only [norm_mul, norm_star]
        ring_nf
        exact le_rfl
      have hsq : ‖C i j‖ ^ 2 ≤ (∑ t : Fin r, (‖v t i‖ * ‖w t j‖) * (‖v t j‖ * ‖w t i‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hcs := real_cauchy_schwarz_finset Finset.univ
        (fun t => ‖v t i‖ * ‖w t j‖) (fun t => ‖v t j‖ * ‖w t i‖)
      simp_rw [mul_pow] at hcs
      linarith
  have h_env_herm : (envelopeMatrix A B C).IsHermitian := by
    ext i j
    simp only [envelopeMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      have hb_norm : ‖B j i‖ = ‖B i j‖ := by
        have hb : B j i = star (B i j) := by
          simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hB_herm j) i).symm
        rw [hb, norm_star]
      have hc_norm : ‖C j i‖ = ‖C i j‖ := by
        have hc : C j i = star (C i j) := by
          simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hC_herm j) i).symm
        rw [hc, norm_star]
      simp [hij, hji, hb_norm, hc_norm]
  have h_env_psd : (envelopeMatrix A B C).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h_env_herm fun x => ?_
    let u : Fin r → Fin d → ℝ := fun t i => ‖v t i * w t i‖
    have hu_sq : ∀ i : Fin d, (A i i).re = ∑ t : Fin r, u t i ^ 2 := by
      intro i
      rw [hA_re i i]
      refine Finset.sum_congr rfl fun t _ => by simp [u, mul_pow]
    have hm_le : ∀ i j : Fin d, i ≠ j → max ‖B i j‖ ‖C i j‖ ≤ ∑ t : Fin r, u t i * u t j := by
      intro i j _
      refine max_le ?_ ?_
      · rw [hB i j]
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun t _ => ?_)
        simp [u]
      · rw [hC i j]
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun t _ => ?_)
        simp [u]
    -- Bound quadratic form below by ∑ t, (∑ i, y_{t,i}^2 - ∑_{i ≠ j} y_{t,i} y_{t,j})
    have h_quad_ge :
        star x ⬝ᵥ (envelopeMatrix A B C *ᵥ x) ≥
        ∑ t : Fin r,
          ((∑ i : Fin d, (u t i * |x i|) ^ 2) -
           ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (u t i * |x i|) * (u t j * |x j|)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, envelopeMatrix, Matrix.of_apply]
      have h_row : ∀ i : Fin d,
          x i * (∑ j : Fin d, (if i = j then (A i i).re else -max ‖B i j‖ ‖C i j‖) * x j) ≥
          (∑ t : Fin r, (u t i * |x i|) ^ 2) -
          ∑ j ∈ Finset.univ.erase i, (∑ t : Fin r, (u t i * |x i|) * (u t j * |x j|)) := by
        intro i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, mul_add, Finset.mul_sum]
        have hdiag_term : x i * ((A i i).re * x i) = ∑ t : Fin r, (u t i * |x i|) ^ 2 := by
          rw [hu_sq i, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by
            have hx2 : |x i| ^ 2 = x i ^ 2 := sq_abs (x i)
            nlinarith
        rw [hdiag_term]
        have hoff_eq :
            (∑ j ∈ Finset.univ.erase i,
              x i * ((if i = j then (A i i).re else -max ‖B i j‖ ‖C i j‖) * x j)) =
            ∑ j ∈ Finset.univ.erase i, x i * (-max ‖B i j‖ ‖C i j‖ * x j) :=
          Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1.symm]
        rw [hoff_eq]
        have hoff_le :
            ∑ j ∈ Finset.univ.erase i, x i * (-max ‖B i j‖ ‖C i j‖ * x j) ≥
            -(∑ j ∈ Finset.univ.erase i, ∑ t : Fin r, (u t i * |x i|) * (u t j * |x j|)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun j hj => ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have h1 : x i * x j ≤ |x i| * |x j| := by
            rw [← abs_mul]
            exact le_abs_self _
          have hm_nonneg : 0 ≤ max ‖B i j‖ ‖C i j‖ := le_trans (norm_nonneg _) (le_max_left _ _)
          have h2 : max ‖B i j‖ ‖C i j‖ * (x i * x j) ≤ max ‖B i j‖ ‖C i j‖ * (|x i| * |x j|) :=
            mul_le_mul_of_nonneg_left h1 hm_nonneg
          have h3 : max ‖B i j‖ ‖C i j‖ * (|x i| * |x j|) ≤
              (∑ t : Fin r, u t i * u t j) * (|x i| * |x j|) :=
            mul_le_mul_of_nonneg_right (hm_le i j hij) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          have h4 : (∑ t : Fin r, u t i * u t j) * (|x i| * |x j|) =
              ∑ t : Fin r, (u t i * |x i|) * (u t j * |x j|) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun t _ => by ring
          linarith
        linarith
      have h_sum_ge := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h_row i
      rw [Finset.sum_sub_distrib] at h_sum_ge ⊢
      have h_swap1 :
          (∑ i : Fin d, ∑ t : Fin r, (u t i * |x i|) ^ 2) =
          ∑ t : Fin r, ∑ i : Fin d, (u t i * |x i|) ^ 2 := Finset.sum_comm
      have h_swap2 :
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, ∑ t : Fin r, (u t i * |x i|) * (u t j * |x j|)) =
          ∑ t : Fin r, ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (u t i * |x i|) * (u t j * |x j|) := by
        trans (∑ i : Fin d, ∑ t : Fin r, ∑ j ∈ Finset.univ.erase i, (u t i * |x i|) * (u t j * |x j|))
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
        · exact Finset.sum_comm
      linarith
    refine le_trans (Finset.sum_nonneg fun t _ => ?_) h_quad_ge
    obtain ⟨S, hScard, hSmem⟩ := hsupp t
    let y : Fin d → ℝ := fun i => u t i * |x i|
    have hy_zero : ∀ k : Fin d, k ∉ S → y k = 0 := by
      intro k hkS
      have hvw0 : v t k * w t k = 0 := by
        by_contra hne
        exact hkS (hSmem k hne)
      dsimp [y, u]
      rw [hvw0, norm_zero, zero_mul]
    have h_erase_id :
        (∑ i : Fin d, y i ^ 2) - (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, y i * y j) =
        2 * (∑ i : Fin d, y i ^ 2) - (∑ i : Fin d, y i) ^ 2 := by
      have h_sq : (∑ i : Fin d, y i) ^ 2 =
          (∑ i : Fin d, y i ^ 2) + ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, y i * y j := by
        rw [sq, Finset.sum_mul]
        trans (∑ i : Fin d, (y i * y i + ∑ j ∈ Finset.univ.erase i, y i * y j))
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        · rw [Finset.sum_add_distrib]
          simp_rw [sq]
      linarith
    rw [h_erase_id]
    have h_sum_y : (∑ i : Fin d, y i) = ∑ i ∈ S, y i := by
      symm
      exact Finset.sum_subset (Finset.subset_univ S) fun k _ hk => hy_zero k hk
    have h_sum_y2 : (∑ i : Fin d, y i ^ 2) = ∑ i ∈ S, y i ^ 2 := by
      symm
      exact Finset.sum_subset (Finset.subset_univ S) fun k _ hk => by simp [hy_zero k hk]
    rw [h_sum_y, h_sum_y2]
    have hcs := real_cauchy_schwarz_finset S (fun _ => (1 : ℝ)) y
    have hcard_eq : (∑ _i ∈ S, (1 : ℝ) ^ 2) = (S.card : ℝ) := by simp
    have hone_mul : (∑ i ∈ S, (1 : ℝ) * y i) = ∑ i ∈ S, y i := by simp
    rw [hcard_eq, hone_mul] at hcs
    have hcard_le : (S.card : ℝ) ≤ 2 := by exact_mod_cast hScard
    have hsum_sq_nonneg : 0 ≤ ∑ i ∈ S, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith
  exact ⟨hdiag, hA_nonneg, hB_herm, hC_herm, h_pair, h_env_psd⟩

/-- Reverse synthesis `(4) → (1)` for a common-diagonal triple `G, B, C` with entrywise
real nonnegative `G` and Hermitian `B, C`. Let `W` be entrywise nonnegative with zero
diagonal and row sums bounded by `(G_{ii}).re`. For each `i ≠ j`, assume
`max(‖B_{ij}‖^2, ‖C_{ij}‖^2)` is bounded by both `W_{ij} W_{ji}` and
`(G_{ij}).re (G_{ji}).re`. This yields `IsTCP2 G B C` and
`IsEntanglementBreaking (docChoi Gᵀ B C)`. -/
private lemma weighted_split_implies_tcp2_and_eb {d : ℕ}
    {G B C : Matrix (Fin d) (Fin d) ℂ} {W : Matrix (Fin d) (Fin d) ℝ}
    (h_diag : HasCommonDiag G B C)
    (hG_nonneg : ∀ i j : Fin d, 0 ≤ G i j)
    (hB_herm : B.IsHermitian)
    (hC_herm : C.IsHermitian)
    (h_pair : ∀ i j : Fin d, i ≠ j → max (‖B i j‖ ^ 2) (‖C i j‖ ^ 2) ≤ (G i j).re * (G j i).re)
    (hW_nonneg : ∀ i j : Fin d, 0 ≤ W i j)
    (_hW_diag : ∀ i : Fin d, W i i = 0)
    (hW_row : ∀ i : Fin d, ∑ j ∈ Finset.univ.erase i, W i j ≤ (G i i).re)
    (hW_pair : ∀ i j : Fin d, i ≠ j → max (‖B i j‖ ^ 2) (‖C i j‖ ^ 2) ≤ W i j * W j i) :
    IsTCP2 G B C ∧ IsEntanglementBreaking (docChoi Gᵀ B C) := by
  classical
  let Edge := { p : Fin d × Fin d // p.1 < p.2 }
  -- Use Classical.choose on exists_edge_two_atoms for each unordered edge i < j
  have h_edge : ∀ e : Edge,
      ∃ (v1 u1 v2 u2 : Fin d → ℂ),
        (∀ k : Fin d, k ≠ e.1.1 → k ≠ e.1.2 → v1 k = 0 ∧ u1 k = 0 ∧ v2 k = 0 ∧ u2 k = 0) ∧
        (v1 e.1.1 * u1 e.1.1) * star (v1 e.1.2 * u1 e.1.2) +
          (v2 e.1.1 * u2 e.1.1) * star (v2 e.1.2 * u2 e.1.2) = B e.1.1 e.1.2 ∧
        (v1 e.1.1 * star (u1 e.1.1)) * star (v1 e.1.2 * star (u1 e.1.2)) +
          (v2 e.1.1 * star (u2 e.1.1)) * star (v2 e.1.2 * star (u2 e.1.2)) = C e.1.1 e.1.2 ∧
        ‖v1 e.1.1‖ ^ 2 * ‖u1 e.1.1‖ ^ 2 + ‖v2 e.1.1‖ ^ 2 * ‖u2 e.1.1‖ ^ 2 ≤ W e.1.1 e.1.2 ∧
        ‖v1 e.1.2‖ ^ 2 * ‖u1 e.1.2‖ ^ 2 + ‖v2 e.1.2‖ ^ 2 * ‖u2 e.1.2‖ ^ 2 ≤ W e.1.2 e.1.1 ∧
        ‖v1 e.1.1‖ ^ 2 * ‖u1 e.1.2‖ ^ 2 + ‖v2 e.1.1‖ ^ 2 * ‖u2 e.1.2‖ ^ 2 ≤ (G e.1.1 e.1.2).re ∧
        ‖v1 e.1.2‖ ^ 2 * ‖u1 e.1.1‖ ^ 2 + ‖v2 e.1.2‖ ^ 2 * ‖u2 e.1.1‖ ^ 2 ≤ (G e.1.2 e.1.1).re := by
    intro e
    have hij : e.1.1 ≠ e.1.2 := ne_of_lt e.2
    exact exists_edge_two_atoms e.1.1 e.1.2 hij
      (W e.1.1 e.1.2) (W e.1.2 e.1.1) (G e.1.1 e.1.2).re (G e.1.2 e.1.1).re
      (B e.1.1 e.1.2) (C e.1.1 e.1.2)
      (hW_nonneg _ _) (hW_nonneg _ _)
      (RCLike.nonneg_iff.mp (hG_nonneg _ _)).1
      (RCLike.nonneg_iff.mp (hG_nonneg _ _)).1
      (hW_pair _ _ hij) (h_pair _ _ hij)
  choose ev1 eu1 ev2 eu2 he_spec using h_edge
  -- Total classical entries consumed by the quantum edge atoms
  let G_used : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j =>
    ∑ e : Edge, (‖ev1 e i‖ ^ 2 * ‖eu1 e j‖ ^ 2 + ‖ev2 e i‖ ^ 2 * ‖eu2 e j‖ ^ 2)
  have hG_used_le : ∀ i j : Fin d, G_used i j ≤ (G i j).re := by
    intro i j
    simp only [G_used, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      -- At (i, i), only edges touching i contribute, bounded by W_{i, k}
      have h_le_W :
          (∑ e : Edge, (‖ev1 e i‖ ^ 2 * ‖eu1 e i‖ ^ 2 + ‖ev2 e i‖ ^ 2 * ‖eu2 e i‖ ^ 2)) ≤
          ∑ e : Edge, (if e.1.1 = i then W i e.1.2 else if e.1.2 = i then W i e.1.1 else 0) := by
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases h1 : e.1.1 = i
        · rw [ite_eq_left h1]
          subst h1
          exact (he_spec e).2.2.2.1
        · rw [ite_eq_right h1]
          by_cases h2 : e.1.2 = i
          · rw [ite_eq_left h2]
            subst h2
            exact (he_spec e).2.2.2.2.1
          · rw [ite_eq_right h2]
            obtain ⟨hv1, _, hv2, _⟩ := (he_spec e).1 i (Ne.symm h1) (Ne.symm h2)
            simp [hv1, hv2]
      have h_W_sum :
          (∑ e : Edge, (if e.1.1 = i then W i e.1.2 else if e.1.2 = i then W i e.1.1 else 0)) =
          ∑ k ∈ Finset.univ.erase i, W i k := by
        -- Match each k ≠ i with the unique unordered edge between i and k
        have h_term : ∀ k ∈ Finset.univ.erase i,
            W i k = ∑ e : Edge, (if (e.1.1 = i ∧ e.1.2 = k) ∨ (e.1.2 = i ∧ e.1.1 = k) then W i k else 0) := by
          intro k hk
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · let e0 : Edge := ⟨(k, i), hlt⟩
            rw [Finset.sum_eq_single e0]
            · simp [e0]
            · intro e _ he
              rw [ite_eq_right]
              rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
              · subst h1 h2; exact lt_asymm hlt e.2
              · exact he (Subtype.ext (Prod.ext h1 h2))
            · intro he0; exact absurd (Finset.mem_univ e0) he0
          · let e0 : Edge := ⟨(i, k), hgt⟩
            rw [Finset.sum_eq_single e0]
            · simp [e0]
            · intro e _ he
              rw [ite_eq_right]
              rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
              · exact he (Subtype.ext (Prod.ext h1 h2))
              · subst h1 h2; exact lt_asymm hgt e.2
            · intro he0; exact absurd (Finset.mem_univ e0) he0
        trans (∑ k ∈ Finset.univ.erase i,
          ∑ e : Edge, (if (e.1.1 = i ∧ e.1.2 = k) ∨ (e.1.2 = i ∧ e.1.1 = k) then W i k else 0))
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases h1 : e.1.1 = i
          · subst h1
            have hmem : e.1.2 ∈ Finset.univ.erase e.1.1 :=
              Finset.mem_erase.mpr ⟨ne_of_gt e.2, Finset.mem_univ _⟩
            rw [ite_eq_left rfl]
            symm
            rw [Finset.sum_eq_single e.1.2]
            · simp
            · intro k _ hk
              rw [ite_eq_right]
              rintro (⟨_, h2⟩ | ⟨h2, _⟩)
              · exact hk h2.symm
              · exact absurd h2 (ne_of_gt e.2)
            · intro hnot; exact absurd hmem hnot
          · rw [ite_eq_right h1]
            by_cases h2 : e.1.2 = i
            · subst h2
              have hmem : e.1.1 ∈ Finset.univ.erase e.1.2 :=
                Finset.mem_erase.mpr ⟨ne_of_lt e.2, Finset.mem_univ _⟩
              rw [ite_eq_left rfl]
              symm
              rw [Finset.sum_eq_single e.1.1]
              · simp
              · intro k _ hk
                rw [ite_eq_right]
                rintro (⟨hc1, _⟩ | ⟨_, hc1⟩)
                · exact h1 hc1
                · exact hk hc1.symm
              · intro hnot; exact absurd hmem hnot
            · rw [ite_eq_right h2]
              symm
              exact Finset.sum_eq_zero fun k _ => by simp [h1, h2]
        · symm
          exact Finset.sum_congr rfl fun k hk => h_term k hk
      exact le_trans h_le_W (h_W_sum.trans_le (hW_row i))
    · -- Off-diagonal (i, j) with i ≠ j: only the single edge {i, j} contributes
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · let e0 : Edge := ⟨(i, j), hlt⟩
        rw [Finset.sum_eq_single e0]
        · exact (he_spec e0).2.2.2.2.2.1
        · intro e _ he
          have hnot : ¬ (e.1.1 = i ∧ e.1.2 = j) := by
            rintro ⟨h1, h2⟩; exact he (Subtype.ext (Prod.ext h1 h2))
          have hnot_rev : ¬ (e.1.1 = j ∧ e.1.2 = i) := by
            rintro ⟨h1, h2⟩; subst h1 h2; exact lt_asymm hlt e.2
          by_cases hi_in : i = e.1.1 ∨ i = e.1.2
          · by_cases hj_in : j = e.1.1 ∨ j = e.1.2
            · rcases hi_in with rfl | rfl <;> rcases hj_in with hje | hje
              · exact absurd hje.symm hij
              · exact absurd ⟨rfl, hje.symm⟩ hnot
              · exact absurd ⟨hje.symm, rfl⟩ hnot_rev
              · exact absurd hje.symm hij
            · push Not at hj_in
              obtain ⟨_, hu1, _, hu2⟩ := (he_spec e).1 j hj_in.1 hj_in.2
              simp [hu1, hu2]
          · push Not at hi_in
            obtain ⟨hv1, _, hv2, _⟩ := (he_spec e).1 i hi_in.1 hi_in.2
            simp [hv1, hv2]
        · intro he0; exact absurd (Finset.mem_univ e0) he0
      · let e0 : Edge := ⟨(j, i), hgt⟩
        rw [Finset.sum_eq_single e0]
        · exact (he_spec e0).2.2.2.2.2.2
        · intro e _ he
          have hnot : ¬ (e.1.1 = j ∧ e.1.2 = i) := by
            rintro ⟨h1, h2⟩; exact he (Subtype.ext (Prod.ext h1 h2))
          have hnot_rev : ¬ (e.1.1 = i ∧ e.1.2 = j) := by
            rintro ⟨h1, h2⟩; subst h1 h2; exact lt_asymm hgt e.2
          by_cases hi_in : i = e.1.1 ∨ i = e.1.2
          · by_cases hj_in : j = e.1.1 ∨ j = e.1.2
            · rcases hi_in with rfl | rfl <;> rcases hj_in with hje | hje
              · exact absurd hje.symm hij
              · exact absurd ⟨rfl, hje.symm⟩ hnot_rev
              · exact absurd ⟨hje.symm, rfl⟩ hnot
              · exact absurd hje.symm hij
            · push Not at hj_in
              obtain ⟨_, hu1, _, hu2⟩ := (he_spec e).1 j hj_in.1 hj_in.2
              simp [hu1, hu2]
          · push Not at hi_in
            obtain ⟨hv1, _, hv2, _⟩ := (he_spec e).1 i hi_in.1 hi_in.2
            simp [hv1, hv2]
        · intro he0; exact absurd (Finset.mem_univ e0) he0
  let G_rem : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (G i j).re - G_used i j
  have hG_rem_nonneg : ∀ i j : Fin d, 0 ≤ G_rem i j :=
    fun i j => sub_nonneg.mpr (hG_used_le i j)
  have hG_real : ∀ i j : Fin d, G i j = ((G i j).re : ℂ) := by
    intro i j
    have him : (G i j).im = 0 := (RCLike.nonneg_iff.mp (hG_nonneg i j)).2
    exact Complex.ext (by simp) (by simp [him])
  -- Check that summing quantum edge coherences reproduces off-diagonal B and C
  have hB_edges : ∀ i j : Fin d, i ≠ j →
      (∑ e : Edge, ((ev1 e i * eu1 e i) * star (ev1 e j * eu1 e j) +
        (ev2 e i * eu2 e i) * star (ev2 e j * eu2 e j))) = B i j := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · let e0 : Edge := ⟨(i, j), hlt⟩
      rw [Finset.sum_eq_single e0]
      · exact (he_spec e0).2.1
      · intro e _ he
        by_cases hi_in : i = e.1.1 ∨ i = e.1.2
        · by_cases hj_in : j = e.1.1 ∨ j = e.1.2
          · rcases hi_in with rfl | rfl <;> rcases hj_in with hje | hje
            · exact absurd hje.symm hij
            · have heq : e = e0 := Subtype.ext (Prod.ext rfl hje.symm)
              exact False.elim (he heq)
            · subst hje; exact absurd e.2 (not_lt_of_gt hlt)
            · exact absurd hje.symm hij
          · push Not at hj_in
            obtain ⟨hv1, _, hv2, _⟩ := (he_spec e).1 j hj_in.1 hj_in.2
            simp [hv1, hv2]
        · push Not at hi_in
          obtain ⟨hv1, _, hv2, _⟩ := (he_spec e).1 i hi_in.1 hi_in.2
          simp [hv1, hv2]
      · intro he0; exact absurd (Finset.mem_univ e0) he0
    · let e0 : Edge := ⟨(j, i), hgt⟩
      rw [Finset.sum_eq_single e0]
      · have hji_eq := (he_spec e0).2.1
        have hstar := congr_arg star hji_eq
        simp only [star_add, star_mul', star_star] at hstar
        have hb_herm : star (B j i) = B i j := by
          simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hB_herm i) j
        rw [hb_herm] at hstar
        rw [star_mul', star_mul', ← hstar]
        dsimp [e0]
        ring
      · intro e _ he
        by_cases hi_in : i = e.1.1 ∨ i = e.1.2
        · by_cases hj_in : j = e.1.1 ∨ j = e.1.2
          · rcases hi_in with rfl | rfl <;> rcases hj_in with hje | hje
            · exact absurd hje.symm hij
            · subst hje; exact absurd e.2 (not_lt_of_gt hgt)
            · have heq : e = e0 := Subtype.ext (Prod.ext hje.symm rfl)
              exact False.elim (he heq)
            · exact absurd hje.symm hij
          · push Not at hj_in
            obtain ⟨hv1, _, hv2, _⟩ := (he_spec e).1 j hj_in.1 hj_in.2
            simp [hv1, hv2]
        · push Not at hi_in
          obtain ⟨hv1, _, hv2, _⟩ := (he_spec e).1 i hi_in.1 hi_in.2
          simp [hv1, hv2]
      · intro he0; exact absurd (Finset.mem_univ e0) he0
  have hC_edges : ∀ i j : Fin d, i ≠ j →
      (∑ e : Edge, ((ev1 e i * star (eu1 e i)) * star (ev1 e j * star (eu1 e j)) +
        (ev2 e i * star (eu2 e i)) * star (ev2 e j * star (eu2 e j)))) = C i j := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · let e0 : Edge := ⟨(i, j), hlt⟩
      rw [Finset.sum_eq_single e0]
      · exact (he_spec e0).2.2.1
      · intro e _ he
        by_cases hi_in : i = e.1.1 ∨ i = e.1.2
        · by_cases hj_in : j = e.1.1 ∨ j = e.1.2
          · rcases hi_in with rfl | rfl <;> rcases hj_in with hje | hje
            · exact absurd hje.symm hij
            · have heq : e = e0 := Subtype.ext (Prod.ext rfl hje.symm)
              exact False.elim (he heq)
            · subst hje; exact absurd e.2 (not_lt_of_gt hlt)
            · exact absurd hje.symm hij
          · push Not at hj_in
            obtain ⟨hv1, _, hv2, _⟩ := (he_spec e).1 j hj_in.1 hj_in.2
            simp [hv1, hv2]
        · push Not at hi_in
          obtain ⟨hv1, _, hv2, _⟩ := (he_spec e).1 i hi_in.1 hi_in.2
          simp [hv1, hv2]
      · intro he0; exact absurd (Finset.mem_univ e0) he0
    · let e0 : Edge := ⟨(j, i), hgt⟩
      rw [Finset.sum_eq_single e0]
      · have hji_eq := (he_spec e0).2.2.1
        have hstar := congr_arg star hji_eq
        simp only [star_add, star_mul', star_star] at hstar
        have hc_herm : star (C j i) = C i j := by
          simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hC_herm i) j
        rw [hc_herm] at hstar
        rw [star_mul', star_star, star_mul', star_star, ← hstar]
        dsimp [e0]
        ring
      · intro e _ he
        by_cases hi_in : i = e.1.1 ∨ i = e.1.2
        · by_cases hj_in : j = e.1.1 ∨ j = e.1.2
          · rcases hi_in with rfl | rfl <;> rcases hj_in with hje | hje
            · exact absurd hje.symm hij
            · subst hje; exact absurd e.2 (not_lt_of_gt hgt)
            · have heq : e = e0 := Subtype.ext (Prod.ext hje.symm rfl)
              exact False.elim (he heq)
            · exact absurd hje.symm hij
          · push Not at hj_in
            obtain ⟨hv1, _, hv2, _⟩ := (he_spec e).1 j hj_in.1 hj_in.2
            simp [hv1, hv2]
        · push Not at hi_in
          obtain ⟨hv1, _, hv2, _⟩ := (he_spec e).1 i hi_in.1 hi_in.2
          simp [hv1, hv2]
      · intro he0; exact absurd (Finset.mem_univ e0) he0
  -- Part A: Construct IsTCP2 G B C indexed by ι_tcp := (Edge × Bool) ⊕ (Fin d × Fin d)
  let ι_tcp := (Edge × Bool) ⊕ (Fin d × Fin d)
  let eq_tcp := Fintype.equivFin ι_tcp
  let v_raw : ι_tcp → Fin d → ℂ := fun idx k =>
    match idx with
    | Sum.inl (e, true) => ev1 e k
    | Sum.inl (e, false) => ev2 e k
    | Sum.inr (a, b) => if k = a then ((Real.sqrt (G_rem a b)) : ℂ) else 0
  let w_raw : ι_tcp → Fin d → ℂ := fun idx k =>
    match idx with
    | Sum.inl (e, true) => eu1 e k
    | Sum.inl (e, false) => eu2 e k
    | Sum.inr (_a, b) => if k = b then 1 else 0
  have h_tcp : IsTCP2 G B C := by
    refine ⟨Fintype.card ι_tcp, fun t => v_raw (eq_tcp.symm t), fun t => w_raw (eq_tcp.symm t),
      ?_, ?_, ?_, ?_⟩
    · intro t
      rcases h_idx : eq_tcp.symm t with ⟨e, b_flag⟩ | ⟨a, b⟩
      · refine ⟨{e.1.1, e.1.2}, Finset.card_insert_le _ _, fun k hk => ?_⟩
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        obtain ⟨hv1, _, hv2, _⟩ := (he_spec e).1 k hnot.1 hnot.2
        dsimp only at hk
        rw [h_idx] at hk
        cases b_flag
        · simp [v_raw, hv2] at hk
        · simp [v_raw, hv1] at hk
      · refine ⟨{a}, by simp, fun k hk => ?_⟩
        simp only [Finset.mem_singleton]
        by_contra hka
        dsimp only at hk
        rw [h_idx] at hk
        simp [v_raw, hka] at hk
    · intro i j
      rw [← eq_tcp.sum_comp]
      dsimp only [ι_tcp]
      simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fintype.sum_bool]
      have h_res_sum :
          (∑ a : Fin d, ∑ b : Fin d,
            ((‖v_raw (Sum.inr (a, b)) i‖ ^ 2 * ‖w_raw (Sum.inr (a, b)) j‖ ^ 2 : ℝ) : ℂ)) =
          ((G_rem i j : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp [v_raw, w_raw, sq_abs, Real.sq_sqrt (hG_rem_nonneg i j)]
          · intro b _ hbj; simp [w_raw, Ne.symm hbj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro a _ hai
          exact Finset.sum_eq_zero fun b _ => by simp [v_raw, Ne.symm hai]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [h_res_sum]
      simp only [v_raw, w_raw, G_rem, G_used, Matrix.of_apply]
      conv_lhs => rw [hG_real i j]
      push_cast
      ring
    · intro i j
      rw [← eq_tcp.sum_comp]
      dsimp only [ι_tcp]
      simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fintype.sum_bool, v_raw, w_raw]
      by_cases hij : i = j
      · subst hij
        have h_res_diag :
            (∑ a : Fin d, ∑ b : Fin d,
              ((if i = a then ((Real.sqrt (G_rem a b)) : ℂ) else 0) * (if i = b then 1 else 0)) *
                star ((if i = a then ((Real.sqrt (G_rem a b)) : ℂ) else 0) * (if i = b then 1 else 0))) =
            ((G_rem i i : ℝ) : ℂ) := by
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single i]
            · simp only [↓reduceIte, mul_one, Complex.star_def, Complex.conj_ofReal]
              exact_mod_cast Real.mul_self_sqrt (hG_rem_nonneg i i)
            · intro b _ hbi; simp [Ne.symm hbi]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro a _ hai
            exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hai]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [h_res_diag, h_diag.1 i, hG_real i i]
        have h_edge_diag : ∀ e : Edge,
            (ev1 e i * eu1 e i) * star (ev1 e i * eu1 e i) +
            (ev2 e i * eu2 e i) * star (ev2 e i * eu2 e i) =
            ((‖ev1 e i‖ ^ 2 * ‖eu1 e i‖ ^ 2 + ‖ev2 e i‖ ^ 2 * ‖eu2 e i‖ ^ 2 : ℝ) : ℂ) := by
          intro e
          have hc1 := Complex.mul_conj' (ev1 e i * eu1 e i)
          have hc2 := Complex.mul_conj' (ev2 e i * eu2 e i)
          rw [← Complex.star_def] at hc1 hc2
          rw [hc1, hc2, norm_mul, norm_mul]
          push_cast
          ring
        simp_rw [h_edge_diag]
        simp only [G_rem, G_used, Matrix.of_apply]
        push_cast
        ring
      · have h_res_off :
            (∑ a : Fin d, ∑ b : Fin d,
              ((if i = a then ((Real.sqrt (G_rem a b)) : ℂ) else 0) * (if i = b then 1 else 0)) *
                star ((if j = a then ((Real.sqrt (G_rem a b)) : ℂ) else 0) * (if j = b then 1 else 0))) = 0 := by
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          by_cases hia : i = a
          · subst hia
            rw [ite_eq_right (Ne.symm hij)]
            simp
          · simp [hia]
        rw [h_res_off, add_zero]
        exact (hB_edges i j hij).symm
    · intro i j
      rw [← eq_tcp.sum_comp]
      dsimp only [ι_tcp]
      simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fintype.sum_bool, v_raw, w_raw]
      by_cases hij : i = j
      · subst hij
        have h_res_diag :
            (∑ a : Fin d, ∑ b : Fin d,
              ((if i = a then ((Real.sqrt (G_rem a b)) : ℂ) else 0) * star (if i = b then (1 : ℂ) else 0)) *
                star ((if i = a then ((Real.sqrt (G_rem a b)) : ℂ) else 0) * star (if i = b then (1 : ℂ) else 0))) =
            ((G_rem i i : ℝ) : ℂ) := by
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single i]
            · simp only [↓reduceIte, star_one, mul_one, Complex.star_def, Complex.conj_ofReal]
              exact_mod_cast Real.mul_self_sqrt (hG_rem_nonneg i i)
            · intro b _ hbi; simp [Ne.symm hbi]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro a _ hai
            exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hai]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [h_res_diag, h_diag.2 i, hG_real i i]
        have h_edge_diag : ∀ e : Edge,
            (ev1 e i * star (eu1 e i)) * star (ev1 e i * star (eu1 e i)) +
            (ev2 e i * star (eu2 e i)) * star (ev2 e i * star (eu2 e i)) =
            ((‖ev1 e i‖ ^ 2 * ‖eu1 e i‖ ^ 2 + ‖ev2 e i‖ ^ 2 * ‖eu2 e i‖ ^ 2 : ℝ) : ℂ) := by
          intro e
          have hc1 := Complex.mul_conj' (ev1 e i * star (eu1 e i))
          have hc2 := Complex.mul_conj' (ev2 e i * star (eu2 e i))
          rw [← Complex.star_def] at hc1 hc2
          rw [hc1, hc2, norm_mul, norm_mul, norm_star, norm_star]
          push_cast
          ring
        simp_rw [h_edge_diag]
        simp only [G_rem, G_used, Matrix.of_apply]
        push_cast
        ring
      · have h_res_off :
            (∑ a : Fin d, ∑ b : Fin d,
              ((if i = a then ((Real.sqrt (G_rem a b)) : ℂ) else 0) * star (if i = b then (1 : ℂ) else 0)) *
                star ((if j = a then ((Real.sqrt (G_rem a b)) : ℂ) else 0) * star (if j = b then (1 : ℂ) else 0))) = 0 := by
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          by_cases hia : i = a
          · subst hia
            rw [ite_eq_right (Ne.symm hij)]
            simp
          · simp [hia]
        rw [h_res_off, add_zero]
        exact (hC_edges i j hij).symm
  -- Part B: Construct IsEntanglementBreaking (docChoi Gᵀ B C) indexed by ι_eb := (Edge × Bool × Bool) ⊕ (Fin d × Fin d)
  let ι_eb := (Edge × Bool × Bool) ⊕ (Fin d × Fin d)
  let eq_eb := Fintype.equivFin ι_eb
  let p_vec : ι_eb → Fin d → ℂ := fun idx k =>
    match idx with
    | Sum.inl (e, true, true) => ((1 / Real.sqrt 2 : ℝ) : ℂ) * ev1 e k
    | Sum.inl (e, true, false) =>
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if k = e.1.2 then -ev1 e k else ev1 e k)
    | Sum.inl (e, false, true) => ((1 / Real.sqrt 2 : ℝ) : ℂ) * ev2 e k
    | Sum.inl (e, false, false) =>
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if k = e.1.2 then -ev2 e k else ev2 e k)
    | Sum.inr (a, b) => if k = a then ((Real.sqrt (G_rem a b)) : ℂ) else 0
  let q_vec : ι_eb → Fin d → ℂ := fun idx k =>
    match idx with
    | Sum.inl (e, true, true) => eu1 e k
    | Sum.inl (e, true, false) => if k = e.1.2 then -eu1 e k else eu1 e k
    | Sum.inl (e, false, true) => eu2 e k
    | Sum.inl (e, false, false) => if k = e.1.2 then -eu2 e k else eu2 e k
    | Sum.inr (_a, b) => if k = b then 1 else 0
  have h_eb : IsEntanglementBreaking (docChoi Gᵀ B C) := by
    let P : Fin (Fintype.card ι_eb) → Matrix (Fin d) (Fin d) ℂ :=
      fun t => Matrix.vecMulVec (p_vec (eq_eb.symm t)) (star (p_vec (eq_eb.symm t)))
    let Q : Fin (Fintype.card ι_eb) → Matrix (Fin d) (Fin d) ℂ :=
      fun t => Matrix.vecMulVec (q_vec (eq_eb.symm t)) (star (q_vec (eq_eb.symm t)))
    refine ⟨Fintype.card ι_eb, P, Q, fun t =>
      ⟨Matrix.posSemidef_vecMulVec_self_star _, Matrix.posSemidef_vecMulVec_self_star _⟩, ?_⟩
    intro i j k l
    dsimp only [P, Q, ι_eb]
    rw [← eq_eb.sum_comp]
    dsimp only [ι_eb]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_bool, Matrix.vecMulVec_apply, Pi.star_apply]
    have hs2_sq : (((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
      have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
      rw [← Complex.ofReal_mul, hr]
      norm_num
    have h_edge_twirl : ∀ e : Edge,
        ((p_vec (Sum.inl (e, true, true)) i * star (p_vec (Sum.inl (e, true, true)) k)) *
          (q_vec (Sum.inl (e, true, true)) j * star (q_vec (Sum.inl (e, true, true)) l)) +
         (p_vec (Sum.inl (e, true, false)) i * star (p_vec (Sum.inl (e, true, false)) k)) *
          (q_vec (Sum.inl (e, true, false)) j * star (q_vec (Sum.inl (e, true, false)) l))) +
        ((p_vec (Sum.inl (e, false, true)) i * star (p_vec (Sum.inl (e, false, true)) k)) *
          (q_vec (Sum.inl (e, false, true)) j * star (q_vec (Sum.inl (e, false, true)) l)) +
         (p_vec (Sum.inl (e, false, false)) i * star (p_vec (Sum.inl (e, false, false)) k)) *
          (q_vec (Sum.inl (e, false, false)) j * star (q_vec (Sum.inl (e, false, false)) l))) =
        docChoi
          (Matrix.of fun a b => ((‖eu1 e a‖ ^ 2 * ‖ev1 e b‖ ^ 2 + ‖eu2 e a‖ ^ 2 * ‖ev2 e b‖ ^ 2 : ℝ) : ℂ))
          (Matrix.of fun a c => (ev1 e a * eu1 e a) * star (ev1 e c * eu1 e c) +
            (ev2 e a * eu2 e a) * star (ev2 e c * eu2 e c))
          (Matrix.of fun a c => (ev1 e a * star (eu1 e a)) * star (ev1 e c * star (eu1 e c)) +
            (ev2 e a * star (eu2 e a)) * star (ev2 e c * star (eu2 e c)))
          (i, j) (k, l) := by
      intro e
      have huv : e.1.1 ≠ e.1.2 := ne_of_lt e.2
      have ht1 := twoSignTwirl_eq_docChoi e.1.1 e.1.2 huv (ev1 e) (eu1 e)
        (fun x hx1 hx2 => ⟨(he_spec e).1 x hx1 hx2 |>.1, (he_spec e).1 x hx1 hx2 |>.2.1⟩) i j k l
      have ht2 := twoSignTwirl_eq_docChoi e.1.1 e.1.2 huv (ev2 e) (eu2 e)
        (fun x hx1 hx2 => ⟨(he_spec e).1 x hx1 hx2 |>.2.2.1, (he_spec e).1 x hx1 hx2 |>.2.2.2⟩) i j k l
      have hfactor : ∀ (a b c1 d1 : ℂ),
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * a * star (((1 / Real.sqrt 2 : ℝ) : ℂ) * b)) * (c1 * d1) =
          (1 / 2 : ℂ) * (a * star b * (c1 * d1)) := by
        intro a b c1 d1
        calc (((1 / Real.sqrt 2 : ℝ) : ℂ) * a * star (((1 / Real.sqrt 2 : ℝ) : ℂ) * b)) * (c1 * d1)
          _ = (((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
              (a * star b * (c1 * d1)) := by rw [star_mul']; ring
          _ = (1 / 2 : ℂ) * (a * star b * (c1 * d1)) := by rw [hs2_sq]
      simp only [p_vec, q_vec, hfactor]
      rw [← mul_add, ← mul_add, ← ht1, ← ht2]
      simp only [docChoi, Matrix.of_apply]
      split_ifs <;> push_cast <;> ring
    simp_rw [h_edge_twirl]
    have h_res_choi :
        (∑ a : Fin d, ∑ b : Fin d,
          (p_vec (Sum.inr (a, b)) i * star (p_vec (Sum.inr (a, b)) k)) *
          (q_vec (Sum.inr (a, b)) j * star (q_vec (Sum.inr (a, b)) l))) =
        (if i = k ∧ j = l then ((G_rem i j : ℝ) : ℂ) else 0) := by
      by_cases h_eq : i = k ∧ j = l
      · rcases h_eq with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp only [p_vec, q_vec, ↓reduceIte, star_one, mul_one, Complex.star_def,
              Complex.conj_ofReal]
            exact_mod_cast Real.mul_self_sqrt (hG_rem_nonneg i j)
          · intro b _ hbj; simp [q_vec, Ne.symm hbj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro a _ hai
          exact Finset.sum_eq_zero fun b _ => by simp [p_vec, Ne.symm hai]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · rw [ite_eq_right h_eq]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases hia : i = a
        · subst hia
          by_cases hki : k = i
          · subst hki
            by_cases hjb : j = b
            · subst hjb
              have hlj : l ≠ j := fun h => h_eq ⟨rfl, h.symm⟩
              simp [q_vec, hlj]
            · simp [q_vec, hjb]
          · simp [p_vec, hki]
        · simp [p_vec, hia]
    rw [h_res_choi]
    -- Match all cases of docChoi Gᵀ B C (i, j) (k, l)
    by_cases h1 : i = k ∧ j = l
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [docChoi, Matrix.transpose_apply, Matrix.of_apply, and_self, ↓reduceIte]
      have h_sum_comm :
          (∑ e : Edge, (((‖eu1 e j‖ ^ 2 * ‖ev1 e i‖ ^ 2 + ‖eu2 e j‖ ^ 2 * ‖ev2 e i‖ ^ 2 : ℝ)) : ℂ)) =
          ((G_used i j : ℝ) : ℂ) := by
        simp only [G_used, Matrix.of_apply]
        push_cast
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [h_sum_comm, hG_real i j]
      simp only [G_rem, Matrix.of_apply]
      push_cast
      ring
    · by_cases h2 : i = j ∧ k = l ∧ i ≠ k
      · rcases h2 with ⟨rfl, rfl, hik⟩
        simp only [docChoi, Matrix.transpose_apply, Matrix.of_apply, ne_eq, hik, not_false_eq_true,
          and_self, ↓reduceIte]
        rw [add_zero]
        exact (hB_edges i k hik).symm
      · by_cases h3 : i = l ∧ j = k ∧ i ≠ k
        · rcases h3 with ⟨hil, hjk, hik⟩
          cases hil.symm; cases hjk
          simp only [docChoi, Matrix.transpose_apply, Matrix.of_apply, ne_eq, hik, hik.symm,
            not_false_eq_true, and_self, false_and, ↓reduceIte]
          rw [add_zero]
          exact (hC_edges i j hik).symm
        · simp only [docChoi, Matrix.transpose_apply, Matrix.of_apply, h1, h2, h3, ↓reduceIte,
            Finset.sum_const_zero, add_zero]
  exact ⟨h_tcp, h_eb⟩

/-- Theorem 3 (`(2) ↔ (3)`): For Hermitian `B, C`, `envelopeMatrix A B C` is positive semidefinite
if and only if `envelopeMatrix A B C *ᵥ u ≥ 0` entrywise for some real `u` with every `u_i > 0`. -/
theorem envelope_psd_iff_pos_scaling {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (hB_herm : B.IsHermitian) (hC_herm : C.IsHermitian) :
    (envelopeMatrix A B C).PosSemidef ↔
    ∃ u : Fin d → ℝ, (∀ i : Fin d, 0 < u i) ∧ (∀ i : Fin d, 0 ≤ (envelopeMatrix A B C *ᵥ u) i) := by
  have h_env_herm : (envelopeMatrix A B C).IsHermitian := by
    ext i j
    simp only [envelopeMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      have hb : ‖B j i‖ = ‖B i j‖ := by
        have h := congr_fun (congr_fun hB_herm i) j
        simp only [Matrix.conjTranspose_apply] at h
        rw [← h, norm_star]
      have hc : ‖C j i‖ = ‖C i j‖ := by
        have h := congr_fun (congr_fun hC_herm i) j
        simp only [Matrix.conjTranspose_apply] at h
        rw [← h, norm_star]
      simp [hij, hji, hb, hc]
  constructor
  · intro h_psd
    exact zMatrix_psd_pos_scaling d (envelopeMatrix A B C) h_psd fun i j hij => by
      simp [envelopeMatrix, hij, le_trans (norm_nonneg _) (le_max_left _ _)]
  · rintro ⟨u, hu_pos, hu_nonneg⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h_env_herm fun x => ?_
    -- Weighted AM-GM via u_i > 0: 2 m_{ij} x_i x_j ≤ m_{ij} (u_j / u_i) x_i^2 + m_{ij} (u_i / u_j) x_j^2
    let W : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j =>
      if i = j then 0 else max ‖B i j‖ ‖C i j‖ * (u j / u i)
    have hW_row : ∀ i : Fin d, ∑ j ∈ Finset.univ.erase i, W i j ≤ (A i i).re := by
      intro i
      have hrow := hu_nonneg i
      simp only [Matrix.mulVec, dotProduct, envelopeMatrix, Matrix.of_apply] at hrow
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
      simp only [↓reduceIte] at hrow
      have hsum_eq :
          (∑ j ∈ Finset.univ.erase i, W i j) * u i =
          ∑ j ∈ Finset.univ.erase i, max ‖B i j‖ ‖C i j‖ * u j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp only [W, Matrix.of_apply, ite_eq_right hij]
        field_simp [ne_of_gt (hu_pos i)]
      have hsum_neg :
          (∑ j ∈ Finset.univ.erase i, -max ‖B i j‖ ‖C i j‖ * u j) =
          -(∑ j ∈ Finset.univ.erase i, max ‖B i j‖ ‖C i j‖ * u j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hrow_erase :
          (∑ j ∈ Finset.univ.erase i, (if i = j then (A i i).re else -max ‖B i j‖ ‖C i j‖) * u j) =
          ∑ j ∈ Finset.univ.erase i, -max ‖B i j‖ ‖C i j‖ * u j :=
        Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1.symm]
      rw [hrow_erase, hsum_neg, ← hsum_eq] at hrow
      have hprod_le : (∑ j ∈ Finset.univ.erase i, W i j) * u i ≤ (A i i).re * u i := by linarith
      exact le_of_mul_le_mul_right hprod_le (hu_pos i)
    have h_pair_amgm : ∀ i j : Fin d, i ≠ j →
        2 * max ‖B i j‖ ‖C i j‖ * (x i * x j) ≤ W i j * x i ^ 2 + W j i * x j ^ 2 := by
      intro i j hij
      have hji : j ≠ i := Ne.symm hij
      have hb : ‖B j i‖ = ‖B i j‖ := by
        have h := congr_fun (congr_fun hB_herm i) j
        simp only [Matrix.conjTranspose_apply] at h
        rw [← h, norm_star]
      have hc : ‖C j i‖ = ‖C i j‖ := by
        have h := congr_fun (congr_fun hC_herm i) j
        simp only [Matrix.conjTranspose_apply] at h
        rw [← h, norm_star]
      simp only [W, Matrix.of_apply, ite_eq_right hij, ite_eq_right hji, hb, hc]
      let m := max ‖B i j‖ ‖C i j‖
      have hm_nonneg : 0 ≤ m := le_trans (norm_nonneg _) (le_max_left _ _)
      have hui := ne_of_gt (hu_pos i)
      have huj := ne_of_gt (hu_pos j)
      have h_sq_id :
          m * (u j / u i) * x i ^ 2 + m * (u i / u j) * x j ^ 2 - 2 * m * (x i * x j) =
          m / (u i * u j) * (u j * x i - u i * x j) ^ 2 := by
        field_simp [hui, huj]
        ring
      have h_rhs_nonneg : 0 ≤ m / (u i * u j) * (u j * x i - u i * x j) ^ 2 :=
        mul_nonneg (div_nonneg hm_nonneg (le_of_lt (mul_pos (hu_pos i) (hu_pos j)))) (sq_nonneg _)
      dsimp [m] at h_sq_id h_rhs_nonneg
      linarith
    -- Sum AM-GM over all pairs i ≠ j
    have h_off_sum :
        2 * (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, max ‖B i j‖ ‖C i j‖ * (x i * x j)) ≤
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (W i j * x i ^ 2 + W j i * x j ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simpa [mul_assoc] using h_pair_amgm i j hij
    have h_symm_W :
        (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (W i j * x i ^ 2 + W j i * x j ^ 2)) =
        2 * ∑ i : Fin d, (∑ j ∈ Finset.univ.erase i, W i j) * x i ^ 2 := by
      have h_erase : ∀ f : Fin d → Fin d → ℝ,
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, f i j) =
          ∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else f i j := by
        intro f
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1.symm]
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have hswap :
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, W j i * x j ^ 2) =
          ∑ i : Fin d, (∑ j ∈ Finset.univ.erase i, W i j) * x i ^ 2 := by
        simp_rw [Finset.sum_mul]
        rw [h_erase, h_erase, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      linarith
    have h_diag_bound :
        ∑ i : Fin d, (∑ j ∈ Finset.univ.erase i, W i j) * x i ^ 2 ≤
        ∑ i : Fin d, (A i i).re * x i ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hW_row i) (sq_nonneg _)
    have h_quad_eq :
        star x ⬝ᵥ (envelopeMatrix A B C *ᵥ x) =
        (∑ i : Fin d, (A i i).re * x i ^ 2) -
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, max ‖B i j‖ ‖C i j‖ * (x i * x j) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, envelopeMatrix, Matrix.of_apply]
      trans (∑ i : Fin d, ((A i i).re * x i ^ 2 -
        ∑ j ∈ Finset.univ.erase i, max ‖B i j‖ ‖C i j‖ * (x i * x j)))
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, mul_add, Finset.mul_sum]
        have h1 : x i * ((A i i).re * x i) = (A i i).re * x i ^ 2 := by ring
        have h2 :
            (∑ j ∈ Finset.univ.erase i,
              x i * ((if i = j then (A i i).re else -max ‖B i j‖ ‖C i j‖) * x j)) =
            -(∑ j ∈ Finset.univ.erase i, max ‖B i j‖ ‖C i j‖ * (x i * x j)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j hj => by
            rw [ite_eq_right (Finset.mem_erase.mp hj).1.symm]
            ring
        rw [h1, h2]
        ring
      · exact Finset.sum_sub_distrib _ _
    linarith

/-- Theorem 3 (`(3) ↔ (4)`): For Hermitian `B, C`, some `u > 0` has `envelopeMatrix A B C *ᵥ u ≥ 0`
if and only if some real `W ≥ 0` entrywise has `W_{ii} = 0` and `∑_{j ≠ i} W_{ij} ≤ (A_{ii}).re`
for all `i`, and `max(‖B_{ij}‖^2, ‖C_{ij}‖^2) ≤ W_{ij} W_{ji}` for all `i ≠ j`. -/
theorem pos_scaling_iff_weighted_split {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (hB_herm : B.IsHermitian) (hC_herm : C.IsHermitian) :
    (∃ u : Fin d → ℝ, (∀ i : Fin d, 0 < u i) ∧ (∀ i : Fin d, 0 ≤ (envelopeMatrix A B C *ᵥ u) i)) ↔
    (∃ W : Matrix (Fin d) (Fin d) ℝ,
      (∀ i j : Fin d, 0 ≤ W i j) ∧
      (∀ i : Fin d, W i i = 0) ∧
      (∀ i : Fin d, ∑ j ∈ Finset.univ.erase i, W i j ≤ (A i i).re) ∧
      (∀ i j : Fin d, i ≠ j → max (‖B i j‖ ^ 2) (‖C i j‖ ^ 2) ≤ W i j * W j i)) := by
  constructor
  · rintro ⟨u, hu_pos, hu_nonneg⟩
    let W : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j =>
      if i = j then 0 else max ‖B i j‖ ‖C i j‖ * (u j / u i)
    refine ⟨W, ?_, ?_, ?_, ?_⟩
    · intro i j
      simp only [W, Matrix.of_apply]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))
          (div_nonneg (le_of_lt (hu_pos j)) (le_of_lt (hu_pos i)))
    · intro i; simp [W]
    · intro i
      have hrow := hu_nonneg i
      simp only [Matrix.mulVec, dotProduct, envelopeMatrix, Matrix.of_apply] at hrow
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
      simp only [↓reduceIte] at hrow
      have hsum_eq :
          (∑ j ∈ Finset.univ.erase i, W i j) * u i =
          ∑ j ∈ Finset.univ.erase i, max ‖B i j‖ ‖C i j‖ * u j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp only [W, Matrix.of_apply, ite_eq_right hij]
        field_simp [ne_of_gt (hu_pos i)]
      have hsum_neg :
          (∑ j ∈ Finset.univ.erase i, -max ‖B i j‖ ‖C i j‖ * u j) =
          -(∑ j ∈ Finset.univ.erase i, max ‖B i j‖ ‖C i j‖ * u j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hrow_erase :
          (∑ j ∈ Finset.univ.erase i, (if i = j then (A i i).re else -max ‖B i j‖ ‖C i j‖) * u j) =
          ∑ j ∈ Finset.univ.erase i, -max ‖B i j‖ ‖C i j‖ * u j :=
        Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1.symm]
      rw [hrow_erase, hsum_neg, ← hsum_eq] at hrow
      exact le_of_mul_le_mul_right (by linarith) (hu_pos i)
    · intro i j hij
      have hji : j ≠ i := Ne.symm hij
      have hb : ‖B j i‖ = ‖B i j‖ := by
        have h := congr_fun (congr_fun hB_herm i) j
        simp only [Matrix.conjTranspose_apply] at h
        rw [← h, norm_star]
      have hc : ‖C j i‖ = ‖C i j‖ := by
        have h := congr_fun (congr_fun hC_herm i) j
        simp only [Matrix.conjTranspose_apply] at h
        rw [← h, norm_star]
      simp only [W, Matrix.of_apply, ite_eq_right hij, ite_eq_right hji, hb, hc]
      have hprod :
          (max ‖B i j‖ ‖C i j‖ * (u j / u i)) * (max ‖B i j‖ ‖C i j‖ * (u i / u j)) =
          (max ‖B i j‖ ‖C i j‖) ^ 2 := by
        field_simp [ne_of_gt (hu_pos i), ne_of_gt (hu_pos j)]
      rw [hprod]
      rcases le_total ‖B i j‖ ‖C i j‖ with hbc | hcb
      · rw [max_eq_right hbc, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) hbc 2)]
      · rw [max_eq_left hcb, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) hcb 2)]
  · rintro ⟨W, hW_nonneg, _hW_diag, hW_row, hW_pair⟩
    rw [← envelope_psd_iff_pos_scaling hB_herm hC_herm]
    have h_env_herm : (envelopeMatrix A B C).IsHermitian := by
      ext i j
      simp only [envelopeMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      by_cases hij : i = j
      · subst hij; rfl
      · have hji : j ≠ i := Ne.symm hij
        have hb : ‖B j i‖ = ‖B i j‖ := by
          have h := congr_fun (congr_fun hB_herm i) j
          simp only [Matrix.conjTranspose_apply] at h
          rw [← h, norm_star]
        have hc : ‖C j i‖ = ‖C i j‖ := by
          have h := congr_fun (congr_fun hC_herm i) j
          simp only [Matrix.conjTranspose_apply] at h
          rw [← h, norm_star]
        simp [hij, hji, hb, hc]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h_env_herm fun x => ?_
    have h_pair_amgm : ∀ i j : Fin d, i ≠ j →
        2 * max ‖B i j‖ ‖C i j‖ * (x i * x j) ≤ W i j * x i ^ 2 + W j i * x j ^ 2 := by
      intro i j hij
      let m := max ‖B i j‖ ‖C i j‖
      have hm_nonneg : 0 ≤ m := le_trans (norm_nonneg _) (le_max_left _ _)
      have hm_sq : m ^ 2 ≤ W i j * W j i := by
        dsimp [m]
        rcases le_total ‖B i j‖ ‖C i j‖ with hbc | hcb
        · rw [max_eq_right hbc]; exact le_trans (le_max_right _ _) (hW_pair i j hij)
        · rw [max_eq_left hcb]; exact le_trans (le_max_left _ _) (hW_pair i j hij)
      by_cases hWij0 : W i j = 0
      · rw [hWij0, zero_mul] at hm_sq
        have hm0 : m = 0 := by nlinarith
        dsimp [m] at hm0
        rw [hm0, hWij0]
        nlinarith [hW_nonneg j i, sq_nonneg (x j)]
      · have hWij_pos : 0 < W i j := lt_of_le_of_ne (hW_nonneg i j) (Ne.symm hWij0)
        have h1 : 2 * m * (x i * x j) ≤ 2 * m * (|x i| * |x j|) := by
          have hx_le : x i * x j ≤ |x i| * |x j| := by rw [← abs_mul]; exact le_abs_self _
          nlinarith
        have h2 : W i j * (W i j * x i ^ 2 + W j i * x j ^ 2 - 2 * m * (|x i| * |x j|)) ≥ 0 := by
          have hid :
              W i j * (W i j * x i ^ 2 + W j i * x j ^ 2 - 2 * m * (|x i| * |x j|)) =
              (W i j * |x i| - m * |x j|) ^ 2 + (W i j * W j i - m ^ 2) * x j ^ 2 := by
            have hx_i : |x i| ^ 2 = x i ^ 2 := sq_abs (x i)
            have hx_j : |x j| ^ 2 = x j ^ 2 := sq_abs (x j)
            rw [← hx_i, ← hx_j]
            ring
          rw [hid]
          have hdet : 0 ≤ W i j * W j i - m ^ 2 := by linarith
          positivity
        have h3 : 0 ≤ W i j * x i ^ 2 + W j i * x j ^ 2 - 2 * m * (|x i| * |x j|) :=
          nonneg_of_mul_nonneg_right (by linarith) hWij_pos
        dsimp [m] at h1 h3
        linarith
    have h_off_sum :
        2 * (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, max ‖B i j‖ ‖C i j‖ * (x i * x j)) ≤
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (W i j * x i ^ 2 + W j i * x j ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      simpa [mul_assoc] using h_pair_amgm i j (Finset.mem_erase.mp hj).1.symm
    have h_symm_W :
        (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (W i j * x i ^ 2 + W j i * x j ^ 2)) =
        2 * ∑ i : Fin d, (∑ j ∈ Finset.univ.erase i, W i j) * x i ^ 2 := by
      have h_erase : ∀ f : Fin d → Fin d → ℝ,
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, f i j) =
          ∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else f i j := by
        intro f
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1.symm]
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have hswap :
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, W j i * x j ^ 2) =
          ∑ i : Fin d, (∑ j ∈ Finset.univ.erase i, W i j) * x i ^ 2 := by
        simp_rw [Finset.sum_mul]
        rw [h_erase, h_erase, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      linarith
    have h_diag_bound :
        ∑ i : Fin d, (∑ j ∈ Finset.univ.erase i, W i j) * x i ^ 2 ≤
        ∑ i : Fin d, (A i i).re * x i ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hW_row i) (sq_nonneg _)
    have h_quad_eq :
        star x ⬝ᵥ (envelopeMatrix A B C *ᵥ x) =
        (∑ i : Fin d, (A i i).re * x i ^ 2) -
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, max ‖B i j‖ ‖C i j‖ * (x i * x j) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, envelopeMatrix, Matrix.of_apply]
      trans (∑ i : Fin d, ((A i i).re * x i ^ 2 -
        ∑ j ∈ Finset.univ.erase i, max ‖B i j‖ ‖C i j‖ * (x i * x j)))
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, mul_add, Finset.mul_sum]
        have h1 : x i * ((A i i).re * x i) = (A i i).re * x i ^ 2 := by ring
        have h2 :
            (∑ j ∈ Finset.univ.erase i,
              x i * ((if i = j then (A i i).re else -max ‖B i j‖ ‖C i j‖) * x j)) =
            -(∑ j ∈ Finset.univ.erase i, max ‖B i j‖ ‖C i j‖ * (x i * x j)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j hj => by
            rw [ite_eq_right (Finset.mem_erase.mp hj).1.symm]
            ring
        rw [h1, h2]
        ring
      · exact Finset.sum_sub_distrib _ _
    linarith

/-- Theorem 3 (`(1) ↔ (2)`): Under common diagonal, entrywise nonnegative `A`, and Hermitian `B, C`,
`IsTCP2 A B C` holds if and only if all off-diagonal pairs satisfy
`max(‖B_{ij}‖^2, ‖C_{ij}‖^2) ≤ (A_{ij}).re (A_{ji}).re` and `envelopeMatrix A B C` is PSD. -/
theorem tcp2_iff_envelope_psd {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (h_diag : HasCommonDiag A B C)
    (hA_nonneg : ∀ i j : Fin d, 0 ≤ A i j)
    (hB_herm : B.IsHermitian)
    (hC_herm : C.IsHermitian) :
    IsTCP2 A B C ↔
    (∀ i j : Fin d, i ≠ j → max (‖B i j‖ ^ 2) (‖C i j‖ ^ 2) ≤ (A i j).re * (A j i).re) ∧
    (envelopeMatrix A B C).PosSemidef := by
  constructor
  · intro h_tcp
    obtain ⟨_, _, _, _, h_pair, h_psd⟩ := tcp2_implies_envelope_psd_and_props h_tcp
    exact ⟨h_pair, h_psd⟩
  · rintro ⟨h_pair, h_psd⟩
    have h_scale := (envelope_psd_iff_pos_scaling hB_herm hC_herm).mp h_psd
    obtain ⟨W, hW_nonneg, hW_diag, hW_row, hW_pair⟩ :=
      (pos_scaling_iff_weighted_split hB_herm hC_herm).mp h_scale
    exact (weighted_split_implies_tcp2_and_eb h_diag hA_nonneg hB_herm hC_herm
      h_pair hW_nonneg hW_diag hW_row hW_pair).1

/-- Theorem 3 (Full 4-Way Equivalence): Under common diagonal, entrywise nonnegative `A`, and
Hermitian `B, C`, (1) `IsTCP2 A B C` is equivalent to the pairwise bounds of `tcp2_iff_envelope_psd`
together with any one of: (2) `envelopeMatrix A B C` is PSD, (3) `envelopeMatrix A B C *ᵥ u ≥ 0` for
some `u > 0`, (4) some `W` meets all four conditions in `pos_scaling_iff_weighted_split`. -/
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
        (∀ i j : Fin d, i ≠ j → max (‖B i j‖ ^ 2) (‖C i j‖ ^ 2) ≤ W i j * W j i)) := by
  refine ⟨tcp2_iff_envelope_psd h_diag hA_nonneg hB_herm hC_herm,
    and_congr_right fun _ => envelope_psd_iff_pos_scaling hB_herm hC_herm,
    and_congr_right fun _ => pos_scaling_iff_weighted_split hB_herm hC_herm⟩

/-- Theorem 3 (Constructive Entanglement-Breaking Corollary): Every `(A, B, C) ∈ TCP_d^2` yields an
entanglement-breaking Choi matrix `docChoi A B C`. -/
theorem tcp2_implies_docChoi_eb {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (h : IsTCP2 A B C) :
    IsEntanglementBreaking (docChoi A B C) := by
  obtain ⟨h_diag, hA_nonneg, hB_herm, hC_herm, h_pair, h_psd⟩ :=
    tcp2_implies_envelope_psd_and_props h
  have h_scale := (envelope_psd_iff_pos_scaling hB_herm hC_herm).mp h_psd
  obtain ⟨W, hW_nonneg, hW_diag, hW_row, hW_pair⟩ :=
    (pos_scaling_iff_weighted_split hB_herm hC_herm).mp h_scale
  -- Apply weighted_split_implies_tcp2_and_eb to G := Aᵀ so Gᵀ = A
  have h_diag_T : HasCommonDiag Aᵀ B C := ⟨h_diag.1, h_diag.2⟩
  have hAT_nonneg : ∀ i j : Fin d, 0 ≤ Aᵀ i j := fun i j => hA_nonneg j i
  have h_pair_T : ∀ i j : Fin d, i ≠ j → max (‖B i j‖ ^ 2) (‖C i j‖ ^ 2) ≤ (Aᵀ i j).re * (Aᵀ j i).re := by
    intro i j hij
    simp only [Matrix.transpose_apply]
    linarith [h_pair i j hij]
  have h_res := (weighted_split_implies_tcp2_and_eb h_diag_T hAT_nonneg hB_herm hC_herm
    h_pair_T hW_nonneg hW_diag hW_row hW_pair).2
  simpa [Matrix.transpose_transpose] using h_res

/-! ## Section 5: Theorem 4 — Composed DOC Channels, `ℓ_1` Coherence, and Nechita-Park Dominance -/

/-- Helper: For two PPT DOC channels each given by a common-diagonal triple, the composed triple
`(A * D, docComposeH, docComposeK)` has common diagonal, nonnegative `A * D`, Hermitian `H, K`. -/
private lemma docCompose_structural_props {d : ℕ} {A B C D E F : Matrix (Fin d) (Fin d) ℂ}
    (hABC : HasCommonDiag A B C) (hPPT1 : IsPPTChannel (docChoi A B C))
    (hDEF : HasCommonDiag D E F) (hPPT2 : IsPPTChannel (docChoi D E F)) :
    let G := A * D
    let H := docComposeH A B C D E F
    let K := docComposeK A B C D E F
    HasCommonDiag G H K ∧
    (∀ i j : Fin d, 0 ≤ G i j) ∧
    H.IsHermitian ∧
    K.IsHermitian := by
  intro G H K
  have h_comp_ppt : IsPPTChannel (choiCompose (docChoi A B C) (docChoi D E F)) :=
    choiCompose_isPPTChannel hPPT1 hPPT2
  rw [docChoi_compose hABC hDEF] at h_comp_ppt
  have hGHK_diag : HasCommonDiag G H K := docCompose_hasCommonDiag A B C D E F
  obtain ⟨_, hG_nonneg, hH_psd, hK_psd, _⟩ := (docChoi_isPPTChannel_iff hGHK_diag).mp h_comp_ppt
  exact ⟨hGHK_diag, fun i j => hG_nonneg j i, hH_psd.isHermitian, hK_psd.isHermitian⟩

/-- Theorem 4(1): For two PPT DOC channels each given by a common-diagonal triple,
the composed pairwise bounds and envelope PSD together characterize `TCP_d^2`
membership, which implies `IsEntanglementBreaking` for the composition. -/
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
  intro G H K
  obtain ⟨h_diag, hG_nonneg, hH_herm, hK_herm⟩ :=
    docCompose_structural_props hABC hPPT1 hDEF hPPT2
  refine ⟨tcp2_iff_envelope_psd h_diag hG_nonneg hH_herm hK_herm, fun h_tcp => ?_⟩
  rw [docChoi_compose hABC hDEF]
  exact tcp2_implies_docChoi_eb h_tcp

/-- Theorem 4(2) (`ℓ_1`-coherence row-sum test): For two PPT DOC channels each
given by a common-diagonal triple, assume the composed pairwise norm bounds for all
`i ≠ k`. If `S_i S_k ≤ (G_{ii}).re (G_{kk}).re` whenever `i ≠ k` and
`max ‖H_{ik}‖ ‖K_{ik}‖ > 0`, the composed triple lies in `TCP_d^2` and the composition
is entanglement-breaking. -/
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
    IsEntanglementBreaking (choiCompose (docChoi A B C) (docChoi D E F)) := by
  let G := A * D
  let H := docComposeH A B C D E F
  let K := docComposeK A B C D E F
  obtain ⟨h_diag, hG_nonneg, hH_herm, hK_herm⟩ :=
    docCompose_structural_props hABC hPPT1 hDEF hPPT2
  let S : Fin d → ℝ := coherenceRowSum H K
  let W : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k =>
    if i = k then 0 else if S i = 0 then 0 else (max ‖H i k‖ ‖K i k‖ / S i) * (G i i).re
  have hS_nonneg : ∀ i : Fin d, 0 ≤ S i :=
    fun i => Finset.sum_nonneg fun k _ => le_trans (norm_nonneg _) (le_max_left _ _)
  have hG_diag_nonneg : ∀ i : Fin d, 0 ≤ (G i i).re :=
    fun i => (RCLike.nonneg_iff.mp (hG_nonneg i i)).1
  have hW_nonneg : ∀ i k : Fin d, 0 ≤ W i k := by
    intro i k
    simp only [W, Matrix.of_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exact le_rfl
    · exact mul_nonneg (div_nonneg (le_trans (norm_nonneg _) (le_max_left _ _)) (hS_nonneg i))
        (hG_diag_nonneg i)
  have hW_diag : ∀ i : Fin d, W i i = 0 := fun i => by simp [W]
  have hW_row : ∀ i : Fin d, ∑ k ∈ Finset.univ.erase i, W i k ≤ (G i i).re := by
    intro i
    by_cases hSi0 : S i = 0
    · have hzero : (∑ k ∈ Finset.univ.erase i, W i k) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        simp [W, (Finset.mem_erase.mp hk).1.symm, hSi0]
      rw [hzero]
      exact hG_diag_nonneg i
    · have heq : (∑ k ∈ Finset.univ.erase i, W i k) = (G i i).re := by
        have h1 : ∀ k ∈ Finset.univ.erase i, W i k = max ‖H i k‖ ‖K i k‖ * ((G i i).re / S i) := by
          intro k hk
          simp only [W, Matrix.of_apply, ite_eq_right (Finset.mem_erase.mp hk).1.symm, ite_eq_right hSi0]
          ring
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
        change S i * ((G i i).re / S i) = (G i i).re
        field_simp [hSi0]
      exact le_of_eq heq
  have hW_pair : ∀ i k : Fin d, i ≠ k → max (‖H i k‖ ^ 2) (‖K i k‖ ^ 2) ≤ W i k * W k i := by
    intro i k hik
    have hki : k ≠ i := Ne.symm hik
    let m := max ‖H i k‖ ‖K i k‖
    have hm_symm : max ‖H k i‖ ‖K k i‖ = m := by
      have hh : ‖H k i‖ = ‖H i k‖ := by
        dsimp [H]
        have h := congr_fun (congr_fun hH_herm i) k
        simp only [Matrix.conjTranspose_apply] at h
        rw [← h, norm_star]
      have hk_eq : ‖K k i‖ = ‖K i k‖ := by
        dsimp [K]
        have h := congr_fun (congr_fun hK_herm i) k
        simp only [Matrix.conjTranspose_apply] at h
        rw [← h, norm_star]
      dsimp [m]; rw [hh, hk_eq]
    have hm_sq : max (‖H i k‖ ^ 2) (‖K i k‖ ^ 2) = m ^ 2 := by
      dsimp [m]
      rcases le_total ‖H i k‖ ‖K i k‖ with h1 | h1
      · rw [max_eq_right h1, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h1 2)]
      · rw [max_eq_left h1, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h1 2)]
    rw [hm_sq]
    have hm_nonneg : 0 ≤ m := le_trans (norm_nonneg _) (le_max_left _ _)
    by_cases hm0 : m = 0
    · rw [hm0]
      nlinarith [hW_nonneg i k, hW_nonneg k i]
    · have hm_pos : 0 < m := lt_of_le_of_ne hm_nonneg (Ne.symm hm0)
      have hSi_pos : 0 < S i := by
        have hmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
        have hle : m ≤ S i := Finset.single_le_sum (f := fun x => max ‖H i x‖ ‖K i x‖)
          (fun x _ => le_trans (norm_nonneg _) (le_max_left _ _)) hmem
        linarith
      have hSk_pos : 0 < S k := by
        have hmem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
        have hle : max ‖H k i‖ ‖K k i‖ ≤ S k := Finset.single_le_sum (f := fun x => max ‖H k x‖ ‖K k x‖)
          (fun x _ => le_trans (norm_nonneg _) (le_max_left _ _)) hmem
        linarith [hm_symm]
      simp only [W, Matrix.of_apply, ite_eq_right hik, ite_eq_right hki, ite_eq_right (ne_of_gt hSi_pos),
        ite_eq_right (ne_of_gt hSk_pos), hm_symm]
      change m ^ 2 ≤ (m / S i * (G i i).re) * (m / S k * (G k k).re)
      have h_l1_ik := h_l1 i k hik hm_pos
      have hprod_S : 0 < S i * S k := mul_pos hSi_pos hSk_pos
      have h_ratio : 1 ≤ ((G i i).re * (G k k).re) / (S i * S k) :=
        (one_le_div hprod_S).mpr h_l1_ik
      have h_ident :
          (m / S i * (G i i).re) * (m / S k * (G k k).re) =
          m ^ 2 * (((G i i).re * (G k k).re) / (S i * S k)) := by
        field_simp [ne_of_gt hSi_pos, ne_of_gt hSk_pos]
      rw [h_ident]
      nlinarith
  have h_scale := (pos_scaling_iff_weighted_split hH_herm hK_herm).mpr
    ⟨W, hW_nonneg, hW_diag, hW_row, hW_pair⟩
  have h_psd := (envelope_psd_iff_pos_scaling hH_herm hK_herm).mpr h_scale
  have h_tcp : IsTCP2 G H K := (tcp2_iff_envelope_psd h_diag hG_nonneg hH_herm hK_herm).mpr ⟨h_pair, h_psd⟩
  refine ⟨h_tcp, ?_⟩
  rw [docChoi_compose hABC hDEF]
  exact tcp2_implies_docChoi_eb h_tcp

/-- Theorem 4(3) applies the weighted allocation criterion to the Nechita–Park
uniform `1 / (d - 1)` split (2025, Proposition 6.2). For two PPT DOC channels
each given by a common-diagonal triple in dimension `d ≥ 2`, the composed pairwise
bounds and the split inequality on all off-diagonal pairs imply `IsTCP2` and
`IsEntanglementBreaking`. The Horn square in C37–C38 shows the split is not necessary. -/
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
    IsEntanglementBreaking (choiCompose (docChoi A B C) (docChoi D E F)) := by
  let G := A * D
  let H := docComposeH A B C D E F
  let K := docComposeK A B C D E F
  obtain ⟨h_diag, hG_nonneg, hH_herm, hK_herm⟩ :=
    docCompose_structural_props hABC hPPT1 hDEF hPPT2
  obtain ⟨_, hA_nonneg, _, _, _⟩ := (docChoi_isPPTChannel_iff hABC).mp hPPT1
  obtain ⟨_, hD_nonneg, _, _, _⟩ := (docChoi_isPPTChannel_iff hDEF).mp hPPT2
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) - 1 := by linarith
  let W : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k =>
    if i = k then 0 else (A i i).re * (D i i).re / ((d : ℝ) - 1) + (A i k).re * (D k i).re
  have hW_nonneg : ∀ i k : Fin d, 0 ≤ W i k := by
    intro i k
    simp only [W, Matrix.of_apply]
    split_ifs
    · exact le_rfl
    · have ha_ii : 0 ≤ (A i i).re := (RCLike.nonneg_iff.mp (hA_nonneg i i)).1
      have hd_ii : 0 ≤ (D i i).re := (RCLike.nonneg_iff.mp (hD_nonneg i i)).1
      have ha_ik : 0 ≤ (A i k).re := (RCLike.nonneg_iff.mp (hA_nonneg k i)).1
      have hd_ki : 0 ≤ (D k i).re := (RCLike.nonneg_iff.mp (hD_nonneg i k)).1
      positivity
  have hW_diag : ∀ i : Fin d, W i i = 0 := fun i => by simp [W]
  have hW_row : ∀ i : Fin d, ∑ k ∈ Finset.univ.erase i, W i k ≤ (G i i).re := by
    intro i
    have h1 : ∀ k ∈ Finset.univ.erase i,
        W i k = (A i i).re * (D i i).re / ((d : ℝ) - 1) + (A i k).re * (D k i).re := by
      intro k hk
      simp [W, (Finset.mem_erase.mp hk).1.symm]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const]
    have hcard : (Finset.univ.erase i).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [hcard, nsmul_eq_mul]
    have hcast_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast_sub]
    have hcancel : ((d : ℝ) - 1) * ((A i i).re * (D i i).re / ((d : ℝ) - 1)) = (A i i).re * (D i i).re := by
      field_simp [ne_of_gt hd_pos]
    rw [hcancel]
    have hG_ii : (G i i).re = (A i i).re * (D i i).re + ∑ k ∈ Finset.univ.erase i, (A i k).re * (D k i).re := by
      simp only [G, Matrix.mul_apply, Complex.re_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h_im_zero : ∀ u v : Fin d, (A u v * D v u).re = (A u v).re * (D v u).re := by
        intro u v
        have hAim : (A u v).im = 0 := (RCLike.nonneg_iff.mp (hA_nonneg v u)).2
        have hDim : (D v u).im = 0 := (RCLike.nonneg_iff.mp (hD_nonneg u v)).2
        simp [Complex.mul_re, hAim, hDim]
      congr 1
      · exact h_im_zero i i
      · exact Finset.sum_congr rfl fun k _ => h_im_zero i k
    linarith
  have hW_pair : ∀ i k : Fin d, i ≠ k → max (‖H i k‖ ^ 2) (‖K i k‖ ^ 2) ≤ W i k * W k i := by
    intro i k hik
    simp only [W, Matrix.of_apply, ite_eq_right hik, ite_eq_right (Ne.symm hik)]
    exact h_np i k hik
  have h_scale := (pos_scaling_iff_weighted_split hH_herm hK_herm).mpr
    ⟨W, hW_nonneg, hW_diag, hW_row, hW_pair⟩
  have h_psd := (envelope_psd_iff_pos_scaling hH_herm hK_herm).mpr h_scale
  have h_tcp : IsTCP2 G H K := (tcp2_iff_envelope_psd h_diag hG_nonneg hH_herm hK_herm).mpr ⟨h_pair, h_psd⟩
  refine ⟨h_tcp, ?_⟩
  rw [docChoi_compose hABC hDEF]
  exact tcp2_implies_docChoi_eb h_tcp

/-! ## Section 6: Theorem 5 — Hybrid Core-Plus-Envelope Separability Theorem -/

/-- Sum of two entanglement-breaking Choi matrices is entanglement-breaking. -/
theorem isEntanglementBreaking_add {d : ℕ} {C0 C1 : ChoiMatrix d}
    (h0 : IsEntanglementBreaking C0) (h1 : IsEntanglementBreaking C1) :
    IsEntanglementBreaking (C0 + C1) := by
  rcases h0 with ⟨r0, P0, Q0, hPQ0, hC0⟩
  rcases h1 with ⟨r1, P1, Q1, hPQ1, hC1⟩
  refine ⟨r0 + r1, Fin.append P0 P1, Fin.append Q0 Q1, ?_, ?_⟩
  · intro t
    refine Fin.addCases (fun t0 => ?_) (fun t1 => ?_) t
    · simpa [Fin.append_left] using hPQ0 t0
    · simpa [Fin.append_right] using hPQ1 t1
  · intro i j k l
    simp only [Matrix.add_apply, hC0, hC1]
    rw [Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun t0 _ => by simp [Fin.append_left]
    · exact Finset.sum_congr rfl fun t1 _ => by simp [Fin.append_right]

/-- Theorem 5 (Hybrid Core-Plus-Envelope Separability Theorem): If `(G, H, K) = (G0, H0, K0) +
(G1, H1, K1)`, `docChoi G0 H0 K0` is entanglement-breaking, and `(G1, H1, K1)` meets the hypotheses
and both criteria of `tcp2_iff_envelope_psd`, then `docChoi G H K` is entanglement-breaking. -/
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
    IsEntanglementBreaking (docChoi G H K) := by
  subst hG hH hK
  rw [docChoi_add]
  have h_tcp1 : IsTCP2 G1 H1 K1 :=
    (tcp2_iff_envelope_psd h_diag1 hG1_nonneg hH1_herm hK1_herm).mpr ⟨h_pair1, h_env1⟩
  exact isEntanglementBreaking_add h_core (tcp2_implies_docChoi_eb h_tcp1)

end DOCQuantumChannels
