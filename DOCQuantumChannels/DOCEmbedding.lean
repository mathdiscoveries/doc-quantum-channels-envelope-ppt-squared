/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DOCQuantumChannels.ChoiAlgebra
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 2: Exact Choi Embedding, Partial-Transpose Duality, Composition, and PPT Characterization

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Establishes:
- **Theorem 2(1):** `docChoi_partialTranspose` (`partialTranspose (docChoi A B C) = docChoi A C B`).
- **Theorem 2(2):** `docChoi_compose` for two triples each having a common diagonal
  (`choiCompose (docChoi A B C) (docChoi D E F) =
  docChoi (A * D) (docComposeH A B C D E F) (docComposeK A B C D E F)`).
- **Theorem 2(3):** For triples with a common diagonal, `docChoi_posSemidef_iff` and
  `docChoi_isPPTChannel_iff` use the block decomposition into the diagonal subspace
  block `B` of size `d × d` and the `2 × 2` off-diagonal pair blocks.
-/

@[expose] public section

namespace DOCQuantumChannels

open Matrix
open scoped BigOperators ComplexOrder

/-- Linearity of `docChoi` under matrix addition. -/
theorem docChoi_add {d : ℕ} (A1 B1 C1 A2 B2 C2 : Matrix (Fin d) (Fin d) ℂ) :
    docChoi (A1 + A2) (B1 + B2) (C1 + C2) = docChoi A1 B1 C1 + docChoi A2 B2 C2 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [docChoi, Matrix.add_apply, Matrix.of_apply]
  split_ifs <;> ring

/-- Composed DOC coherence matrices `docComposeH` and `docComposeK` share the diagonal of `A * D`. -/
theorem docCompose_hasCommonDiag {d : ℕ} (A B C D E F : Matrix (Fin d) (Fin d) ℂ) :
    HasCommonDiag (A * D) (docComposeH A B C D E F) (docComposeK A B C D E F) :=
  ⟨fun i => by simp [docComposeH], fun i => by simp [docComposeK]⟩

/-- Theorem 2(1): Output partial transposition swaps `B ↔ C` in `docChoi A B C`. -/
theorem docChoi_partialTranspose {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) :
    partialTranspose (docChoi A B C) = docChoi A C B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [partialTranspose, docChoi, Matrix.of_apply]
  by_cases hik : i = k
  · subst hik
    by_cases hjl : j = l
    · subst hjl; simp
    · simp [hjl, Ne.symm hjl]
  · have hn0a : ¬ (i = k ∧ l = j) := fun h => hik h.1
    have hn0b : ¬ (i = k ∧ j = l) := fun h => hik h.1
    rw [ite_eq_right hn0a, ite_eq_right hn0b]
    by_cases h1 : i = l ∧ k = j
    · rcases h1 with ⟨hil, hkj⟩
      have hp1 : i = l ∧ k = j ∧ i ≠ k := ⟨hil, hkj, hik⟩
      have hp2 : i = l ∧ j = k ∧ i ≠ k := ⟨hil, hkj.symm, hik⟩
      have hn2 : ¬ (i = j ∧ k = l ∧ i ≠ k) := fun hc => hik (hc.1.trans hkj.symm)
      rw [ite_eq_left hp1, ite_eq_right hn2, ite_eq_left hp2]
    · have hn1a : ¬ (i = l ∧ k = j ∧ i ≠ k) := fun hc => h1 ⟨hc.1, hc.2.1⟩
      have hn2b : ¬ (i = l ∧ j = k ∧ i ≠ k) := fun hc => h1 ⟨hc.1, hc.2.1.symm⟩
      rw [ite_eq_right hn1a]
      by_cases h2 : i = j ∧ l = k
      · rcases h2 with ⟨hij, hlk⟩
        have hp1 : i = j ∧ l = k ∧ i ≠ k := ⟨hij, hlk, hik⟩
        have hp2 : i = j ∧ k = l ∧ i ≠ k := ⟨hij, hlk.symm, hik⟩
        rw [ite_eq_left hp1, ite_eq_left hp2]
      · have hn1b : ¬ (i = j ∧ l = k ∧ i ≠ k) := fun hc => h2 ⟨hc.1, hc.2.1⟩
        have hn2a : ¬ (i = j ∧ k = l ∧ i ≠ k) := fun hc => h2 ⟨hc.1, hc.2.1.symm⟩
        rw [ite_eq_right hn1b, ite_eq_right hn2a, ite_eq_right hn2b]

/-- Theorem 2(2): Exact composition formula for common-diagonal DOC triples. -/
theorem docChoi_compose {d : ℕ} {A B C D E F : Matrix (Fin d) (Fin d) ℂ}
    (_hABC : HasCommonDiag A B C) (_hDEF : HasCommonDiag D E F) :
    choiCompose (docChoi A B C) (docChoi D E F) =
    docChoi (A * D) (docComposeH A B C D E F) (docComposeK A B C D E F) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [choiCompose, Matrix.of_apply]
  by_cases hik : i = k
  · subst hik
    have h_first : ∀ a b : Fin d,
        docChoi D E F (i, a) (i, b) = if a = b then D a i else 0 := by
      intro a b
      simp only [docChoi, Matrix.of_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    simp_rw [h_first]
    have h_inner : ∀ a : Fin d,
        (∑ b : Fin d, (if a = b then D a i else 0) * docChoi A B C (a, j) (b, l)) =
        D a i * docChoi A B C (a, j) (a, l) := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    simp_rw [h_inner]
    by_cases hjl : j = l
    · subst hjl
      simp only [docChoi, Matrix.of_apply, and_self, ↓reduceIte, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun a _ => mul_comm (D a i) (A j a)
    · simp [docChoi, hjl]
  · have h_first : ∀ a b : Fin d,
        docChoi D E F (i, a) (k, b) =
        (if a = i ∧ b = k then E i k else 0) + (if a = k ∧ b = i then F i k else 0) := by
      intro a b
      simp only [docChoi, Matrix.of_apply]
      have hn0 : ¬ (i = k ∧ a = b) := fun h => hik h.1
      rw [ite_eq_right hn0]
      by_cases h1 : a = i ∧ b = k
      · rcases h1 with ⟨ha, hb⟩
        rw [ha, hb]
        have hp1 : i = i ∧ k = k ∧ i ≠ k := ⟨rfl, rfl, hik⟩
        have hn2 : ¬ (i = k ∧ k = i) := fun h => hik h.1
        rw [ite_eq_left hp1, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right hn2, add_zero]
      · by_cases h2 : a = k ∧ b = i
        · rcases h2 with ⟨ha, hb⟩
          rw [ha, hb]
          have hn1 : ¬ (i = k ∧ k = i ∧ i ≠ k) := fun h => hik h.1
          have hp2 : i = i ∧ k = k ∧ i ≠ k := ⟨rfl, rfl, hik⟩
          have hn1' : ¬ (k = i ∧ i = k) := fun h => hik h.2
          rw [ite_eq_right hn1, ite_eq_left hp2, ite_eq_right hn1', ite_eq_left ⟨rfl, rfl⟩, zero_add]
        · have hn1 : ¬ (i = a ∧ k = b ∧ i ≠ k) := fun h => h1 ⟨h.1.symm, h.2.1.symm⟩
          have hn2 : ¬ (i = b ∧ a = k ∧ i ≠ k) := fun h => h2 ⟨h.2.1, h.1.symm⟩
          rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right h1, ite_eq_right h2, add_zero]
    simp_rw [h_first, add_mul, Finset.sum_add_distrib]
    have h_term1 :
        (∑ a : Fin d, ∑ b : Fin d, (if a = i ∧ b = k then E i k else 0) * docChoi A B C (a, j) (b, l)) =
        E i k * docChoi A B C (i, j) (k, l) := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hb; simp [hb]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => by simp [ha]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h_term2 :
        (∑ a : Fin d, ∑ b : Fin d, (if a = k ∧ b = i then F i k else 0) * docChoi A B C (a, j) (b, l)) =
        F i k * docChoi A B C (k, j) (i, l) := by
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => by simp [ha]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [h_term1, h_term2]
    have hki : k ≠ i := Ne.symm hik
    by_cases h_ik : j = i ∧ l = k
    · rcases h_ik with ⟨hj, hl⟩
      rw [hj, hl]
      have hev1 : docChoi A B C (i, i) (k, k) = B i k := by simp [docChoi, hik]
      have hev2 : docChoi A B C (k, i) (i, k) = C k i := by simp [docChoi, hki]
      have hev3 : docChoi (A * D) (docComposeH A B C D E F) (docComposeK A B C D E F) (i, i) (k, k) =
          E i k * B i k + F i k * C k i := by
        simp [docChoi, docComposeH, hik]; ring
      rw [hev1, hev2, hev3]
    · by_cases h_ki : j = k ∧ l = i
      · rcases h_ki with ⟨hj, hl⟩
        rw [hj, hl]
        have hev1 : docChoi A B C (i, k) (k, i) = C i k := by simp [docChoi, hik]
        have hev2 : docChoi A B C (k, k) (i, i) = B k i := by simp [docChoi, hki]
        have hev3 : docChoi (A * D) (docComposeH A B C D E F) (docComposeK A B C D E F) (i, k) (k, i) =
            E i k * C i k + F i k * B k i := by
          simp [docChoi, docComposeK, hik]; ring
        rw [hev1, hev2, hev3]
      · have hev1 : docChoi A B C (i, j) (k, l) = 0 := by
          simp only [docChoi, Matrix.of_apply]
          rw [ite_eq_right (fun h => hik h.1),
              ite_eq_right (fun h => h_ik ⟨h.1.symm, h.2.1.symm⟩),
              ite_eq_right (fun h => h_ki ⟨h.2.1, h.1.symm⟩)]
        have hev2 : docChoi A B C (k, j) (i, l) = 0 := by
          simp only [docChoi, Matrix.of_apply]
          rw [ite_eq_right (fun h => hki h.1),
              ite_eq_right (fun h => h_ki ⟨h.1.symm, h.2.1.symm⟩),
              ite_eq_right (fun h => h_ik ⟨h.2.1, h.1.symm⟩)]
        have hev3 : docChoi (A * D) (docComposeH A B C D E F) (docComposeK A B C D E F) (i, j) (k, l) = 0 := by
          simp only [docChoi, Matrix.of_apply]
          rw [ite_eq_right (fun h => hik h.1),
              ite_eq_right (fun h => h_ik ⟨h.1.symm, h.2.1.symm⟩),
              ite_eq_right (fun h => h_ki ⟨h.2.1, h.1.symm⟩)]
        rw [hev1, hev2, hev3]
        ring

/-- Trace-preservation characterization for `docChoi A B C`: column sums of `A` equal `1`. -/
theorem docChoi_isTracePreserving_iff {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) :
    IsTracePreserving (docChoi A B C) ↔ ∀ i : Fin d, ∑ j : Fin d, A j i = 1 := by
  constructor
  · intro h i
    simpa [IsTracePreserving, docChoi] using h i i
  · intro h i k
    by_cases hik : i = k
    · subst hik
      simpa [docChoi] using h i
    · rw [ite_eq_right hik]
      apply Finset.sum_eq_zero
      intro j _
      simp only [docChoi, Matrix.of_apply]
      rw [ite_eq_right (fun hc => hik hc.1),
          ite_eq_right (fun hc => hik (hc.1.trans hc.2.1.symm)),
          ite_eq_right (fun hc => hik (hc.1.trans hc.2.1))]

/-- Helper: positive semidefiniteness of a `2 × 2` Hermitian pair quadratic form in `ℂ`. -/
private lemma pair_quad_nonneg {a b : ℝ} {c x y : ℂ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ‖c‖ ^ 2 ≤ a * b) :
    (0 : ℂ) ≤ star x * (a : ℂ) * x + star y * (b : ℂ) * y +
      star x * c * y + star y * star c * x := by
  rw [RCLike.nonneg_iff]
  have him :
      RCLike.im (star x * (a : ℂ) * x + star y * (b : ℂ) * y +
        star x * c * y + star y * star c * x) = 0 := by
    simp [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  refine ⟨?_, him⟩
  have hre :
      RCLike.re (star x * (a : ℂ) * x + star y * (b : ℂ) * y +
        star x * c * y + star y * star c * x) =
      a * (x.re ^ 2 + x.im ^ 2) + b * (y.re ^ 2 + y.im ^ 2) +
        2 * (c.re * (x.re * y.re + x.im * y.im) - c.im * (x.re * y.im - x.im * y.re)) := by
    simp [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hre]
  have hnorm_c : c.re ^ 2 + c.im ^ 2 = ‖c‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  by_cases ha0 : a = 0
  · subst ha0
    have hc0 : c.re ^ 2 + c.im ^ 2 ≤ 0 := by linarith
    have hcre : c.re = 0 := by nlinarith
    have hcim : c.im = 0 := by nlinarith
    rw [hcre, hcim]
    nlinarith [sq_nonneg y.re, sq_nonneg y.im]
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hprod :
        0 ≤ a * (a * (x.re ^ 2 + x.im ^ 2) + b * (y.re ^ 2 + y.im ^ 2) +
          2 * (c.re * (x.re * y.re + x.im * y.im) - c.im * (x.re * y.im - x.im * y.re))) := by
      have hid :
          a * (a * (x.re ^ 2 + x.im ^ 2) + b * (y.re ^ 2 + y.im ^ 2) +
            2 * (c.re * (x.re * y.re + x.im * y.im) - c.im * (x.re * y.im - x.im * y.re))) =
          (a * x.re + c.re * y.re - c.im * y.im) ^ 2 +
          (a * x.im + c.re * y.im + c.im * y.re) ^ 2 +
          (a * b - (c.re ^ 2 + c.im ^ 2)) * (y.re ^ 2 + y.im ^ 2) := by
        ring
      rw [hid]
      have hdet : 0 ≤ a * b - (c.re ^ 2 + c.im ^ 2) := by linarith
      positivity
    exact nonneg_of_mul_nonneg_right hprod hapos

/-- Exact positive-semidefiniteness characterization for `docChoi A B C` under
`HasCommonDiag A B C`. -/
theorem docChoi_posSemidef_iff {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (hABC : HasCommonDiag A B C) :
    (docChoi A B C).PosSemidef ↔
    (∀ i j : Fin d, 0 ≤ A j i) ∧
    B.PosSemidef ∧
    C.IsHermitian ∧
    (∀ i k : Fin d, i ≠ k → ‖C i k‖ ^ 2 ≤ (A i k).re * (A k i).re) := by
  constructor
  · intro h_psd
    have hA_nonneg : ∀ i j : Fin d, 0 ≤ A j i := by
      intro i j
      simpa [docChoi] using h_psd.diag_nonneg (i := (i, j))
    have hB_psd : B.PosSemidef := by
      let emb : Fin d → Fin d × Fin d := fun i => (i, i)
      have hsub : (docChoi A B C).submatrix emb emb = B := by
        ext i k
        simp only [Matrix.submatrix_apply, emb, docChoi, Matrix.of_apply]
        by_cases hik : i = k
        · subst hik
          simp [hABC.1 i]
        · simp [hik]
      rw [← hsub]
      exact h_psd.submatrix emb
    have hC_herm : C.IsHermitian := by
      ext i k
      simp only [Matrix.conjTranspose_apply]
      by_cases hik : i = k
      · subst hik
        rw [hABC.2 i]
        simpa [docChoi, Matrix.conjTranspose_apply] using
          congr_fun (congr_fun h_psd.isHermitian (i, i)) (i, i)
      · have h_entry := congr_fun (congr_fun h_psd.isHermitian (i, k)) (k, i)
        have hki : k ≠ i := Ne.symm hik
        simpa [docChoi, Matrix.conjTranspose_apply, hik, hki] using h_entry
    have h_pair : ∀ i k : Fin d, i ≠ k → ‖C i k‖ ^ 2 ≤ (A i k).re * (A k i).re := by
      intro i k hik
      let f : Fin 2 → Fin d × Fin d := fun m => if m = 0 then (i, k) else (k, i)
      have hM2_psd : ((docChoi A B C).submatrix f f).PosSemidef := h_psd.submatrix f
      have hdet_nonneg : (0 : ℂ) ≤ ((docChoi A B C).submatrix f f).det := hM2_psd.det_nonneg
      have h00 : ((docChoi A B C).submatrix f f) 0 0 = A k i := by
        simp [f, docChoi]
      have h11 : ((docChoi A B C).submatrix f f) 1 1 = A i k := by
        simp [f, docChoi]
      have h01 : ((docChoi A B C).submatrix f f) 0 1 = C i k := by
        simp [f, docChoi, hik]
      have h10 : ((docChoi A B C).submatrix f f) 1 0 = star (C i k) := by
        have hc : C k i = star (C i k) := by
          simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hC_herm k) i).symm
        simp [f, docChoi, hik, Ne.symm hik, hc]
      rw [Matrix.det_fin_two, h00, h11, h01, h10] at hdet_nonneg
      have hre := (RCLike.nonneg_iff.mp hdet_nonneg).1
      have hAim_ki : (A k i).im = 0 := (RCLike.nonneg_iff.mp (hA_nonneg i k)).2
      have hAim_ik : (A i k).im = 0 := (RCLike.nonneg_iff.mp (hA_nonneg k i)).2
      have hmul_c : C i k * star (C i k) = ((‖C i k‖ ^ 2 : ℝ) : ℂ) := by
        have h := Complex.mul_conj' (C i k)
        rw [← Complex.star_def] at h
        exact_mod_cast h
      rw [hmul_c] at hre
      simp only [RCLike.re_to_complex, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        hAim_ki, hAim_ik, mul_zero, sub_zero] at hre
      linarith
    exact ⟨hA_nonneg, hB_psd, hC_herm, h_pair⟩
  · rintro ⟨hA_nonneg, hB_psd, hC_herm, h_pair⟩
    have hA_self : ∀ i j : Fin d, star (A j i) = A j i := by
      intro i j
      have him : (A j i).im = 0 := (RCLike.nonneg_iff.mp (hA_nonneg i j)).2
      apply Complex.ext
      · simp
      · simp [him]
    have h_herm : (docChoi A B C).IsHermitian := by
      ext ⟨i, j⟩ ⟨k, l⟩
      simp only [Matrix.conjTranspose_apply, docChoi, Matrix.of_apply]
      by_cases h1 : i = k ∧ j = l
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hA_self i j]
      · by_cases h2 : i = j ∧ k = l ∧ i ≠ k
        · rcases h2 with ⟨rfl, rfl, hik⟩
          have hb : star (B k i) = B i k := by
            simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hB_psd.isHermitian i) k
          simp [hik, Ne.symm hik, hb]
        · by_cases h3 : i = l ∧ j = k ∧ i ≠ k
          · rcases h3 with ⟨hil, hjk, hik⟩
            rw [← hil, hjk]
            have hc : star (C k i) = C i k := by
              simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hC_herm i) k
            have hn0 : ¬ (k = i ∧ i = k) := fun h => hik h.2
            have hn2 : ¬ (k = i ∧ i = k ∧ k ≠ i) := fun h => hik h.2.1
            have hp3 : k = k ∧ i = i ∧ k ≠ i := ⟨rfl, rfl, Ne.symm hik⟩
            have hn0' : ¬ (i = k ∧ k = i) := fun h => hik h.1
            have hn2' : ¬ (i = k ∧ k = i ∧ i ≠ k) := fun h => hik h.1
            have hp3' : i = i ∧ k = k ∧ i ≠ k := ⟨rfl, rfl, hik⟩
            rw [ite_eq_right hn0, ite_eq_right hn2, ite_eq_left hp3, hc,
                ite_eq_right hn0', ite_eq_right hn2', ite_eq_left hp3']
          · rw [ite_eq_right (fun hc => h1 ⟨hc.1.symm, hc.2.symm⟩),
                ite_eq_right (fun hc => h2 ⟨hc.2.1, hc.1, hc.2.2.symm⟩),
                ite_eq_right (fun hc => h3 ⟨hc.2.1.symm, hc.1.symm, hc.2.2.symm⟩),
                star_zero,
                ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h_herm fun ξ => ?_
    let u : Fin d → ℂ := fun i => ξ (i, i)
    -- Split quadratic form into diagonal subspace {i = j} and off-diagonal pairs {i ≠ j}
    have h_split :
        star ξ ⬝ᵥ (docChoi A B C *ᵥ ξ) =
        star u ⬝ᵥ (B *ᵥ u) +
        (1 / 2 : ℂ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          (star (ξ (i, j)) * A j i * ξ (i, j) +
           star (ξ (j, i)) * A i j * ξ (j, i) +
           star (ξ (i, j)) * C i j * ξ (j, i) +
           star (ξ (j, i)) * star (C i j) * ξ (i, j)) := by
      -- Evaluate inner mulVec at each (i, j)
      have h_row : ∀ i j : Fin d,
          (docChoi A B C *ᵥ ξ) (i, j) =
          if i = j then ∑ k : Fin d, B i k * ξ (k, k)
          else A j i * ξ (i, j) + C i j * ξ (j, i) := by
        intro i j
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · by_cases hik : i = k
            · subst hik; simp [docChoi, hABC.1 i]
            · simp [docChoi, hik]
          · intro l _ hlk
            have h0 : docChoi A B C (i, i) (k, l) = 0 := by
              simp only [docChoi, Matrix.of_apply]
              rw [ite_eq_right (by rintro ⟨rfl, rfl⟩; exact hlk rfl),
                  ite_eq_right (fun hc => hlk hc.2.1.symm),
                  ite_eq_right (by rintro ⟨rfl, rfl, _⟩; exact hlk rfl)]
            rw [h0, zero_mul]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        · rw [ite_eq_right hij]
          have h_term : ∀ k l : Fin d,
              docChoi A B C (i, j) (k, l) * ξ (k, l) =
              (if k = i ∧ l = j then A j i * ξ (i, j) else 0) +
              (if k = j ∧ l = i then C i j * ξ (j, i) else 0) := by
            intro k l
            simp only [docChoi, Matrix.of_apply]
            by_cases hk1 : k = i ∧ l = j
            · rcases hk1 with ⟨hk, hl⟩
              rw [hk, hl]
              have hn : ¬ (i = j ∧ j = i) := fun hc => hij hc.1
              rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right hn, add_zero]
            · by_cases hk2 : k = j ∧ l = i
              · rcases hk2 with ⟨hk, hl⟩
                rw [hk, hl]
                have hn1 : ¬ (i = j ∧ j = i) := fun hc => hij hc.1
                have hn2 : ¬ (i = j ∧ j = i ∧ i ≠ j) := fun hc => hij hc.1
                have hp3 : i = i ∧ j = j ∧ i ≠ j := ⟨rfl, rfl, hij⟩
                have hn1' : ¬ (j = i ∧ i = j) := fun hc => hij hc.2
                rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_left hp3,
                    ite_eq_right hn1', ite_eq_left ⟨rfl, rfl⟩, zero_add]
              · rw [ite_eq_right (fun hc => hk1 ⟨hc.1.symm, hc.2.symm⟩),
                    ite_eq_right (fun hc => hij hc.1),
                    ite_eq_right (fun hc => hk2 ⟨hc.2.1.symm, hc.1.symm⟩),
                    ite_eq_right hk1, ite_eq_right hk2, zero_mul, add_zero]
          simp_rw [h_term, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single j]
              · simp
              · intro l _ hl; simp [hl]
              · intro hj; exact absurd (Finset.mem_univ j) hj
            · intro k _ hk; exact Finset.sum_eq_zero fun l _ => by simp [hk]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · rw [Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single i]
              · simp
              · intro l _ hl; simp [hl]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            · intro k _ hk; exact Finset.sum_eq_zero fun l _ => by simp [hk]
            · intro hj; exact absurd (Finset.mem_univ j) hj
      simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, h_row]
      -- Split j = i vs j ∈ univ.erase i
      have h_inner_split : ∀ i : Fin d,
          (∑ j : Fin d, star (ξ (i, j)) *
            (if i = j then ∑ k : Fin d, B i k * ξ (k, k) else A j i * ξ (i, j) + C i j * ξ (j, i))) =
          star (u i) * (B *ᵥ u) i +
          ∑ j ∈ Finset.univ.erase i,
            (star (ξ (i, j)) * A j i * ξ (i, j) + star (ξ (i, j)) * C i j * ξ (j, i)) := by
        intro i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        · simp [u, Matrix.mulVec, dotProduct]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          rw [ite_eq_right hij]
          ring
      simp_rw [h_inner_split]
      rw [Finset.sum_add_distrib]
      congr 1
      -- Symmetrize the double sum over i ≠ j with its (j, i)-swapped copy
      have h_erase_eq : ∀ f : Fin d → Fin d → ℂ,
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, f i j) =
          ∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else f i j := by
        intro f
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [ite_eq_right (Finset.mem_erase.mp hj).1.symm]
      rw [h_erase_eq, h_erase_eq]
      have h_symm :
          (∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℂ) else
            (star (ξ (j, i)) * A i j * ξ (j, i) + star (ξ (j, i)) * star (C i j) * ξ (i, j))) =
          ∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℂ) else
            (star (ξ (i, j)) * A j i * ξ (i, j) + star (ξ (i, j)) * C i j * ξ (j, i)) := by
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          have hc : star (C i j) = C j i := by
            simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hC_herm j) i
          simp [hij, hji, hc]
      have h_sum_split :
          (∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℂ) else
            (star (ξ (i, j)) * A j i * ξ (i, j) + star (ξ (j, i)) * A i j * ξ (j, i) +
             star (ξ (i, j)) * C i j * ξ (j, i) + star (ξ (j, i)) * star (C i j) * ξ (i, j))) =
          (∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℂ) else
            (star (ξ (i, j)) * A j i * ξ (i, j) + star (ξ (i, j)) * C i j * ξ (j, i))) +
          (∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℂ) else
            (star (ξ (j, i)) * A i j * ξ (j, i) + star (ξ (j, i)) * star (C i j) * ξ (i, j))) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [h_sum_split, h_symm]
      ring
    rw [h_split]
    refine add_nonneg (hB_psd.dotProduct_mulVec_nonneg u) ?_
    have hhalf : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
      rw [RCLike.nonneg_iff]
      norm_num
    refine mul_nonneg hhalf (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_)
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hA_ji_eq : A j i = ((A j i).re : ℂ) := by
      have him : (A j i).im = 0 := (RCLike.nonneg_iff.mp (hA_nonneg i j)).2
      exact Complex.ext (by simp) (by simp [him])
    have hA_ij_eq : A i j = ((A i j).re : ℂ) := by
      have him : (A i j).im = 0 := (RCLike.nonneg_iff.mp (hA_nonneg j i)).2
      exact Complex.ext (by simp) (by simp [him])
    rw [hA_ji_eq, hA_ij_eq]
    have ha_re : 0 ≤ (A j i).re := (RCLike.nonneg_iff.mp (hA_nonneg i j)).1
    have hb_re : 0 ≤ (A i j).re := (RCLike.nonneg_iff.mp (hA_nonneg j i)).1
    have hc_le : ‖C i j‖ ^ 2 ≤ (A j i).re * (A i j).re := by
      linarith [h_pair i j hij]
    exact pair_quad_nonneg ha_re hb_re hc_le

/-- Theorem 2(3): Characterization of `IsPPTChannel (docChoi A B C)` under
`HasCommonDiag A B C`. -/
theorem docChoi_isPPTChannel_iff {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (hABC : HasCommonDiag A B C) :
    IsPPTChannel (docChoi A B C) ↔
    (∀ i : Fin d, ∑ j : Fin d, A j i = 1) ∧
    (∀ i j : Fin d, 0 ≤ A j i) ∧
    B.PosSemidef ∧
    C.PosSemidef ∧
    (∀ i k : Fin d, i ≠ k → max (‖B i k‖ ^ 2) (‖C i k‖ ^ 2) ≤ (A i k).re * (A k i).re) := by
  have hACB : HasCommonDiag A C B := ⟨hABC.2, hABC.1⟩
  rw [IsPPTChannel, IsChoiChannel, docChoi_partialTranspose,
    docChoi_posSemidef_iff hABC, docChoi_posSemidef_iff hACB,
    docChoi_isTracePreserving_iff]
  constructor
  · rintro ⟨⟨⟨hA_nonneg, hB_psd, _, hC_pair⟩, h_tp⟩, ⟨_, hC_psd, _, hB_pair⟩⟩
    refine ⟨h_tp, hA_nonneg, hB_psd, hC_psd, fun i k hik => ?_⟩
    exact max_le (hB_pair i k hik) (hC_pair i k hik)
  · rintro ⟨h_tp, hA_nonneg, hB_psd, hC_psd, h_max⟩
    refine ⟨⟨⟨hA_nonneg, hB_psd, hC_psd.isHermitian, fun i k hik => ?_⟩, h_tp⟩,
      ⟨hA_nonneg, hC_psd, hB_psd.isHermitian, fun i k hik => ?_⟩⟩
    · exact le_trans (le_max_right _ _) (h_max i k hik)
    · exact le_trans (le_max_left _ _) (h_max i k hik)

end DOCQuantumChannels
