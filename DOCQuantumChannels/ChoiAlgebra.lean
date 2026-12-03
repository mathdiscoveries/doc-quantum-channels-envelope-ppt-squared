/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DOCQuantumChannels.Defs
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 1: Choi Channel, PPT, and Entanglement-Breaking Composition Algebra

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Establishes:
- Partial-transpose involution and identity-channel properties (`partialTranspose_involutive`,
  `choiId_isTracePreserving`, `choiId_posSemidef`, `choiId_isChoiChannel`,
  `choiCompose_id_left_and_right`).
- **Theorem 1(1):** Closure of `IsTracePreserving`, `Matrix.PosSemidef`, and `IsChoiChannel`
  under `choiCompose`.
- **Theorem 1(2):** Exact intertwining `partialTranspose (choiCompose C_psi C_phi) =
  choiCompose (partialTranspose C_psi) C_phi` and closure of `IsPPTChannel`.
- **Theorem 1(3):** Two-sided ideal property of `IsEntanglementBreaking` under composition
  with quantum channels.
-/

@[expose] public section

namespace DOCQuantumChannels

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

/-- Output partial transposition is an involution on `ChoiMatrix d`. -/
theorem partialTranspose_involutive {d : ℕ} (C : ChoiMatrix d) :
    partialTranspose (partialTranspose C) = C := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [partialTranspose]

/-- The Choi matrix `choiId d` of the identity channel is trace-preserving. -/
theorem choiId_isTracePreserving (d : ℕ) : IsTracePreserving (choiId d) := by
  intro i k
  simp only [choiId, Matrix.of_apply]
  by_cases h : i = k
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j _
    have hnot : ¬ (i = j ∧ k = j) := by
      rintro ⟨rfl, rfl⟩
      exact h rfl
    simp [hnot]

/-- The Choi matrix `choiId d` of the identity channel is positive semidefinite. -/
theorem choiId_posSemidef (d : ℕ) : (choiId d).PosSemidef := by
  let u : Fin d × Fin d → ℂ := fun p => if p.1 = p.2 then 1 else 0
  have heq : choiId d = Matrix.vecMulVec u (star u) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [choiId, u, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]
  rw [heq]
  exact Matrix.posSemidef_vecMulVec_self_star u

/-- The Choi matrix `choiId d` of the identity channel satisfies `IsChoiChannel`. -/
theorem choiId_isChoiChannel (d : ℕ) : IsChoiChannel (choiId d) :=
  ⟨choiId_posSemidef d, choiId_isTracePreserving d⟩

/-- `choiId d` is both a left and a right identity for `choiCompose`. -/
theorem choiCompose_id_left_and_right {d : ℕ} (C : ChoiMatrix d) :
    choiCompose (choiId d) C = C ∧ choiCompose C (choiId d) = C := by
  constructor
  · ext ⟨i, j⟩ ⟨k, l⟩
    simp only [choiCompose, choiId, Matrix.of_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single l]
      · simp
      · intro b _ hb; simp [hb]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [ha]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · ext ⟨i, j⟩ ⟨k, l⟩
    simp only [choiCompose, choiId, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Theorem 1(1a): `choiCompose` preserves `IsTracePreserving`. -/
theorem choiCompose_isTracePreserving {d : ℕ} {C_psi C_phi : ChoiMatrix d}
    (h_psi : IsTracePreserving C_psi) (h_phi : IsTracePreserving C_phi) :
    IsTracePreserving (choiCompose C_psi C_phi) := by
  intro i k
  simp only [choiCompose, Matrix.of_apply]
  have hswap :
      (∑ j : Fin d, ∑ a : Fin d, ∑ b : Fin d, C_phi (i, a) (k, b) * C_psi (a, j) (b, j)) =
      ∑ a : Fin d, ∑ b : Fin d, ∑ j : Fin d, C_phi (i, a) (k, b) * C_psi (a, j) (b, j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hswap]
  have h_inner : ∀ a b : Fin d,
      (∑ x : Fin d, C_phi (i, a) (k, b) * C_psi (a, x) (b, x)) =
      C_phi (i, a) (k, b) * (if a = b then 1 else 0) := by
    intro a b
    rw [← Finset.mul_sum, h_psi a b]
  simp_rw [h_inner]
  have h_collapse : ∀ a : Fin d,
      (∑ b : Fin d, C_phi (i, a) (k, b) * (if a = b then (1 : ℂ) else 0)) =
      C_phi (i, a) (k, a) := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp_rw [h_collapse]
  exact h_phi i k

/-- Theorem 1(1b): `choiCompose` preserves `Matrix.PosSemidef`. -/
theorem choiCompose_posSemidef {d : ℕ} {C_psi C_phi : ChoiMatrix d}
    (h_psi : C_psi.PosSemidef) (h_phi : C_phi.PosSemidef) :
    (choiCompose C_psi C_phi).PosSemidef := by
  have h_herm : (choiCompose C_psi C_phi).IsHermitian := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.conjTranspose_apply, choiCompose, Matrix.of_apply, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h1 : star (C_phi (k, b) (i, a)) = C_phi (i, a) (k, b) := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun h_phi.isHermitian (i, a)) (k, b)
    have h2 : star (C_psi (b, l) (a, j)) = C_psi (a, j) (b, l) := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun h_psi.isHermitian (a, j)) (b, l)
    rw [h1, h2]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h_herm fun ξ => ?_
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h_phi.nonneg
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h_psi.nonneg
  have hX_entry : ∀ u v : Fin d × Fin d, C_phi u v = ∑ m : Fin d × Fin d, star (X m u) * X m v := by
    intro u v
    rw [hX, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
    rfl
  have hY_entry : ∀ u v : Fin d × Fin d, C_psi u v = ∑ n : Fin d × Fin d, star (Y n u) * Y n v := by
    intro u v
    rw [hY, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
    rfl
  let PA := (Fin d × Fin d) × Fin d
  let MN := (Fin d × Fin d) × (Fin d × Fin d)
  let S : MN → ℂ := fun mn =>
    ∑ pa : PA, X mn.1 (pa.1.1, pa.2) * Y mn.2 (pa.2, pa.1.2) * ξ pa.1
  have h_rhs :
      (∑ mn : MN, star (S mn) * S mn) =
      star ξ ⬝ᵥ (choiCompose C_psi C_phi *ᵥ ξ) := by
    have h_sq : ∀ mn : MN,
        star (S mn) * S mn =
        ∑ pa1 : PA, ∑ pa2 : PA,
          star (X mn.1 (pa1.1.1, pa1.2) * Y mn.2 (pa1.2, pa1.1.2) * ξ pa1.1) *
            (X mn.1 (pa2.1.1, pa2.2) * Y mn.2 (pa2.2, pa2.1.2) * ξ pa2.1) := by
      intro mn
      change star (∑ pa : PA, X mn.1 (pa.1.1, pa.2) * Y mn.2 (pa.2, pa.1.2) * ξ pa.1) *
        (∑ pa : PA, X mn.1 (pa.1.1, pa.2) * Y mn.2 (pa.2, pa.1.2) * ξ pa.1) = _
      rw [star_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun pa1 _ => Finset.mul_sum _ _ _
    simp_rw [h_sq]
    rw [Finset.sum_comm]
    have h_swap :
        (∑ pa1 : PA, ∑ mn : MN, ∑ pa2 : PA,
          star (X mn.1 (pa1.1.1, pa1.2) * Y mn.2 (pa1.2, pa1.1.2) * ξ pa1.1) *
            (X mn.1 (pa2.1.1, pa2.2) * Y mn.2 (pa2.2, pa2.1.2) * ξ pa2.1)) =
        ∑ pa1 : PA, ∑ pa2 : PA, ∑ mn : MN,
          star (X mn.1 (pa1.1.1, pa1.2) * Y mn.2 (pa1.2, pa1.1.2) * ξ pa1.1) *
            (X mn.1 (pa2.1.1, pa2.2) * Y mn.2 (pa2.2, pa2.1.2) * ξ pa2.1) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h_swap]
    have h_inner_mn : ∀ (pa1 pa2 : PA),
        (∑ mn : MN,
          star (X mn.1 (pa1.1.1, pa1.2) * Y mn.2 (pa1.2, pa1.1.2) * ξ pa1.1) *
            (X mn.1 (pa2.1.1, pa2.2) * Y mn.2 (pa2.2, pa2.1.2) * ξ pa2.1)) =
        star (ξ pa1.1) * (C_phi (pa1.1.1, pa1.2) (pa2.1.1, pa2.2) *
          C_psi (pa1.2, pa1.1.2) (pa2.2, pa2.1.2) * ξ pa2.1) := by
      intro pa1 pa2
      rw [hX_entry, hY_entry, Fintype.sum_prod_type]
      calc
        ∑ m : Fin d × Fin d, ∑ n : Fin d × Fin d,
            star (X m (pa1.1.1, pa1.2) * Y n (pa1.2, pa1.1.2) * ξ pa1.1) *
              (X m (pa2.1.1, pa2.2) * Y n (pa2.2, pa2.1.2) * ξ pa2.1)
          = ∑ m : Fin d × Fin d, ∑ n : Fin d × Fin d,
              (star (ξ pa1.1) * (star (X m (pa1.1.1, pa1.2)) * X m (pa2.1.1, pa2.2))) *
                ((star (Y n (pa1.2, pa1.1.2)) * Y n (pa2.2, pa2.1.2)) * ξ pa2.1) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by
            simp only [star_mul']; ring
        _ = (∑ m : Fin d × Fin d,
              star (ξ pa1.1) * (star (X m (pa1.1.1, pa1.2)) * X m (pa2.1.1, pa2.2))) *
            (∑ n : Fin d × Fin d,
              (star (Y n (pa1.2, pa1.1.2)) * Y n (pa2.2, pa2.1.2)) * ξ pa2.1) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
        _ = star (ξ pa1.1) *
            ((∑ m : Fin d × Fin d, star (X m (pa1.1.1, pa1.2)) * X m (pa2.1.1, pa2.2)) *
              (∑ n : Fin d × Fin d, star (Y n (pa1.2, pa1.1.2)) * Y n (pa2.2, pa2.1.2)) *
              ξ pa2.1) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
          ring
    simp_rw [h_inner_mn]
    trans (∑ p : Fin d × Fin d, ∑ a : Fin d, ∑ q : Fin d × Fin d, ∑ b : Fin d,
        star (ξ p) * (C_phi (p.1, a) (q.1, b) * C_psi (a, p.2) (b, q.2) * ξ q))
    · rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
        Fintype.sum_prod_type _
    simp only [dotProduct, Matrix.mulVec, choiCompose, Matrix.of_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [← h_rhs]
  exact Finset.sum_nonneg fun mn _ => star_mul_self_nonneg (S mn)

/-- Theorem 1(1): Quantum channels (`IsChoiChannel`) are closed under `choiCompose`. -/
theorem choiCompose_isChoiChannel {d : ℕ} {C_psi C_phi : ChoiMatrix d}
    (h_psi : IsChoiChannel C_psi) (h_phi : IsChoiChannel C_phi) :
    IsChoiChannel (choiCompose C_psi C_phi) :=
  ⟨choiCompose_posSemidef h_psi.1 h_phi.1, choiCompose_isTracePreserving h_psi.2 h_phi.2⟩

/-- Theorem 1(2a): Output partial transposition intertwines directly with `choiCompose`. -/
theorem choiCompose_partialTranspose {d : ℕ} (C_psi C_phi : ChoiMatrix d) :
    partialTranspose (choiCompose C_psi C_phi) =
    choiCompose (partialTranspose C_psi) C_phi := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [partialTranspose, choiCompose]

/-- Theorem 1(2b): PPT quantum channels (`IsPPTChannel`) are closed under `choiCompose`. -/
theorem choiCompose_isPPTChannel {d : ℕ} {C_psi C_phi : ChoiMatrix d}
    (h_psi : IsPPTChannel C_psi) (h_phi : IsPPTChannel C_phi) :
    IsPPTChannel (choiCompose C_psi C_phi) := by
  refine ⟨choiCompose_isChoiChannel h_psi.1 h_phi.1, ?_⟩
  rw [choiCompose_partialTranspose]
  exact choiCompose_posSemidef h_psi.2 h_phi.1.1

/-- Theorem 1(3a): Composing any quantum channel `C_psi` after an entanglement-breaking map `C_phi`
yields an entanglement-breaking map. -/
theorem choiCompose_eb_of_right {d : ℕ} {C_psi C_phi : ChoiMatrix d}
    (h_psi : IsChoiChannel C_psi) (h_phi : IsEntanglementBreaking C_phi) :
    IsEntanglementBreaking (choiCompose C_psi C_phi) := by
  rcases h_phi with ⟨r, P, Q, hPQ, hC_phi⟩
  let Q' : Fin r → Matrix (Fin d) (Fin d) ℂ := fun t =>
    Matrix.of fun j l => ∑ a : Fin d, ∑ b : Fin d, Q t a b * C_psi (a, j) (b, l)
  refine ⟨r, P, Q', fun t => ⟨(hPQ t).1, ?_⟩, ?_⟩
  · have hQ_psd := (hPQ t).2
    have h_herm : (Q' t).IsHermitian := by
      ext j l
      simp only [Q', Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have h1 : star (Q t b a) = Q t a b := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hQ_psd.isHermitian a) b
      have h2 : star (C_psi (b, l) (a, j)) = C_psi (a, j) (b, l) := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun h_psi.1.isHermitian (a, j)) (b, l)
      rw [h1, h2]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h_herm fun w => ?_
    obtain ⟨Z, hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ_psd.nonneg
    have hZ_entry : ∀ a b : Fin d, Q t a b = ∑ m : Fin d, star (Z m a) * Z m b := by
      intro a b
      rw [hZ, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
      rfl
    let ξ : Fin d → (Fin d × Fin d → ℂ) := fun m p => Z m p.1 * w p.2
    have h_rhs :
        (∑ m : Fin d, star (ξ m) ⬝ᵥ (C_psi *ᵥ (ξ m))) =
        star w ⬝ᵥ (Q' t *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ξ]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 :
          (∑ p : Fin d × Fin d, ∑ m : Fin d, ∑ q : Fin d × Fin d,
            star (Z m p.1 * w p.2) * (C_psi p q * (Z m q.1 * w q.2))) =
          ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, ∑ m : Fin d,
            star (Z m p.1 * w p.2) * (C_psi p q * (Z m q.1 * w q.2)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [h1]
      have h2 : ∀ p q : Fin d × Fin d,
          (∑ m : Fin d, star (Z m p.1 * w p.2) * (C_psi p q * (Z m q.1 * w q.2))) =
          star (w p.2) * (Q t p.1 q.1 * C_psi p q * w q.2) := by
        intro p q
        rw [hZ_entry, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by simp only [star_mul']; ring
      simp_rw [h2]
      simp only [Fintype.sum_prod_type, Q', Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      trans (∑ a : Fin d, ∑ l : Fin d, ∑ b : Fin d,
          star (w j) * (Q t a b * C_psi (a, j) (b, l) * w l))
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [← h_rhs]
    exact Finset.sum_nonneg fun m _ => h_psi.1.dotProduct_mulVec_nonneg (ξ m)
  · intro i j k l
    simp only [choiCompose, Q', Matrix.of_apply]
    simp_rw [hC_phi, Finset.sum_mul, Finset.mul_sum]
    trans (∑ a : Fin d, ∑ t : Fin r, ∑ b : Fin d, P t i k * Q t a b * C_psi (a, j) (b, l))
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by ring

/-- Theorem 1(3b): Composing an entanglement-breaking map `C_psi` after any quantum channel `C_phi`
yields an entanglement-breaking map. -/
theorem choiCompose_eb_of_left {d : ℕ} {C_psi C_phi : ChoiMatrix d}
    (h_psi : IsEntanglementBreaking C_psi) (h_phi : IsChoiChannel C_phi) :
    IsEntanglementBreaking (choiCompose C_psi C_phi) := by
  rcases h_psi with ⟨r, P, Q, hPQ, hC_psi⟩
  let P' : Fin r → Matrix (Fin d) (Fin d) ℂ := fun t =>
    Matrix.of fun i k => ∑ a : Fin d, ∑ b : Fin d, C_phi (i, a) (k, b) * P t a b
  refine ⟨r, P', Q, fun t => ⟨?_, (hPQ t).2⟩, ?_⟩
  · have hP_psd := (hPQ t).1
    have h_herm : (P' t).IsHermitian := by
      ext i k
      simp only [P', Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have h1 : star (C_phi (k, b) (i, a)) = C_phi (i, a) (k, b) := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun h_phi.1.isHermitian (i, a)) (k, b)
      have h2 : star (P t b a) = P t a b := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hP_psd.isHermitian a) b
      rw [h1, h2]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h_herm fun w => ?_
    obtain ⟨Z, hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP_psd.nonneg
    have hZ_entry : ∀ a b : Fin d, P t a b = ∑ m : Fin d, star (Z m a) * Z m b := by
      intro a b
      rw [hZ, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
      rfl
    let ξ : Fin d → (Fin d × Fin d → ℂ) := fun m p => Z m p.2 * w p.1
    have h_rhs :
        (∑ m : Fin d, star (ξ m) ⬝ᵥ (C_phi *ᵥ (ξ m))) =
        star w ⬝ᵥ (P' t *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ξ]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 :
          (∑ p : Fin d × Fin d, ∑ m : Fin d, ∑ q : Fin d × Fin d,
            star (Z m p.2 * w p.1) * (C_phi p q * (Z m q.2 * w q.1))) =
          ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, ∑ m : Fin d,
            star (Z m p.2 * w p.1) * (C_phi p q * (Z m q.2 * w q.1)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [h1]
      have h2 : ∀ p q : Fin d × Fin d,
          (∑ m : Fin d, star (Z m p.2 * w p.1) * (C_phi p q * (Z m q.2 * w q.1))) =
          star (w p.1) * (C_phi p q * P t p.2 q.2 * w q.1) := by
        intro p q
        rw [hZ_entry, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by simp only [star_mul']; ring
      simp_rw [h2]
      simp only [Fintype.sum_prod_type, P', Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [← h_rhs]
    exact Finset.sum_nonneg fun m _ => h_phi.1.dotProduct_mulVec_nonneg (ξ m)
  · intro i j k l
    simp only [choiCompose, P', Matrix.of_apply]
    simp_rw [hC_psi, Finset.mul_sum, Finset.sum_mul]
    trans (∑ a : Fin d, ∑ t : Fin r, ∑ b : Fin d, C_phi (i, a) (k, b) * (P t a b * Q t j l))
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by ring

end DOCQuantumChannels
