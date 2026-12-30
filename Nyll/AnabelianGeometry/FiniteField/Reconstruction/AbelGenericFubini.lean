/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGenericCharacters
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTensorCharacters

/-! # Interchanging generic quantifiers on constructible conditions -/

@[expose] public section

namespace AlgebraicCurve.Constructible

open Filter Algebra.TensorProduct
open scoped TensorProduct

variable {K A B I J : Type*} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B]

/-- Specialization in the first variable. -/
noncomputable def evalLeft (x : A →ₐ[K] K) : A ⊗[K] B →ₐ[K] B :=
  lift ((Algebra.ofId K B).comp x) (AlgHom.id K B) (fun _ _ => Commute.all _ _)

/-- Specialization in the second variable. -/
noncomputable def evalRight (y : B →ₐ[K] K) : A ⊗[K] B →ₐ[K] A :=
  lift (AlgHom.id K A) ((Algebra.ofId K A).comp y) (fun _ _ => Commute.all _ _)

theorem pair_evalLeft (x : A →ₐ[K] K) (y : B →ₐ[K] K) :
    y.comp (evalLeft x) = pair x y := by
  apply Algebra.TensorProduct.ext'
  intro a b
  change y (algebraMap K B (x a) * b) = x a * y b
  rw [map_mul, y.commutes, Algebra.algebraMap_self_apply]

theorem pair_evalRight (x : A →ₐ[K] K) (y : B →ₐ[K] K) :
    x.comp (evalRight y) = pair x y := by
  apply Algebra.TensorProduct.ext'
  intro a b
  change x (a * algebraMap K A (y b)) = x a * y b
  rw [map_mul, x.commutes, Algebra.algebraMap_self_apply]

variable {x : I → A →ₐ[K] K} {y : J → B →ₐ[K] K} {l : Filter I} {m : Filter J}

theorem Generic.row (hy : Generic y m) (a : A ⊗[K] B) (i : I) (j : J)
    (h : box x y (i, j) a ≠ 0) : ∀ᶠ k in m, box x y (i, k) a ≠ 0 := by
  have he (k : J) : box x y (i, k) a = y k (evalLeft (x i) a) :=
    DFunLike.congr_fun (pair_evalLeft (x i) (y k)).symm a
  rw [he] at h
  exact (hy _ j h).mono fun k hk => (he k).trans_ne hk

theorem Generic.col (hx : Generic x l) (a : A ⊗[K] B) (i : I) (j : J)
    (h : box x y (i, j) a ≠ 0) : ∀ᶠ k in l, box x y (k, j) a ≠ 0 := by
  have he (k : I) : box x y (k, j) a = x k (evalRight (y j) a) :=
    DFunLike.congr_fun (pair_evalRight (x k) (y j)).symm a
  rw [he] at h
  exact (hx _ i h).mono fun k hk => (he k).trans_ne hk

theorem Generic.curry (hx : Generic x l) (hy : Generic y m) :
    Generic (box x y) (l.curry m) := by
  rintro a ⟨i, j⟩ h
  exact eventually_curry_iff.mpr ((hx.col a i j h).mono fun k hk => hy.row a k j hk)

theorem Generic.curry_swap (hx : Generic x l) (hy : Generic y m) :
    Generic (box x y) (map Prod.swap (m.curry l)) := by
  rintro a ⟨i, j⟩ h
  exact eventually_map.mpr (eventually_curry_iff.mpr
    ((hy.row a i j h).mono fun k hk => hx.col a i k hk))

/-- The order of generic quantifiers may be exchanged for geometric conditions.
No assertion of this form is needed for an abstract point permutation. -/
theorem Family.eventually_swap [l.NeBot] [m.NeBot] {p : I × J → Prop}
    (h : Family (box x y) p) (hx : Generic x l) (hy : Generic y m) :
    (∀ᶠ i in l, ∀ᶠ j in m, p (i, j)) ↔ ∀ᶠ j in m, ∀ᶠ i in l, p (i, j) := by
  obtain ⟨b, hb⟩ := h.generic_value
  have h₁ := eventually_congr (hb _ (hx.curry hy))
  have h₂ := eventually_congr (hb _ (hx.curry_swap hy))
  simp only [eventually_curry_iff, eventually_const] at h₁
  simp only [eventually_map, eventually_curry_iff, eventually_const] at h₂
  exact h₁.trans h₂.symm

end AlgebraicCurve.Constructible
