/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GenusOneFieldEquiv
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.TwoPointDivisorRatios

/-!
# Reconstruction from the two-point generalized Jacobian

The two missing points need not be ordered in advance. After choosing
one order, use the same order on the target via the given place map.
-/

public section

namespace AlgebraicCurve.Modulus

open Divisor

variable {K F G : Type*} [Field K] [Field F] [Field G]
  [Algebra K F] [Algebra K G]

private theorem eq_twoPoint_of_reduced {m : Modulus K F}
    (hm : ∀ v, m v ≠ 0 → m v = 1) {p q : Place K F} (hpq : p ≠ q)
    (hh : ∀ v, m v ≠ 0 ↔ v = p ∨ v = q) : m = twoPoint p q := by
  apply Finsupp.ext
  intro v
  by_cases hv : m v = 0
  · rw [hv]
    exact (show twoPoint p q v = 0 from by
      by_contra h
      exact (hh v).mpr (twoPoint_support_cases p q v h) hv).symm
  rw [hm v hv]
  rcases (hh v).mp hv with rfl | rfl
  · exact (twoPoint_apply_left _ _ hpq).symm
  · exact (twoPoint_apply_right _ _ hpq).symm

variable [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K G]
  [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K G]

/-- A matching of the generalized Abel classes for a reduced modulus
of size two identifies the genus-one fields with all place orders. -/
theorem exists_semilinear_of_two_point_abel
    (hg : genusFF K F = 1) (hg' : genusFF K G = 1)
    (e : Place K F ≃ Place K G)
    (hpr : ∀ A : Divisor K F, IsPrincipal (Finsupp.domCongr e A) ↔ A.IsPrincipal)
    (m : Modulus K F) (n : Modulus K G) (hc : m.support.card = 2)
    (hm : ∀ v, m v ≠ 0 → m v = 1) (hn : ∀ v, n v ≠ 0 → n v = 1)
    (hs : ∀ v, e v ∈ n.support ↔ v ∈ m.support)
    (φ : m.ClassGroupZero ≃+ n.ClassGroupZero)
    (hk : ∀ z, n.toPic0 (φ z) = 0 ↔ m.toPic0 z = 0)
    (u : Place K F) (hu : m u = 0) (hu' : n (e u) = 0)
    (du : u.deg = 1) (du' : (e u).deg = 1)
    (he : ∀ v, m v = 0 → φ (m.classAbel u hu du v) = n.classAbel (e u) hu' du' (e v)) :
    ∃ (σ : K ≃+* K) (ψ : F ≃+* G),
      (∀ a : K, ψ (algebraMap K F a) = algebraMap K G (σ a)) ∧
      ∀ v f, (e v).ord (ψ f) = v.ord f := by
  classical
  obtain ⟨p, q, hpq, hcard⟩ := Finset.card_eq_two.mp hc
  have h (v : Place K F) : m v ≠ 0 ↔ v = p ∨ v = q := by
    rw [← Finsupp.mem_support_iff, hcard, Finset.mem_insert, Finset.mem_singleton]
  have h₁ := eq_twoPoint_of_reduced hm hpq h
  have h₂ := eq_twoPoint_of_reduced hn (e.injective.ne hpq) (by
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [← Finsupp.mem_support_iff, hs, Finsupp.mem_support_iff, h,
      e.injective.eq_iff, e.injective.eq_iff])
  subst m n
  have hr (v : Place K F) := v.isRational_iff_deg_eq_one.mpr
    (IsCurveOver.deg_eq_one_of_isAlgClosed v)
  have ht (v : Place K G) := v.isRational_iff_deg_eq_one.mpr
    (IsCurveOver.deg_eq_one_of_isAlgClosed v)
  have hρ := matchesNormalizedValues_of_classAbel e hpq (hr p) (hr q) (ht _) (ht _)
    φ hk u hu hu' du du' he
  obtain ⟨σ, ψ, -, hψ⟩ := hρ.exists_semilinear_of_genus_one hpr hg hg' hpq
  exact ⟨σ, ψ, hψ⟩

end AlgebraicCurve.Modulus
