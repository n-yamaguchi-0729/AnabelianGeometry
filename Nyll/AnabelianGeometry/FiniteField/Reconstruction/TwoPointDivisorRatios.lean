/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDivisorTransport
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.TwoPointBoundaryTransport
public import Nyll.JacobianVarieties.Generalized.ModulusClassUniversality

/-!
# Recovering values of normalized functions from their divisors

The Abel correspondence for the open curve compares functions with
the same orders at corresponding places. Each function is normalized
by requiring value one at the second mark.
-/

@[expose] public section

namespace AlgebraicCurve.Modulus

variable {K F G : Type*} [Field K] [Field F] [Field G] [Algebra K F] [Algebra K G]
  {p q : Place K F}

/-- Recovery of the first residue after normalizing at a second place. -/
def MatchesNormalizedValues (e : Place K F ≃ Place K G) (p q : Place K F)
    (ρ : K ≃* K) : Prop :=
  ∀ (f : F) (g : G) (a b : K), a ≠ 0 → b ≠ 0 →
    p.HasValue f a → q.HasValue f 1 → (e p).HasValue g b → (e q).HasValue g 1 →
    (∀ v, (e v).ord g = v.ord f) → ρ a = b

private theorem twoPoint_mem_awayUnits_of_hasValue {a : K} {f : F}
    (ha : a ≠ 0) (hf : p.HasValue f a) (h : q.HasValue f 1) :
    Units.mk0 f (hf.ne_zero ha) ∈ (twoPoint p q).awayUnits := by
  intro v hv
  rcases twoPoint_support_cases _ _ _ hv with rfl | rfl
  · exact hf.ord_eq_zero ha
  · exact h.ord_eq_zero one_ne_zero

variable [HasPrincipalDivisors K F] [HasPrincipalDivisors K G]

/-- The pointed Abel condition between the open curves gives the full
comparison of multiplicative coordinates on the two-point kernels. -/
theorem matchesNormalizedValues_of_classAbel
    (e : Place K F ≃ Place K G) (hpq : p ≠ q)
    (hp : p.IsRational) (hq : q.IsRational) (hr : (e p).IsRational) (hs : (e q).IsRational)
    (φ : (twoPoint p q).ClassGroupZero ≃+ (twoPoint (e p) (e q)).ClassGroupZero)
    (h : ∀ z, (twoPoint (e p) (e q)).toPic0 (φ z) = 0 ↔ (twoPoint p q).toPic0 z = 0)
    (u : Place K F) (hu : twoPoint p q u = 0) (hu' : twoPoint (e p) (e q) (e u) = 0)
    (du : u.deg = 1) (du' : (e u).deg = 1)
    (he : ∀ v, twoPoint p q v = 0 → φ ((twoPoint p q).classAbel u hu du v) =
      (twoPoint (e p) (e q)).classAbel (e u) hu' du' (e v)) :
    MatchesNormalizedValues e p q
      (twoPointScalarTransport hpq (e.injective.ne hpq) hp hq hr hs φ h) := by
  intro f g a b ha hb hf hf' hg hg' hord
  let x : (twoPoint p q).awayUnits :=
    ⟨Units.mk0 f (hf.ne_zero ha), twoPoint_mem_awayUnits_of_hasValue ha hf hf'⟩
  let y : (twoPoint (e p) (e q)).awayUnits :=
    ⟨Units.mk0 g (hg.ne_zero hb), twoPoint_mem_awayUnits_of_hasValue hb hg hg'⟩
  have hxy : Finsupp.domCongr e ((twoPoint p q).unitDivisor x).val =
      ((twoPoint (e p) (e q)).unitDivisor y).val := by
    ext w
    obtain ⟨v, rfl⟩ := e.surjective w
    change ((twoPoint p q).unitDivisor x).val (e.symm (e v)) = _
    rw [e.symm_apply_apply, unitDivisor_apply, unitDivisor_apply]
    exact (hord v).symm
  have he' (v) : φ ((twoPoint p q).classAbel u hu du v) =
      (twoPoint (e p) (e q)).classAbel (e u) hu' du' (e v) := by
    by_cases hv : twoPoint p q v = 0
    · exact he v hv
    have hv' : twoPoint (e p) (e q) (e v) ≠ 0 := by
      rcases twoPoint_support_cases _ _ _ hv with rfl | rfl
      · rw [twoPoint_apply_left _ _ (e.injective.ne hpq)]
        exact one_ne_zero
      · rw [twoPoint_apply_right _ _ (e.injective.ne hpq)]
        exact one_ne_zero
    rw [classAbel_of_mem_modulus _ _ _ _ _ hv, map_zero, classAbel_of_mem_modulus _ _ _ _ _ hv']
  have hz := Divisor.evaluation_domCongr e _ _ φ he' ((twoPoint p q).unitDivisor x).val
  rw [hxy, evaluation_classAbel_degreeZero, evaluation_classAbel_degreeZero] at hz
  have hr' := twoPointScalarTransport_ratio hpq (e.injective.ne hpq) hp hq hr hs φ h
    x y (Units.mk0 a ha) 1 (Units.mk0 b hb) 1 hf hf' hg hg' hz.symm
  change twoPointScalarTransport hpq (e.injective.ne hpq) hp hq hr hs φ h (1 / a) = 1 / b at hr'
  rw [one_div, one_div, map_inv₀, inv_inj] at hr'
  exact hr'

end AlgebraicCurve.Modulus
