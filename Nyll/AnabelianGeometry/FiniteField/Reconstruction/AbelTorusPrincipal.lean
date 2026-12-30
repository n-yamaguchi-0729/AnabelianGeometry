/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTorusQuotient
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDivisorTransport
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Nyll.JacobianVarieties.Generalized.ModulusClassUniversality

/-! # Transport of boundary values of principal divisors -/

@[expose] public section

namespace AlgebraicCurve.Modulus

variable {K F G I J A : Type*} [Field K] [Field F] [Field G] [Algebra K F] [Algebra K G]
  [CommGroup A]

/-- Matching principal divisors off the boundary have corresponding residue classes. -/
def BoundaryTransport (e : Place K F ≃ Place K G) (P : I → Place K F) (Q : J → Place K G)
    (q : (I → Kˣ) →* A) (p : (J → Kˣ) →* A) : Prop :=
  ∀ (f : F) (g : G) (z : I → Kˣ) (y : J → Kˣ), f ≠ 0 → g ≠ 0 →
    (∀ v, (e v).ord g = v.ord f) → (∀ i, (P i).HasValue f (z i : K)) →
    (∀ j, (Q j).HasValue g (y j : K)) → q z = p y

/-- The comparison of boundary values can be read in either direction. -/
theorem BoundaryTransport.symm {e : Place K F ≃ Place K G} {P : I → Place K F}
    {Q : J → Place K G} {q : (I → Kˣ) →* A} {p : (J → Kˣ) →* A}
    (h : BoundaryTransport e P Q q p) : BoundaryTransport e.symm Q P p q := by
  intro g f y z hg hf hfg hy hz
  refine (h f g z y hf hg (fun v => ?_) hz hy).symm
  rw [← hfg, e.symm_apply_apply]

variable [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K G]

/-- For a reduced modulus the pointed Abel comparison transports exactly
the classes of evaluations at the boundary. -/
theorem boundaryTransport_of_classAbel (m : Modulus K F) (n : Modulus K G)
    (hm : ∀ v, m v ≠ 0 → m v = 1) (hn : ∀ w, n w ≠ 0 → n w = 1)
    (e : Place K F ≃ Place K G) (hs : ∀ v, n (e v) = 0 ↔ m v = 0)
    (φ : m.ClassGroupZero ≃+ n.ClassGroupZero)
    (h : ∀ z, n.toPic0 (φ z) = 0 ↔ m.toPic0 z = 0)
    (u : Place K F) (hu : m u = 0) (hu' : n (e u) = 0) (du : u.deg = 1)
    (du' : (e u).deg = 1)
    (he : ∀ v, m v = 0 → φ (m.classAbel u hu du v) = n.classAbel (e u) hu' du' (e v)) :
    ∃ χ : Multiplicative m.toPic0.ker ≃* Multiplicative n.toPic0.ker,
      (∀ z, (χ z).toAdd.val = φ z.toAdd.val) ∧
      BoundaryTransport e (fun i : ↥m.support => i.val) (fun j : ↥n.support => j.val)
        (χ.toMonoidHom.comp (m.torusProjection hm)) (n.torusProjection hn) := by
  let χ : m.toPic0.ker ≃+ n.toPic0.ker :=
    { toEquiv := φ.toEquiv.subtypeEquiv (fun z => (h z).symm)
      map_add' := fun x y => Subtype.ext (map_add φ x.val y.val) }
  refine ⟨AddEquiv.toMultiplicative χ, fun _ => rfl, ?_⟩
  intro f g z y hf hg hord hz hy
  let a : m.awayUnits := ⟨Units.mk0 f hf, fun v hv =>
    (hz ⟨v, Finsupp.mem_support_iff.mpr hv⟩).ord_eq_zero (Units.ne_zero _)⟩
  let b : n.awayUnits := ⟨Units.mk0 g hg, fun w hw =>
    (hy ⟨w, Finsupp.mem_support_iff.mpr hw⟩).ord_eq_zero (Units.ne_zero _)⟩
  have hab : Finsupp.domCongr e (m.unitDivisor a).val = (n.unitDivisor b).val := by
    ext w
    obtain ⟨v, rfl⟩ := e.surjective w
    change (m.unitDivisor a).val (e.symm (e v)) = _
    rw [e.symm_apply_apply, unitDivisor_apply, unitDivisor_apply]
    exact (hord v).symm
  have he' (v) : φ (m.classAbel u hu du v) = n.classAbel (e u) hu' du' (e v) := by
    by_cases hv : m v = 0
    · exact he v hv
    rw [classAbel_of_mem_modulus _ _ _ _ _ hv, map_zero,
      classAbel_of_mem_modulus _ _ _ _ _ ((hs v).not.mpr hv)]
  have hr := Divisor.evaluation_domCongr e _ _ φ he' (m.unitDivisor a).val
  rw [hab, evaluation_classAbel_degreeZero, evaluation_classAbel_degreeZero] at hr
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  change φ (m.jetBoundary (m.supportJetUnits hm z)).toAdd =
    (n.jetBoundary (n.supportJetUnits hn y)).toAdd
  rw [supportJetUnits_of_values _ _ _ a hz, supportJetUnits_of_values _ _ _ b hy,
    jetBoundary_jetMap, jetBoundary_jetMap]
  exact hr.symm

end AlgebraicCurve.Modulus
