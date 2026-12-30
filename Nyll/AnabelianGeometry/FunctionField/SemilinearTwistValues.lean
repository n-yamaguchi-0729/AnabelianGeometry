/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
public import Nyll.AlgebraicCurves.Places.Restriction.EquivComapEqOrdEqDegEq
public import Nyll.AnabelianGeometry.FunctionField.CofiniteValueExtension
public import Nyll.AnabelianGeometry.FunctionField.SemilinearSeparatingCoordinate

/-! # Linearizing a cofinite coordinate comparison -/

public section

universe u

open AlgebraicCurve Filter IntermediateField

namespace AnabelianGeometry.FunctionField

variable {K F G H : Type u} [Field K] [Field F] [Algebra K F] [Field G] [Algebra K G]
  [Field H] [Algebra K H]

/-- Pulling the target constants back along the given automorphism changes
neither the abstract field nor its normalized orders. -/
theorem exists_twisted_coordinate (σ : K ≃+* K) {y : G} (hy : Transcendental K y)
    (hyf : FiniteDimensional K⟮y⟯ G) (hys : Algebra.IsSeparable K⟮y⟯ G) :
    ∃ (H : Type u) (_ : Field H) (_ : Algebra K H) (_ : IsCurveOver K H)
      (_ : Algebra.EssFiniteType K H) (τ : G ≃+* H) (v : Place K G ≃ Place K H),
      (∀ a, τ (algebraMap K G a) = algebraMap K H (σ.symm a)) ∧
      (∀ Q z, (v Q).ord (τ z) = Q.ord z) ∧
      Transcendental K (τ y) ∧ FiniteDimensional K⟮τ y⟯ H ∧ Algebra.IsSeparable K⟮τ y⟯ H := by
  have twist : ∃ (H : Type u) (_ : Field H) (_ : Algebra K H)
      (τ : G ≃+* H), ∀ a, τ (algebraMap K G a) = algebraMap K H (σ.symm a) := by
    refine ⟨G, inferInstance, ((algebraMap K G).comp σ.toRingHom).toAlgebra,
      RingEquiv.refl G, fun a => ?_⟩
    change algebraMap K G a = algebraMap K G (σ (σ.symm a))
    rw [σ.apply_symm_apply]
  obtain ⟨T, fT, aT, τ, ht⟩ := twist
  obtain ⟨v, -, hv, -⟩ :=
    Place.exists_equiv_comap_eq_and_ord_eq_and_deg_eq_of_ringEquiv σ.symm τ ht
  obtain ⟨hz, hzf, hzs⟩ := semilinear_separating_coordinate σ.symm τ ht hy hyf hys
  exact ⟨T, fT, aT, isCurveOver_of_transcendental hz hzf hzs,
    essFiniteType_of_finiteDimensional_adjoin_simple hzf, τ, v, ht, hv, hz, hzf, hzs⟩

/-- Under the inverse twist on target constants, the coordinate values become equal. -/
theorem cofiniteValueCorrespondence_twist
    (σ : K ≃+* K) (e : Place K F ≃ Place K G)
    (τ : G ≃+* H) (v : Place K G ≃ Place K H)
    (ht : ∀ a, τ (algebraMap K G a) = algebraMap K H (σ.symm a))
    (ho : ∀ Q z, (v Q).ord (τ z) = Q.ord z)
    {x : F} {y : G} (hv : CofiniteValueCorrespondence σ.toRingHom e x y) :
    CofiniteValueCorrespondence (RingHom.id K) (e.trans v) x (τ y) := by
  filter_upwards [hv] with P hP
  obtain ⟨a, ha, hb⟩ := hP
  refine ⟨a, ha, ?_⟩
  change (v (e P)).HasValue (τ y) a
  change (e P).HasValue y (σ a) at hb
  have h : τ (algebraMap K G (σ a)) = algebraMap K H a := by
    rw [ht, σ.symm_apply_apply]
  rw [Place.hasValue_iff_vanishesAt_sub, Place.vanishesAt_iff,
    ← h, ← map_sub, ho, map_eq_zero]
  rwa [Place.hasValue_iff_vanishesAt_sub, Place.vanishesAt_iff] at hb

end AnabelianGeometry.FunctionField
