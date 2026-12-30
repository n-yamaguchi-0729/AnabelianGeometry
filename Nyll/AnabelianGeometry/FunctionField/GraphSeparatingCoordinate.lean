/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Rational.InstIsCurveOverRatFunc
public import Nyll.AlgebraicCurves.FunctionFields.Rational.SeparableRationalCoordinate
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
public import Nyll.AlgebraicCurves.Models.Rational.ProjectiveLineStandardPlace
public import Nyll.AnabelianGeometry.FunctionField.CofiniteValueExtension
public import Nyll.AnabelianGeometry.FunctionField.GaloisCommonExtension
public import Nyll.AnabelianGeometry.FunctionField.GraphMatchingRestrictions

/-! # Reconstructing a function field from one common separating coordinate -/

public section

universe u

open AlgebraicCurve Filter IntermediateField

namespace AnabelianGeometry.FunctionField

variable {K F G : Type u} [Field K] [Field F] [Algebra K F] [Field G] [Algebra K G]

/-- Restricting to the parameter field sends a finite value to the
corresponding standard place of the line. -/
theorem restrict_ratFunc_of_hasValue
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    (P : Place K F) (a : K) (h : P.HasValue (algebraMap (RatFunc K) F RatFunc.X) a) :
    P.restrict (RatFunc K) = RationalFunctionField.placeOfPoint K a := by
  let f := IsScalarTower.toAlgHom K (RatFunc K) F
  have hf : f.toRingHom.IsIntegral := fun z => Algebra.IsIntegral.isIntegral (R := RatFunc K) z
  have he : P.restrict (RatFunc K) = P.restrictAlong f hf := Place.ext rfl
  rw [he]
  apply AlgebraicGeometry.ProjSpace.eq_placeOfPoint_of_hasValue_polynomial_X K _ a
  rw [RatFunc.algebraMap_X, Place.hasValue_restrictAlong_iff]
  exact h

variable [IsAlgClosed K]

private theorem graph_cover_infinite_places (K L : Type u) [Field K] [IsAlgClosed K]
    [Field L] [Algebra K L] [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L]
    [IsCurveOver K L] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] :
    Infinite (Place K L) := by
  let f : RatFunc K →ₐ[RatFunc K] L := Algebra.ofId _ _
  obtain ⟨hf, hfin, hsep, -⟩ := galois_projection K f
  obtain ⟨W, -⟩ := Place.restrictAlong_surjective (f.restrictScalars K) hf hfin hsep
    (RationalFunctionField.placeOfPoint K 0)
  exact IsCurveOver.infinite_places W

/-- A cofinite match of separating coordinates gives a linear field
isomorphism as soon as the graph persists on the correspondences it meets
infinitely often. The finite covering required for persistence is constructed here. -/
theorem exists_algEquiv_of_graphPersistence (e : Place K F ≃ Place K G)
    (hgraph : CoveredByCorrespondences e → GraphPersistence e) {x : F} {y : G}
    (hx : Transcendental K x) (hxf : FiniteDimensional K⟮x⟯ F)
    (hxs : Algebra.IsSeparable K⟮x⟯ F)
    (hy : Transcendental K y) (hyf : FiniteDimensional K⟮y⟯ G)
    (hys : Algebra.IsSeparable K⟮y⟯ G)
    (hv : CofiniteValueCorrespondence (RingHom.id K) e x y) :
    ∃ ψ : F ≃ₐ[K] G, ψ x = y ∧ ∀ᶠ P in cofinite, ∀ a : F, (e P).ord (ψ a) = P.ord a := by
  obtain ⟨aF, tF, dF, sF, hF⟩ :=
    AlgebraicCurve.FunctionField.exists_finite_separable_ratFunc_algebra_with_X_eq hx hxf hxs
  obtain ⟨aG, tG, dG, sG, hG⟩ :=
    AlgebraicCurve.FunctionField.exists_finite_separable_ratFunc_algebra_with_X_eq hy hyf hys
  obtain ⟨L, fL, aL, dL, gal, ⟨f⟩, ⟨g⟩⟩ :=
    exists_common_finite_galois_extension (RatFunc K) F G
  let : Algebra K L := Algebra.compHom L (algebraMap K (RatFunc K))
  have : IsScalarTower K (RatFunc K) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsCurveOver K L := isCurveOver_of_finite_separable_ratFunc K L
  have : Algebra.EssFiniteType K L := essFiniteType_of_finiteDimensional_adjoin_simple
    (AlgebraicCurve.FunctionField.finiteAtVariable K L)
  have : Infinite (Place K L) := graph_cover_infinite_places K L
  rw [← hF, ← hG] at hv ⊢
  apply exists_algEquiv_of_matching_restrictions e hgraph f g RatFunc.X
  filter_upwards [hv] with P hP
  obtain ⟨a, h₁, h₂⟩ := hP
  exact (restrict_ratFunc_of_hasValue (e P) a h₂).trans
    (restrict_ratFunc_of_hasValue P a h₁).symm

end AnabelianGeometry.FunctionField
