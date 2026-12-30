/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AnabelianGeometry.KummerTheory.NamedRationalCyclicCoverModel
public import Nyll.AnabelianGeometry.KummerTheory.NamedCoverRationalConfigurationComposition
public import Nyll.AlgebraicCurves.Places.Rational.RationalCyclicBoundaryPlaces
public import Nyll.AlgebraicCurves.Places.Evaluation.PlaceValueRestrictAlong
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-! # The original named cyclic cover as an actual rational configuration

The input is the original openKummerUnits element. The existing normalization
comparison constructs the model-open isomorphism; the endpoint does not assume
a new cover isomorphism. The quotient root, coefficient map, cover projection,
finite model map, and generic triangle are retained in the conclusion.
-/
@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve TopologicalSpace
open AlgebraicGeometry.ProjSpace
open scoped RatFunc
attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

namespace AnabelianGeometry.KummerTheory

/-- Assemble the original named cyclic cover with the already selected roots
of its original target-boundary values into a literal rational configuration.
The actual source boundary and its rationality are proved from those roots. -/
theorem namedRationalCyclicCover_exists_rationalConfiguration
    {k : Type} [Field k] {ι : Type}
    {U : Scheme} [IsIntegral U] [CompactSpace U]
    (j : U ⟶ (projectiveLineRatFuncModel k).C)
    [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j] (hj : DenseRange j)
    (n : ℕ+) (S : Set (Place k (RatFunc k)))
    (u : Pic0.openKummerUnits k (RatFunc k) S n)
    (hi : ∀ (y : U) (x : closedPoints (projectiveLineRatFuncModel k).C),
      x.val = j y → (projectiveLineRatFuncModel k).placeOfPoint x ∉ S)
    (hn : IsUnit ((n : ℕ) : k))
    (hu : (u.val : RatFunc k) = RatFunc.X)
    (ζ : k) (hζ : IsPrimitiveRoot ζ (n : ℕ))
    (values roots : ι → k) (hroots : ∀ i, roots i ^ (n : ℕ) = values i)
    (hvalues : ∀ V : (projectiveLineRatFuncModel k).openBoundaryPlaces j,
      V.val.ord (u.val : RatFunc k) < 0 ∨
        ∃ i, V.val.HasValue (u.val : RatFunc k) (values i)) :
    let M := projectiveLineRatFuncModel k
    let c := M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion
    let A := AdjoinRoot (Polynomial.X ^ (n : ℕ) - Polynomial.C (c (u.val : RatFunc k)))
    let W := M.openKummerCover S n hn u j hj hi
    let g := M.openKummerGenericMap S n u j hj
    ∃ eRoot : A ≃+* RatFunc k,
      eRoot (AdjoinRoot.root (Polynomial.X ^ (n : ℕ) -
        Polynomial.C (c (u.val : RatFunc k)))) = RatFunc.X ∧
      (∀ z : U.functionField, eRoot (AdjoinRoot.of
        (Polynomial.X ^ (n : ℕ) - Polynomial.C (c (u.val : RatFunc k))) z) =
          ratFuncPowerHom k n n.pos (c.symm z)) ∧
      ∃ p : M.C ⟶ M.C,
        p ≫ M.toBase = M.toBase ∧ IsFinite p ∧ Flat p ∧
        LocallyOfFinitePresentation p ∧
        (M.C.fromSpecStalk (genericPoint M.C) ≫ p =
          Spec.map (CommRingCat.ofHom (M.ffEquiv.toRingHom.comp
            ((ratFuncPowerHom k n n.pos).toRingHom.comp M.ffEquiv.symm.toRingHom))) ≫
              M.C.fromSpecStalk (genericPoint M.C)) ∧
        (∀ y : closedPoints M.C, ∃ hy : p.base y.val ∈ closedPoints M.C,
          M.placeOfPoint ⟨p.base y.val, hy⟩ =
            (M.placeOfPoint y).restrictAlong (ratFuncPowerHom k n n.pos)
              (ratFuncPowerHom_isIntegral k n n.pos)) ∧
        ∃ t : Finset (Projectivization k (k × k)),
          (∀ z, z ∈ t ↔ projectiveRationalPoint z ∉ Set.range (pullback.fst p j)) ∧
          ∃ (J : W.left ≅ (rationalConfigurationOpen t : Scheme))
            (q : (rationalConfigurationOpen t : Scheme) ⟶ U),
            J.hom ≫ q = W.hom ∧
            q ≫ j = (rationalConfigurationOpen t).ι ≫ p ∧
            g.toNormalization ≫ J.hom ≫ (rationalConfigurationOpen t).ι =
              Spec.map (CommRingCat.ofHom eRoot.symm.toRingHom) ≫
                M.C.functionFieldChartPoint M.ffEquiv := by
  intro M c A W g
  obtain ⟨eRoot, hroot, hcoeff, p, hp, hfinite, hflat, hfp, hgeneric, hplaces,
    e, hproj, hrootGeneric⟩ := namedRationalCyclicCover_exists_modelOpen
      j hj n S u hi hn hu
  have hboundary : ∀ V : M.openBoundaryPlaces (pullback.fst p j), V.val.IsRational := by
    intro V
    let y := M.placeEquiv.symm V.val
    obtain ⟨hy, hplace⟩ := hplaces y
    let T := M.placeOfPoint ⟨p.base y.val, hy⟩
    have hyPlace : M.placeOfPoint y = V.val := by
      rw [← M.placeEquiv_apply]
      exact M.placeEquiv.apply_symm_apply V.val
    have hrestrict : V.val.restrictAlong (ratFuncPowerHom k n n.pos)
        (ratFuncPowerHom_isIntegral k n n.pos) = T := by
      rw [hyPlace] at hplace
      exact hplace.symm
    have hT : T ∈ M.openBoundaryPlaces j := by
      change (M.placeEquiv.symm (M.placeOfPoint ⟨p.base y.val, hy⟩)).val ∉ Set.range j
      rw [← M.placeEquiv_apply, M.placeEquiv.symm_apply_apply]
      intro hmem
      apply V.property
      change y.val ∈ Set.range (pullback.fst p j)
      rw [IsOpenImmersion.range_pullbackFst j p]
      exact hmem
    have hrootValues : V.val.ord ((RatFunc.X : RatFunc k) ^ (n : ℕ)) < 0 ∨
        ∃ i, V.val.HasValue ((RatFunc.X : RatFunc k) ^ (n : ℕ)) (values i) := by
      rcases hvalues ⟨T, hT⟩ with h | ⟨i, h⟩
      · left
        have h' := Place.ord_neg_of_restrictAlong_eq (ratFuncPowerHom k n n.pos)
          (ratFuncPowerHom_isIntegral k n n.pos) V.val T hrestrict (u.val : RatFunc k) h
        rwa [hu, ratFuncPowerHom_X] at h'
      · right
        refine ⟨i, ?_⟩
        have h' := Place.hasValue_of_restrictAlong_eq (ratFuncPowerHom k n n.pos)
          (ratFuncPowerHom_isIntegral k n n.pos) V.val T hrestrict
            (u.val : RatFunc k) (values i) h
        rwa [hu, ratFuncPowerHom_X] at h'
    exact ratFunc_isRational_of_power_boundary n n.pos ζ hζ
      values roots hroots V.val hrootValues
  obtain ⟨t, ht, J, q, hJq, hq, _hambient, hJgeneric⟩ :=
    namedCover_exists_rationalConfiguration_of_modelOpen j p W.hom A
      g.toNormalization eRoot e hproj hrootGeneric hboundary
  exact ⟨eRoot, hroot, hcoeff, p, hp, hfinite, hflat, hfp, hgeneric, hplaces,
    t, ht, J, q, hJq, hq, hJgeneric⟩

end AnabelianGeometry.KummerTheory
