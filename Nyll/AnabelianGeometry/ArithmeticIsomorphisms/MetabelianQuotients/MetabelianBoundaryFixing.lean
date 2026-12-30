/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.SemilinearFunctionFieldIso
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsoGeometricArithmeticComparison
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ThreeBoundaryPlaceRigidity

/-!
# Fixing the actual boundary determines an open genus-zero automorphism

The isomorphism of open curves extends to the original proper model.
The boundary permutation determines this extension when at least three
points are omitted. The identity then descends along a field extension.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open AnabelianGeometry.GeometricFundamentalGroup
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral

/-- Fixing every omitted place forces an actual linear automorphism of the
open genus-zero curve to be the identity. -/
theorem openCurveIso_eq_refl_of_boundary_place_equiv
    {K : Type} [Field K] [IsAlgClosed K] (M : CurveModel K (RatFunc K))
    {U : Scheme} [Nonempty U] (j : U ⟶ M.C) [IsOpenImmersion j]
    (I : U ≅ U) (hI : I.hom ≫ j ≫ M.toBase = j ≫ M.toBase)
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (hfix : ∀ (C : M.C ≅ M.C) (_ : C.hom ≫ M.toBase = M.toBase)
      (h : I.hom ≫ j = j ≫ C.hom) (v : M.openBoundaryPlaces j),
      boundaryPlaceEquivOfModelIso M M j j C I h v = v) :
    I = Iso.refl U := by
  have : IsProper M.toBase := M.isProper
  have : SmoothOfRelativeDimension 1 M.toBase := M.smooth
  have hsem : I.hom ≫ (j ≫ M.toBase) ≫
      Spec.map (CommRingCat.ofHom (RingEquiv.refl K).toRingHom) = j ≫ M.toBase := by
    simpa only [RingEquiv.toRingHom_refl', CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
      using hI
  obtain ⟨C, hcomm, hC⟩ :=
    Scheme.exists_semilinear_compactificationIso M.toBase M.toBase j j I (RingEquiv.refl K) hsem
  have hlin : C.hom ≫ M.toBase = M.toBase := by
    simpa only [RingEquiv.toRingHom_refl', CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
      using hC
  let B := M.openBoundaryPlaces j
  let : Fintype B := (M.openBoundaryPlaces_finite j).fintype
  have hcard : 2 < Fintype.card B := by
    rw [← Nat.card_eq_fintype_card]
    exact hthree
  obtain ⟨v, w, z, hvw, hvz, hwz⟩ := Fintype.two_lt_card_iff.mp hcard
  let point : B → closedPoints M.C := fun s => M.placeEquiv.symm s.val
  have hp : Function.Injective point := fun _ _ h => Subtype.ext (M.placeEquiv.symm.injective h)
  have hpoint (s : B) : C.hom (point s).val = (point s).val := by
    have hs := congrArg point (hfix C hlin hcomm.symm s)
    change (M.placeEquiv.symm (M.placeEquiv
      ((CurveModel.closedPointsEquivOfIso C).symm (point s)))) = point s at hs
    rw [M.placeEquiv.symm_apply_apply] at hs
    exact congrArg Subtype.val hs
  have hC₁ := modelIso_eq_refl_of_three_closedPoints M C hlin
    (point v) (point w) (point z) (hp.ne hvw) (hp.ne hvz.symm) (hp.ne hwz.symm)
    (hpoint v) (hpoint w) (hpoint z)
  apply Iso.ext
  apply (cancel_mono j).mp
  change I.hom ≫ j = (𝟙 U) ≫ j
  rw [← hcomm, hC₁, Iso.refl_hom, Category.comp_id, Category.id_comp]

end AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- Identity of the coefficient base change detects identity on the
original scheme. -/
theorem schemeIso_eq_refl_of_coefficientBaseChangeSchemeIso_eq_refl
    {k K : Type} [Field k] [Field K] [Algebra k K]
    {X : Scheme} (f : X ⟶ Spec (.of k)) (I : X ≅ X)
    (hI : I.hom ≫ f = f)
    (h : coefficientBaseChangeSchemeIso (Spec.algebraMap k K) f f I hI =
      Iso.refl (Limits.pullback (Spec.algebraMap k K) f)) :
    I = Iso.refl X := by
  let r := Limits.pullback.snd (Spec.algebraMap k K) f
  let : Epi r := Flat.epi_of_flat_of_surjective r
  have hr := coefficientBaseChangeSchemeIso_snd (Spec.algebraMap k K) f f I hI
  rw [h, Iso.refl_hom, Category.id_comp] at hr
  apply Iso.ext
  apply (cancel_epi r).mp
  exact hr.symm.trans (Category.comp_id r).symm

end AnabelianGeometry.ArithmeticIsomorphisms
