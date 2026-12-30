/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Frobenius.ProperH1TracePresentation
public import Nyll.EtaleCohomology.Frobenius.AdicH1Functoriality
public import Nyll.EtaleCohomology.Classical.ExternalCupPullbackComposition
public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve
public import Nyll.AlgebraicCurves.Models.Construction.CurveIsIntegral
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeFunctionField
public import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPointSurjective
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Nyll.EtaleCohomology.Frobenius.ScalarPowerRanges

/-!
# Recognizing proper H¹ for the original open immersion

Only the original curves, open immersion and its two base-change projection
squares are inputs. The literal geometric curve model and geometric generic
point are constructed internally. The resulting pullback is injective and
its image is detected by the actual geometric Frobenius operator.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open AlgebraicGeometry CategoryTheory Limits AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve AlgebraicGeometry.FiniteEtale
open EtaleCohomology.Classical EtaleFundamentalGroups.Cohomology
open EtaleCohomology (finiteFieldFrobeniusRationalEllAdicCohomology)
open AlgebraicCurves.Models.Proofs.IsCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one

namespace AnabelianGeometry.FiniteField

private theorem pullback_range_and_injective_of_iso
    {X Y Z : Scheme.{uGeom}} (s : X ≅ Y) (f : Y ⟶ Z) (ℓ : ℕ) [Fact ℓ.Prime]
    (S : Submodule ℚ_[ℓ] (rationalEllAdicCohomology ℓ Y 1))
    (hR : LinearMap.range (rationalEllAdicCohomologyPullback ℓ (s.inv ≫ s.hom ≫ f) 1) = S)
    (hI : Function.Injective (rationalEllAdicCohomologyPullback ℓ (s.hom ≫ f) 1)) :
    LinearMap.range (rationalEllAdicCohomologyPullback ℓ f 1) = S ∧
      Function.Injective (rationalEllAdicCohomologyPullback ℓ f 1) := by
  have hcancel : s.inv ≫ s.hom ≫ f = f := by
    rw [← Category.assoc, s.inv_hom_id, Category.id_comp]
  refine ⟨?_, ?_⟩
  · exact (congrArg (fun g : Y ⟶ Z => LinearMap.range (rationalEllAdicCohomologyPullback ℓ g 1))
      hcancel).symm.trans hR
  · intro x y hxy
    apply hI
    have hc := rationalEllAdicCohomologyPullback_comp s.hom f ℓ 1
    exact (LinearMap.congr_fun hc x).trans
      ((congrArg (rationalEllAdicCohomologyPullback ℓ s.hom 1) hxy).trans
        (LinearMap.congr_fun hc y).symm)

private theorem pullback_comp_of_square
    {X Y : Scheme.{uGeom}} (f : X ⟶ Y) (a : X ⟶ X) (b : Y ⟶ Y)
    (h : a ≫ f = f ≫ b) (ℓ : ℕ) [Fact ℓ.Prime] :
    (rationalEllAdicCohomologyPullback ℓ a 1).comp (rationalEllAdicCohomologyPullback ℓ f 1) =
      (rationalEllAdicCohomologyPullback ℓ f 1).comp (rationalEllAdicCohomologyPullback ℓ b 1) :=
  (rationalEllAdicCohomologyPullback_comp a f ℓ 1).symm.trans
    ((congrArg (fun g : X ⟶ Y => rationalEllAdicCohomologyPullback ℓ g 1) h).trans
      (rationalEllAdicCohomologyPullback_comp f b ℓ 1))

variable (k L : Type uGeom) [Field k] [Fintype k] [Field L] [IsAlgClosed L]
  [Algebra k L] [Algebra.IsAlgebraic k L]
  {U C : Scheme.{uGeom}} [U.Over (Spec (.of k))] [C.Over (Spec (.of k))]

local notation "b" => specMap k L
local notation "fU" => (U ↘ Spec (CommRingCat.of k))
local notation "c" => (C ↘ Spec (CommRingCat.of k))

variable [IsProper (C ↘ Spec (CommRingCat.of k))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (CommRingCat.of k))]
  [GeometricallyIntegral (C ↘ Spec (CommRingCat.of k))]
  (i : U ⟶ C) [IsOpenImmersion i]
  (hcompat : i ≫ (C ↘ Spec (CommRingCat.of k)) = (U ↘ Spec (CommRingCat.of k)))
  (fL : pullback (U ↘ Spec (CommRingCat.of k)) (specMap k L) ⟶
    pullback (C ↘ Spec (CommRingCat.of k)) (specMap k L))
  (hfst : fL ≫ pullback.fst (C ↘ Spec (CommRingCat.of k)) (specMap k L) =
    pullback.fst (U ↘ Spec (CommRingCat.of k)) (specMap k L) ≫ i)
  (hsnd : fL ≫ pullback.snd (C ↘ Spec (CommRingCat.of k)) (specMap k L) =
    pullback.snd (U ↘ Spec (CommRingCat.of k)) (specMap k L))
  [ConnectedSpace ↑(pullback (specMap k L) (U ↘ Spec (CommRingCat.of k)))]
  [CompactSpace ↑(pullback (specMap k L) (U ↘ Spec (CommRingCat.of k)))]

include hcompat hfst hsnd in
private theorem properH1_openImmersion_range_and_injective
    (p : ℕ+) [Fact (p : ℕ).Prime] (hp : IsUnit ((p : ℕ) : L)) :
    LinearMap.range (rationalEllAdicCohomologyPullback (p : ℕ) fL 1) =
        LinearMap.scalarPowerCore (finiteFieldFrobeniusRationalEllAdicCohomology k L U (p : ℕ) 1)
          (Fintype.card k : ℚ_[p]) ∧
      Function.Injective (rationalEllAdicCohomologyPullback (p : ℕ) fL 1) := by
  have hpull : IsPullback (fL ≫ pullback.snd c b) (pullback.fst fU b) b (i ≫ c) := by
    rw [hsnd, hcompat]
    exact (IsPullback.of_hasPullback fU b).flip
  have hsmall : IsPullback fL (pullback.fst fU b) (pullback.fst c b) i :=
    hpull.of_right hfst (IsPullback.of_hasPullback c b).flip
  have : IsOpenImmersion fL := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := (show MorphismProperty Scheme from IsOpenImmersion)) hsmall.flip
    (inferInstance : IsOpenImmersion i)
  have : SmoothOfRelativeDimension 1 fU := hcompat ▸
    smoothOfRelativeDimension_comp 0 1 i c
  have : Smooth fU := SmoothOfRelativeDimension.smooth 1 fU
  let X := pullback b fU
  let Y := pullback c b
  let cL := baseChange k c L
  have : IsIntegral X := isIntegral_of_smooth_of_preconnectedSpace (pullback.fst b fU)
  have : IsIntegral Y := isIntegral_pullback_Spec_field b
  let s : X ≅ pullback fU b := pullbackSymmetry b fU
  let F := Y.functionField
  let : Algebra L F := (baseToFunctionField cL).toAlgebra
  have : IsCurveOver L F :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one cL
      (RingEquiv.refl _) (fun _ => rfl)
  have : Algebra.EssFiniteType L F := essFiniteType_functionField cL
  let M : CurveModel L F := CurveModel.ofSmoothProperCurve cL
  let eC : M.C ≅ pullback c b := Iso.refl Y
  have heC : eC.hom ≫ pullback.snd c b = M.toBase := Category.id_comp _
  let j : X ⟶ M.C := s.hom ≫ fL
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (s.hom ≫ fL))
  have hj : DenseRange j := j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j
  have hproj : j ≫ eC.hom ≫ pullback.fst c b = pullback.snd b fU ≫ i := by
    change (s.hom ≫ fL) ≫ (𝟙 Y) ≫ pullback.fst c b = _
    rw [Category.id_comp, Category.assoc, hfst, ← Category.assoc,
      pullbackSymmetry_hom_comp_fst]
  have hbase : j ≫ M.toBase = pullback.fst b fU := by
    change (s.hom ≫ fL) ≫ pullback.snd c b = _
    rw [Category.assoc, hsnd, pullbackSymmetry_hom_comp_snd]
  let Ω := SeparableClosure X.functionField
  have hrange := properH1_traceRange_eq_scalarPowerCore c i fU hcompat
    M eC heC j hj hproj hbase (Ω := Ω) p hp
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsNormalIntegral M.C := IsNormalIntegral.of_stalks M.C
    (fun z => (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field M.toBase z).2)
  have : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  have : IsDominant j := by rw [isDominant_iff]; exact hj
  let geom := X.genericExtensionMorphism Ω
  have hjinj : Function.Injective (rationalEllAdicCohomologyPullback (p : ℕ) j 1) :=
    rationalEllAdicH1Pullback_injective j geom (p : ℕ)
      (fundamentalGroupHom_surjective_of_isPreimmersion_of_isDominant j geom)
  exact pullback_range_and_injective_of_iso s fL (p : ℕ)
    (LinearMap.scalarPowerCore (finiteFieldFrobeniusRationalEllAdicCohomology k L U (p : ℕ) 1)
      (Fintype.card k : ℚ_[p])) hrange hjinj

include hcompat hfst hsnd in
/-- The original compactification pullback is injective, and its image is
the intrinsic Frobenius core. No geometric model or cohomological comparison
is an additional input. -/
theorem properH1_openImmersion_image_and_injective
    (p : ℕ+) [Fact (p : ℕ).Prime] (hp : IsUnit ((p : ℕ) : L)) :
    LinearMap.range (rationalEllAdicCohomologyPullback (p : ℕ) fL 1) =
        LinearMap.scalarPowerCore (finiteFieldFrobeniusRationalEllAdicCohomology k L U (p : ℕ) 1)
          (Fintype.card k : ℚ_[p]) ∧
      Function.Injective (rationalEllAdicCohomologyPullback (p : ℕ) fL 1) ∧
        (finiteFieldFrobeniusRationalEllAdicCohomology k L U (p : ℕ) 1).comp
            (rationalEllAdicCohomologyPullback (p : ℕ) fL 1) =
          (rationalEllAdicCohomologyPullback (p : ℕ) fL 1).comp
            (finiteFieldFrobeniusRationalEllAdicCohomology k L C (p : ℕ) 1) := by
  have h := properH1_openImmersion_range_and_injective k L i hcompat fL hfst hsnd p hp
  have hF := pullback_comp_of_square fL (Scheme.constantBaseChangeFrobenius k L U)
    (Scheme.constantBaseChangeFrobenius k L C)
    (Scheme.constantBaseChangeFrobenius_naturality k L i fL hfst hsnd) (p : ℕ)
  exact ⟨h.1, h.2, hF⟩

end AnabelianGeometry.FiniteField
