/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AnabelianGeometry.KummerTheory.ProjectivePairSquareBaseChangeModel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.MatchedFiberCoverGroupTransport
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral

/-! # Named Square Model Base Change Connected -/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open EtaleFundamentalGroups
attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj
namespace AnabelianGeometry.WeightFiltration

attribute [local instance] AlgebraicGeometry.FiniteEtale.finiteEtaleOverCategory
attribute [local instance] AlgebraicGeometry.FiniteEtale.finiteEtaleHasPullbacksAlong
attribute [local instance] AlgebraicGeometry.FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong

theorem namedSquareModel_actualBaseChange_isConnected
    (E κ : Type) [Field E] [Field κ] [Algebra E κ]
    {X : Scheme} (j : X ⟶ (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule
      (Fin 2) E))) [IsOpenImmersion j]
    (W : FiniteEtale X)
    (p : AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) E) ⟶
      AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) E))
    (hp : p ≫ π E 1 = π E 1)
    (e : W.left ≅ pullback p j) (he : e.hom ≫ pullback.snd p j = W.hom)
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap E κ)))
      (j ≫ π E 1))
    (w : (fiber xi).obj ((FiniteEtale.pullback
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap E κ)))
        (j ≫ π E 1))).obj W)) :
    CategoryTheory.PreGaloisCategory.IsConnected ((FiniteEtale.pullback
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap E κ)))
        (j ≫ π E 1))).obj W) := by
  let φ := Spec.map (CommRingCat.ofHom (algebraMap E κ))
  let f := j ≫ π E 1
  let b := pullback.snd φ f
  let Uκ := pullback φ f
  let Wκ := (FiniteEtale.pullback b).obj W
  let jκ : Uκ ⟶ (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) κ)) :=
    (isPullback_map E κ 1).flip.lift (pullback.fst φ f) (b ≫ j)
      (by
        exact (pullback.condition (f := φ) (g := f)).trans
          (Category.assoc b j (π E 1)).symm)
  let pκ := baseChangedModelMap (isPullback_map E κ 1) p hp
  have hjcoeff : jκ ≫ map E κ 1 = b ≫ j :=
    (isPullback_map E κ 1).flip.lift_snd _ _ _
  have hjPB : IsPullback jκ b (map E κ 1) j :=
    (IsPullback.of_hasPullback φ f).of_right' (isPullback_map E κ 1).flip
  have hjκ : IsOpenImmersion jκ :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hjPB.flip inferInstance
  have : Nonempty Uκ := ⟨xi (IsLocalRing.closedPoint Ω)⟩
  have : IsIntegral Uκ := isIntegral_of_isOpenImmersion jκ
  obtain ⟨eκ, _hproj, _hcoeff⟩ := projectivePairSquare_baseChange_original_cover_iso
    E κ p hp j W.hom e he b jκ hjcoeff.symm
  have : Nonempty Wκ.left :=
    ⟨actualFiberPointLift xi Wκ w (IsLocalRing.closedPoint Ω)⟩
  have : IsIntegral (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) κ)) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj κ 1
  have hopen : IsOpenImmersion (pullback.fst pκ jκ) :=
    MorphismProperty.pullback_fst pκ jκ hjκ
  have hcomp : IsOpenImmersion (eκ.hom ≫ pullback.fst pκ jκ) :=
    @IsOpenImmersion.comp _ _ _ eκ.hom (pullback.fst pκ jκ) inferInstance hopen
  have : IsIntegral Wκ.left :=
    @isIntegral_of_isOpenImmersion Wκ.left _
      (eκ.hom ≫ pullback.fst pκ jκ) hcomp
        (Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj κ 1) inferInstance
  exact isConnected_of_connectedSpace_left Wκ

end AnabelianGeometry.WeightFiltration
