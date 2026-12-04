/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalFullPullbackModel
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalUniverse
public import Nyll.ProCGroups.ProC.MaximalQuotients.UniversalProperty
public import Nyll.ProCGroups.Abelian.MaximalAbelianProSigma

/-! # First-stage kernels through their pointed finite étale covers -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

universe u

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

private theorem restrictPreimage_ker_le_of_pullbackModel
    {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (g : X ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    (U : OpenNormalSubgroup π₁ᵉᵗ(x ≫ g))
    (M : OpenNormalPullbackModel g x U)
    (D : Subgroup (U.toSubgroup.comap (fundamentalGroupHom g x).toMonoidHom))
    (h : ∀ a : π₁ᵉᵗ(M.geometricPoint), fundamentalGroupHom M.hom M.geometricPoint a = 1 →
      M.sourceEquiv a ∈ D) :
    (ContinuousMonoidHom.restrictPreimage (fundamentalGroupHom g x) U.toSubgroup).ker ≤ D := by
  intro z hz
  obtain ⟨a, rfl⟩ := M.sourceEquiv.surjective z
  apply h a
  apply M.targetEquiv.injective
  exact ((M.commutes a).trans hz).trans (map_one M.targetEquiv).symm

/-- If the pointed morphism is surjective on fundamental groups, the
first-stage model is the whole pullback of its actual target cover. -/
theorem exists_openNormalFullPullbackModel
    {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (g : X ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    (hg : Function.Surjective (fundamentalGroupHom g x))
    (U : OpenNormalSubgroup π₁ᵉᵗ(x ≫ g)) :
    ∃ M : OpenNormalPullbackModel g x U,
      IsPullback M.hom (M.inclusion.left ≫ pullback.snd M.targetCover.hom g)
        M.targetCover.hom g := by
  obtain ⟨V, hV, w, hw⟩ := exists_galois_object_point_stabilizer_eq_any_universe
    (C := FiniteEtale Y) (fiber (x ≫ g)) U
  have hq : Function.Surjective (U.quotientProj.comp (fundamentalGroupHom g x)) :=
    U.quotientProj_surjective.comp hg
  have hw' : MulAction.stabilizer π₁ᵉᵗ(x ≫ g) w = U.quotientProj.ker := by
    rw [hw]
    ext z
    exact OpenNormalSubgroup.quotientProj_eq_one_iff.symm
  obtain ⟨M, hTarget, hIso⟩ :=
    exists_openNormalPullbackModel_of_surjective_quotient g x U.quotientProj hq V hV w hw'
  have hU : OpenNormalSubgroup.ker U.quotientProj = U := by
    ext z
    exact OpenNormalSubgroup.quotientProj_eq_one_iff
  revert M
  rw [hU]
  intro M hTarget hIso
  subst V
  let : IsGalois M.targetCover := hV
  let : IsIso M.inclusion := hIso
  let hHom : IsIso M.inclusion.hom := (FiniteEtale.forget X).map_isIso M.inclusion
  let hLeft : IsIso M.inclusion.left :=
    @Functor.map_isIso _ _ _ _ _ _ (CategoryTheory.Over.forget X) M.inclusion.hom hHom
  let v : M.sourceScheme ⟶ Limits.pullback M.targetCover.hom g := M.inclusion.left
  let e : M.sourceScheme ≅ Limits.pullback M.targetCover.hom g :=
    @asIso _ _ _ _ M.inclusion.left hLeft
  let a : Limits.pullback M.targetCover.hom g ⟶ M.targetScheme := pullback.fst M.targetCover.hom g
  let b : Limits.pullback M.targetCover.hom g ⟶ X := pullback.snd M.targetCover.hom g
  have hComm : a ≫ M.targetCover.hom = b ≫ g := pullback.condition
  have hP : IsPullback (v ≫ a) (v ≫ b) M.targetCover.hom g :=
    IsPullback.of_iso_pullback ⟨(Category.assoc v a M.targetCover.hom).trans
      ((congrArg (v ≫ ·) hComm).trans (Category.assoc v b g).symm)⟩ e rfl rfl
  exact ⟨M, hP⟩

/-- The kernel on an actual first-stage subgroup is controlled by the
geometric kernel on its whole pointed pullback cover. -/
theorem restrictPreimage_ker_le_sigmaResidual_of_coverBaseChange
    {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (g : X ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    (hg : Function.Surjective (fundamentalGroupHom g x))
    (U : OpenNormalSubgroup π₁ᵉᵗ(x ≫ g)) (sigma : Set ℕ)
    (hCover : ∀ (V : FiniteEtale Y) [IsGalois V] {W : Scheme.{u}}
      (a : W ⟶ V.left) (b : W ⟶ X), IsPullback a b V.hom g →
      (∀ z : Spec (.of Ω) ⟶ W, (fundamentalGroupHom a z).ker ≤
        proCResidualCore (FiniteGroupClass.sigmaGroup sigma) π₁ᵉᵗ(z))) :
    (ContinuousMonoidHom.restrictPreimage (fundamentalGroupHom g x) U.toSubgroup).ker ≤
      proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
        (U.toSubgroup.comap (fundamentalGroupHom g x).toMonoidHom) := by
  obtain ⟨M, hP⟩ := exists_openNormalFullPullbackModel g x hg U
  let : IsGalois M.targetCover := M.targetIsGalois
  let A : π₁ᵉᵗ(M.geometricPoint) ≃ₜ* (U.toSubgroup.comap (fundamentalGroupHom g x).toMonoidHom) :=
    M.sourceEquiv
  apply restrictPreimage_ker_le_of_pullbackModel g x U M
  intro a ha
  have hMap := map_proCResidualCore_le_of_continuousMonoidHom
    (FiniteGroupClass.sigmaGroup_fullFormation sigma).hereditary
    (ContinuousMonoidHom.toContinuousMonoidHom A)
  exact hMap ⟨a, hCover M.targetCover M.hom _ hP M.geometricPoint ha, rfl⟩

/-- The abelian pro-Sigma kernel of the actual first-stage cover is enough
when the finite quotient has abelian derived group. -/
theorem restrictPreimage_ker_le_abelianProSigmaResidual_of_coverBaseChange
    {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (g : X ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    (hg : Function.Surjective (fundamentalGroupHom g x))
    (U : OpenNormalSubgroup π₁ᵉᵗ(x ≫ g)) (sigma : Set ℕ)
    (hCover : ∀ (V : FiniteEtale Y) [IsGalois V] {W : Scheme.{u}}
      (a : W ⟶ V.left) (b : W ⟶ X), IsPullback a b V.hom g →
      (∀ z : Spec (.of Ω) ⟶ W, (fundamentalGroupHom a z).ker ≤
        AbelianProSigmaQuotient.kernel sigma π₁ᵉᵗ(z))) :
    (ContinuousMonoidHom.restrictPreimage (fundamentalGroupHom g x) U.toSubgroup).ker ≤
      AbelianProSigmaQuotient.kernel sigma
        (U.toSubgroup.comap (fundamentalGroupHom g x).toMonoidHom) := by
  obtain ⟨M, hP⟩ := exists_openNormalFullPullbackModel g x hg U
  let : IsGalois M.targetCover := M.targetIsGalois
  let A : π₁ᵉᵗ(M.geometricPoint) ≃ₜ* (U.toSubgroup.comap (fundamentalGroupHom g x).toMonoidHom) :=
    M.sourceEquiv
  apply restrictPreimage_ker_le_of_pullbackModel g x U M
  intro a ha
  exact AbelianProSigmaQuotient.map_kernel_le sigma
    (ContinuousMonoidHom.toContinuousMonoidHom A)
    ⟨a, hCover M.targetCover M.hom _ hP M.geometricPoint ha, rfl⟩

end AlgebraicGeometry.FiniteEtale
