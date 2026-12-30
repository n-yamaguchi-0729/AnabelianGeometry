/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.SchemeTheory.Modules.Functoriality.ProjectionMorphism
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackMapProjectionMorphismIff
public import Nyll.SchemeTheory.Modules.LocalMorphisms
public import Mathlib.Util.WithWeakNamespace

import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Basic

/-! # Projection along a morphism

The comparison is an isomorphism on each finite free chart. Stacks
detects the global isomorphism on the cover by all such charts, so
the rank may vary and the morphism can be arbitrary.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

theorem isIso_projectionMorphism_of_free_charts {Z X : Scheme.{u}} (f : Z ⟶ X) (F : X.Modules)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ n, HasFreeModel n F U) :
    IsIso (projectionMorphism f F) := by
  let I := {U : X.Opens // ∃ n, HasFreeModel n F U}
  let chart (i : I) := i.val
  have cover : IsOpenCover chart := by
    apply IsOpenCover.mk
    apply top_unique
    intro x _
    obtain ⟨U, hx, free⟩ := h x
    exact Opens.mem_iSup.mpr ⟨⟨U, free⟩, hx⟩
  apply Stacks.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_restrict _ chart cover
  intro i
  obtain ⟨n, ⟨basis⟩⟩ := i.property
  apply (NatIso.isIso_map_iff (restrictFunctorIsoPullback (chart i).ι) _).mpr
  exact (isIso_pullback_map_projectionMorphism_iff f F (chart i)).mpr
    (isIso_projectionMorphism_of_iso_free (f ∣_ (chart i)) _ basis)

/-- The canonical projection isomorphism, retaining its specified forward map. -/
noncomputable def projectionIsoOfLocallyFree {Z X : Scheme.{u}} (f : Z ⟶ X)
    {n : ℕ} (F : X.Modules) (hF : IsLocallyFreeOfRank n F) :
    (pushforward f).obj (𝟙_ Z.Modules) ⊗ F ≅ (pushforward f).obj ((pullback f).obj F) := by
  have : IsIso (projectionMorphism f F) := isIso_projectionMorphism_of_free_charts f F fun x =>
    (hF.exists_trivialization x).imp fun _ hu => ⟨hu.1, n, hu.2⟩
  exact asIso (projectionMorphism f F)

theorem nonempty_pushforward_unit_tensor_iso_pushforward_pullback_of_isClosedImmersion
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] {n : ℕ} (F : X.Modules)
    (hF : Scheme.Modules.IsLocallyFreeOfRank n F) :
    Nonempty ((Scheme.Modules.pushforward i).obj (𝟙_ Z.Modules) ⊗ F ≅
      (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj F)) :=
  ⟨projectionIsoOfLocallyFree i F hF⟩

end AlgebraicGeometry.Scheme.Modules

open _root_.PresheafOfModules.PullbackMonoidal in
attribute [-instance]
  AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap
  AlgebraicGeometry.Scheme.Modules.pullback_monoidal
  AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization'
  AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap
  AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal
  AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap
  AlgebraicGeometry.Scheme.Modules.sheafifyPullback_lifting
  PresheafOfModules.PullbackMonoidal.pullback_monoidal
  PresheafOfModules.PullbackMonoidal.isIso_δ
  PresheafOfModules.pushforward_laxMonoidal
  PresheafOfModules.PullbackMonoidal.isIso_η
  PresheafOfModules.free_monoidal
  PresheafOfModules.restrictScalars_laxMonoidal
  PresheafOfModules.PullbackMonoidal.isIso_δ_gS
  PresheafOfModules.pullback_oplaxMonoidal
  instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb
  PresheafOfModules.pullback_monoidal'
  SheafOfModules.isIso_ihomModelToIhom
attribute [-simp]
  PresheafOfModules.freeεIso_hom_app
  PresheafOfModules.freeμIso_hom_app
  AlgebraicGeometry.Scheme.Modules.tensorPow_zero
  AlgebraicGeometry.Scheme.Modules.tensorPow_succ
  AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right
  AlgebraicGeometry.Scheme.Modules.map_unitSection
  AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply
  AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero
  AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left
  AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg
  AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero
  AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub
  AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add
  PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom
  SheafOfModules.ihomSectionsEquivFamily_unit
  AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply
  SheafOfModules.ihomEval_unit_app
  AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right
  AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left
  AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply
  SheafOfModules.unit_ihomSectionsEquivFamily
  AlgebraicGeometry.Scheme.Modules.familyOfHom_app
  AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply
  AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply
  AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply
  AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply
