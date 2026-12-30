/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Nyll.SchemeTheory.Modules.Frames.FrameBridge
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackIsoUnit
public import Nyll.SchemeTheory.Modules.Frames.LocallyFreeBasis
public import Nyll.SchemeTheory.Modules.Differentials.Sections
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.ExteriorPower.PresheafExteriorPower
public import Nyll.SchemeTheory.Modules.Frames.BasisMapEqIsAffineOpen
public import Nyll.SchemeTheory.Modules.Frames.Frames
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnSheafificationAdjunctionUnitIotaMulti
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.SchemeTheory.Modules.KaehlerDifferentials
public import Nyll.SchemeTheory.Modules.OpenImmersionUnit
public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import StacksFrontier.AlgebraicGeometry.Modules.BasisSectionExtension

/-!
# Restricting bases and taking their top exterior products

Frames can be tested on the open subscheme. For higher rank, use the coordinate
equivalences of a compatible family of bases as the components of an isomorphism.
-/

@[expose] public section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsFrameOn_pullbackLocalSection.PicTanH

theorem bijective_pullbackLocalSection_opensInclusion_and_isFrameOn_iff {X : Scheme.{u}} (M :
    X.Modules) (U : X.Opens) :
    Function.Bijective (fun s : Γ(M, U) => Scheme.Modules.pullbackLocalSection U.ι s) ∧
      ∀ s : Γ(M, U), Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection U.ι s) ⊤ ↔
        Scheme.Modules.IsFrameOn s U := by
  refine ⟨bijective_unit_app_of_le_opensRange U.ι M U U.opensRange_ι.ge, fun s => ?_⟩
  constructor
  · intro h
    rw [pullbackLocalSection_openImmersion] at h
    have pulled := isFrameOn_of_map_iso ((restrictFunctorIsoPullback U.ι).app M) h
    exact (isFrameOn_of_restrict_unit U.ι M s pulled).mono U.ι_image_top.ge
  · exact fun h => (h.pullbackLocalSection U.ι).mono_inf inf_le_right

end AlgebraicGeometry.Scheme.Modules

namespace AbelianVarieties.NOSProofs.AffineGluing.AffineSections

theorem sec_ext {X : Scheme.{u}} (M : X.Modules) {ι : Type u} (Wi : ι → X.Opens) (V : X.Opens)
    (hle : ∀ i, Wi i ≤ V) (hcover : ∀ x ∈ V, ∃ i, x ∈ Wi i) (s t : Γ(M, V))
    (h : ∀ i, M.presheaf.map (homOfLE (hle i)).op s = M.presheaf.map (homOfLE (hle i)).op t) : s =
        t :=
  by
    refine TopCat.Sheaf.eq_of_locally_eq' (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab X)
      Wi V (fun i => homOfLE (hle i)) ?_ s t h
    exact fun x hx => Opens.mem_iSup.mpr (hcover x hx)

lemma refineAffine {X : Scheme.{u}} (V : X.Opens) (x : X) (hx : x ∈ V) :
    ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧ (U : X.Opens) ≤ V := by
  obtain ⟨_, ⟨A, ha, rfl⟩, mem, le⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx V.is_open'
  exact ⟨⟨A, ha⟩, mem, le⟩

theorem _root_.AlgebraicGeometry.Scheme.Modules.existsUnique_forall_map_eq_of_forall_affineOpens
    {X : Scheme.{u}} (M : X.Modules) (W : X.Opens)
    (s : ∀ U : X.affineOpens, (U : X.Opens) ≤ W → Γ(M, U))
    (hs : ∀ (U V : X.affineOpens) (hU : (U : X.Opens) ≤ W) (hVU : (V : X.Opens) ≤ U),
      M.presheaf.map (homOfLE hVU).op (s U hU) = s V (hVU.trans hU)) :
    ∃! t : Γ(M, W), ∀ (U : X.affineOpens) (hU : (U : X.Opens) ≤ W),
      M.presheaf.map (homOfLE hU).op t = s U hU := by
  have overlap (P Q : X.affineOpens) (p : (P : X.Opens) ≤ W) (q : (Q : X.Opens) ≤ W)
      (T : X.Opens) (i : T ≤ P) (j : T ≤ Q) :
      M.presheaf.map (homOfLE i).op (s P p) = M.presheaf.map (homOfLE j).op (s Q q) := by
    refine Stacks.Modules.sections_eq_of_basis M (W := fun A : X.affineOpens => A.val)
      (T := T) (fun U _ => refineAffine U) le_rfl _ _ ?_
    intro V h
    rw [Stacks.Modules.res_comp M (homOfLE h) (homOfLE i) (homOfLE (h.trans i)),
      Stacks.Modules.res_comp M (homOfLE h) (homOfLE j) (homOfLE (h.trans j))]
    exact (hs P V p (h.trans i)).trans (hs Q V q (h.trans j)).symm
  choose A contains below using fun x : W => refineAffine W x.val x.property
  let D (x : W) : X.Opens := A x
  have cover : W ≤ iSup D := fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, contains ⟨x, hx⟩⟩
  let sheaf : TopCat.Sheaf Ab X := ⟨M.presheaf, M.isSheaf⟩
  obtain ⟨z, hz, unique⟩ := sheaf.existsUnique_gluing' D W (fun x => homOfLE (below x))
    cover (fun x => s (A x) (below x))
    (fun x y => overlap (A x) (A y) (below x) (below y) (D x ⊓ D y) inf_le_left inf_le_right)
  refine ⟨z, ?_, fun y hy => unique y (fun x => hy (A x) (below x))⟩
  intro U hU
  refine sec_ext M (fun x : W => (U : X.Opens) ⊓ D x) U (fun _ => inf_le_left)
    (fun x hx => ⟨⟨x, hU hx⟩, hx, contains ⟨x, hU hx⟩⟩) _ _ ?_
  intro x
  have eq := overlap (A x) U (below x) hU ((U : X.Opens) ⊓ D x) inf_le_right inf_le_left
  rw [← hz x] at eq
  let k : ((U : X.Opens) ⊓ D x) ⟶ W := homOfLE (inf_le_left.trans hU)
  rw [Stacks.Modules.res_comp M (homOfLE inf_le_right) (homOfLE (below x)) k z] at eq
  rw [Stacks.Modules.res_comp M (homOfLE inf_le_left) (homOfLE hU) k z]
  exact eq

end AbelianVarieties.NOSProofs.AffineGluing.AffineSections

namespace AlgebraicGeometry.Scheme.Modules

open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsLocallyFreeOfRank_exists_basis.AlgebraicGeometry.Scheme.Modules
  (freeIsoPiPow)

theorem _root_.AlgebraicGeometry.Scheme.Modules.nonempty_pullback_iso_free_of_forall_exists_basis
    {X : Scheme.{u}} {n : ℕ} (M : X.Modules) (U : X.Opens) (e : Fin n → Γ(M, U))
    (he : ∀ (W : X.Opens) (hW : W ≤ U),
      ∃ b : Module.Basis (Fin n) Γ(X, W) Γ(M, W), ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i)) :
    Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅
      SheafOfModules.free.{u} (ULift.{u} (Fin n))) := by
  choose b hb using he
  let B (V : U.toScheme.Opens) := b (U.ι ''ᵁ V) (FrameBridge.image_le U V)
  have natural {V W : U.toScheme.Opens} (j : V ⟶ W) (i : Fin n) :
      M.presheaf.map (U.ι.opensFunctor.map j).op (B W i) = B V i := by
    unfold B
    rw [hb, hb]
    exact Stacks.Modules.res_comp M _ _ _ _
  suffices Nonempty ((piPow U.toScheme n).val ≅ ((FrameBridge.restrictFunctor' U).obj M).val) by
    obtain ⟨c⟩ := this
    exact ⟨(FrameBridge.restrictFunctor'IsoPullback U).symm.app M ≪≫
      (SheafOfModules.fullyFaithfulForget U.toScheme.ringCatSheaf).preimageIso
        (Y := piPow U.toScheme n) c.symm ≪≫
      (freeIsoPiPow U.toScheme n).symm⟩
  refine ⟨PresheafOfModules.isoMk (fun V => (B V.unop).equivFun.symm.toModuleIso) ?_⟩
  intro V W j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  let r := (U.ι.opensFunctor.map j.unop).op
  let c : Fin n → Γ(X, U.ι ''ᵁ V.unop) := a
  change (B W.unop).equivFun.symm (fun i => X.presheaf.map r (c i)) =
    M.presheaf.map r ((B V.unop).equivFun.symm c)
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (congrArg (X.presheaf.map r (c i) • ·) (natural j.unop i).symm).trans
    (M.map_smul _ _ _).symm

end AlgebraicGeometry.Scheme.Modules

namespace AbelianVarieties.NOSProofs.DifferentialFrames.WedgeFrame

attribute [local instance] AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

open AbelianVarieties.NOSProofs.AffineDifferentialSections.KaehlerSections (res pmap)

lemma res_toSh {W' W : X.Opens} (i : W' ≤ W) (w : (f.kaehlerPresheaf.obj (op W) : Type u)) :
    res f i (f.kaehlerToSections W w) = f.kaehlerToSections W' (pmap f i w) := by
  exact AbelianVarieties.NOSProofs.AffineDifferentialSections.KaehlerSections.res_toSh f i w

lemma algebraMap_sections_eq {U W : X.Opens} (h : W ≤ U) (a : A) :
    let _ : Algebra A Γ(X, U) := f.sectionsAlgebra U
    let _ : Algebra A Γ(X, W) := f.sectionsAlgebra W
    algebraMap A Γ(X, W) a = (X.presheaf.map (homOfLE h).op).hom (algebraMap A Γ(X, U) a) := by
  intro _ _
  exact (f.sectionsRingMap_map_apply (homOfLE h).op a).symm

theorem _root_.AlgebraicGeometry.Scheme.Hom.isFrameOn_topToSections_iotaMulti_of_forall_exists_basis
    {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) (d : ℕ)
    {U : X.Opens} (_hU : IsAffineOpen U) :
    let _ : Algebra A Γ(X, U) := f.sectionsAlgebra U
    ∀ (η : Fin d → Ω[Γ(X, U)⁄A]),
      (∀ (W : X.Opens) (hW : W ≤ U), IsAffineOpen W →
        let _ : Algebra A Γ(X, W) := f.sectionsAlgebra W
        let _ : Algebra Γ(X, U) Γ(X, W) := (X.presheaf.map (homOfLE hW).op).hom.toAlgebra
        ∀ [IsScalarTower A Γ(X, U) Γ(X, W)],
          ∃ b : Module.Basis (Fin d) Γ(X, W) (Ω[Γ(X, W)⁄A]),
            ∀ i, b i = KaehlerDifferential.map A A Γ(X, U) Γ(X, W) (η i)) →
      Scheme.Modules.IsFrameOn (f.topToSections d U (exteriorPower.ιMulti Γ(X, U) d η)) U := by
  intro alg η basis
  let v : Fin d → Γ(f.kaehler, U) := f.kaehlerToSectionsₗ U ∘ η
  change Scheme.Modules.IsFrameOn (Scheme.Modules.exteriorToSections d f.kaehler U
    (exteriorPower.map d (f.kaehlerToSectionsₗ U) (exteriorPower.ιMulti _ d η))) U
  erw [exteriorPower.map_apply_ιMulti]
  apply Scheme.Modules.isFrameOn_sheafificationAdjunction_unit_iotaMulti v
  apply Scheme.Modules.forall_exists_basis_map_eq_of_forall_isAffineOpen
  intro W le aff
  let _ := f.sectionsAlgebra W
  let _ := (X.presheaf.map (homOfLE le).op).hom.toAlgebra
  have : IsScalarTower A Γ(X, U) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq (algebraMap_sections_eq f le)
  obtain ⟨b, eq⟩ := basis W le aff
  let chart := LinearEquiv.ofBijective (f.kaehlerToSectionsₗ W)
    (f.kaehlerToSections_bijective_of_isAffineOpen aff)
  refine ⟨b.map chart, fun i => ?_⟩
  erw [Module.Basis.map_apply, eq]
  exact (res_toSh f le (η i)).symm

end AbelianVarieties.NOSProofs.DifferentialFrames.WedgeFrame
