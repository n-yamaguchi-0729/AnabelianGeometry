/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionSheafification
public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionNaturality
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection

/-! # Pure tensors under inverse image

The two orders of inverse image and sheafification have a common right
adjoint. Transport the tensor equation for the unit through the monoidal
localization comparison before taking any sections.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace AlgebraicGeometry.Scheme.Modules.PullbackTensorSections

private lemma transfer {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] {F H : C ⥤ D} {G : D ⥤ C}
    [F.Monoidal] [H.Monoidal] [G.LaxMonoidal]
    (a : F ⊣ G) (b : H ⊣ G) [b.IsMonoidal]
    (e : F ≅ H) (he : NatTrans.IsMonoidal e.hom)
    (hu : ∀ P, a.unit.app P ≫ G.map (e.hom.app P) = b.unit.app P) (P Q : C) :
    a.unit.app (P ⊗ Q) ≫ G.map (δ F P Q) =
      (a.unit.app P ⊗ₘ a.unit.app Q) ≫ μ G (F.obj P) (F.obj Q) := by
  have compatible : δ F P Q ≫ (e.hom.app P ⊗ₘ e.hom.app Q) =
      e.hom.app (P ⊗ Q) ≫ δ H P Q := by
    apply (cancel_epi (μ F P Q)).mp
    rw [← Category.assoc, Functor.Monoidal.μ_δ, Category.id_comp,
      ← Category.assoc, he.tensor P Q, Category.assoc,
      Functor.Monoidal.μ_δ, Category.comp_id]
  apply (cancel_mono (G.map (e.hom.app P ⊗ₘ e.hom.app Q))).mp
  rw [Category.assoc, ← G.map_comp, compatible, G.map_comp, ← Category.assoc,
    hu, b.unit_app_tensor_comp_map_δ, Category.assoc, ← μ_natural,
    ← Category.assoc, tensorHom_comp_tensorHom, hu, hu]

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

local instance presheafSectionsModule {Z : Scheme.{u}} (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule

/-- The forgetful functor from module sheaves to module presheaves. -/
abbrev ι (Z : Scheme.{u}) : Z.Modules ⥤ Z.PresheafOfModules :=
  SheafOfModules.toPMod Z.sheaf.obj Z.ringCatSheaf.property

/-- The adjunction between sheafification and the forgetful functor. -/
abbrev adj (Z : Scheme.{u}) : Modules.sheafify Z ⊣ ι Z :=
  SheafOfModules.sheafifyAdj Z.sheaf.obj Z.ringCatSheaf.property

/-- Pushforward on module presheaves along the given scheme morphism. -/
abbrev pf : X.PresheafOfModules ⥤ Y.PresheafOfModules :=
  PresheafOfModules.PullbackMonoidal.pf (TopologicalSpace.Opens.map f.base)
    (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c

local instance : (pf f).LaxMonoidal :=
  PresheafOfModules.pushforward_laxMonoidal
    (F := TopologicalSpace.Opens.map f.base) (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c

private abbrev pre : pullback₀ f ⊣ pf f :=
  PresheafOfModules.PullbackMonoidal.adj (TopologicalSpace.Opens.map f.base)
    (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c

local instance : (PresheafOfModules.pushforward.{u}
    (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom.hom).IsRightAdjoint :=
  (pre f).isRightAdjoint

local instance : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
  (pullbackPushforwardAdjunction f).isRightAdjoint

local instance (Z : Scheme.{u}) : (ι Z).LaxMonoidal := (adj Z).rightAdjointLaxMonoidal

private abbrev reflectThenPull : Modules.sheafify Y ⋙ Modules.pullback f ⊣ ι X ⋙ pf f :=
  (adj Y).comp (pullbackPushforwardAdjunction f)

private lemma comparisonMonoidal : NatTrans.IsMonoidal
    (F₁ := Modules.sheafify Y ⋙ Modules.pullback f) (F₂ := pullback₀ f ⋙ Modules.sheafify X)
    (SheafOfModules.sheafificationCompPullback f.toRingCatSheafHom).hom := by
  let W := SheafOfModules.presheafW (Opens.grothendieckTopology Y) Y.sheaf.obj
  have idMem : W.ContainsIdentities :=
    MorphismProperty.ContainsIdentities.inverseImage
      (P := (Opens.grothendieckTopology Y).W (A := AddCommGrpCat.{u}))
      (PresheafOfModules.toPresheaf (Y.sheaf.obj ⋙ forget₂ CommRingCat RingCat))
  have stable : W.IsMonoidal := SheafOfModules.presheafW_isMonoidal
    (J := Opens.grothendieckTopology Y) Y.sheaf.obj Y.ringCatSheaf.property
  exact Localization.Monoidal.lifting_isMonoidal (Modules.sheafify Y) W
      (Modules.pullback f) (pullback₀ f ⋙ Modules.sheafify X)

private lemma compMonoidal : ((pre f).comp (adj X)).IsMonoidal := by
  have : (adj X).IsMonoidal := ⟨rfl, fun _ _ => rfl⟩
  have : (pre f).IsMonoidal := by
    let := (pre f).leftAdjointOplaxMonoidal
    infer_instance
  infer_instance

private lemma comparison_eq :
    SheafOfModules.sheafificationCompPullback f.toRingCatSheafHom =
      Adjunction.leftAdjointUniq (reflectThenPull f) ((pre f).comp (adj X)) := rfl

private lemma unitComparison (P : Y.PresheafOfModules) :
    (reflectThenPull f).unit.app P ≫ (ι X ⋙ pf f).map
      ((SheafOfModules.sheafificationCompPullback f.toRingCatSheafHom).hom.app P) =
      ((pre f).comp (adj X)).unit.app P := by
  rw [comparison_eq]
  exact Adjunction.unit_leftAdjointUniq_hom_app (reflectThenPull f) ((pre f).comp (adj X)) P

private lemma tensorUnit (P Q : Y.PresheafOfModules) :
    (reflectThenPull f).unit.app (P ⊗ Q) ≫ (ι X ⋙ pf f).map
        (δ (Modules.sheafify Y ⋙ Modules.pullback f) P Q) =
      ((reflectThenPull f).unit.app P ⊗ₘ (reflectThenPull f).unit.app Q) ≫ μ (ι X ⋙ pf f) _ _ := by
  have := compMonoidal f
  refine transfer (reflectThenPull f) ((pre f).comp (adj X))
    (SheafOfModules.sheafificationCompPullback f.toRingCatSheafHom)
    (comparisonMonoidal f) (unitComparison f) P Q

private abbrev liftSection (P : Y.PresheafOfModules) (V : Y.Opens) (x : P.obj (op V)) :
    Γ((Modules.pullback f).obj ((Modules.sheafify Y).obj P), f ⁻¹ᵁ V) :=
  ((reflectThenPull f).unit.app P).app (op V) x

private lemma evaluate (P Q : Y.PresheafOfModules) (V : Y.Opens)
    (x : P.obj (op V)) (y : Q.obj (op V)) :
    (δ (Modules.sheafify Y ⋙ Modules.pullback f) P Q).app (f ⁻¹ᵁ V)
        (liftSection f (P ⊗ Q) V (x ⊗ₜ[Γ(Y, V)] y)) =
      tensorSections (liftSection f P V x) (liftSection f Q V y) := by
  have eq := congr($(tensorUnit f P Q).app (op V) (x ⊗ₜ[Γ(Y, V)] y))
  refine eq.trans ?_
  rw [Functor.LaxMonoidal.comp_μ]
  let A := (Modules.pullback f).obj ((Modules.sheafify Y).obj P)
  let B := (Modules.pullback f).obj ((Modules.sheafify Y).obj Q)
  change ((pf f).map (μ (ι X) A B)).app (op V)
    ((μ (pf f) ((ι X).obj A) ((ι X).obj B)).app (op V)
      ((((reflectThenPull f).unit.app P ⊗ₘ (reflectThenPull f).unit.app Q)).app (op V) (x ⊗ₜ[Γ(Y,
        V)] y))) = _
  erw [PresheafOfModules.PullbackMonoidal.tensorHom_app_tmul,
    PresheafOfModules.PullbackMonoidal.pf_μ_app_tmul]
  rfl

private lemma descend (L : Y.Modules) (V : Y.Opens) (s : Γ(L, V)) :
    ((Modules.pullback f).map ((adj Y).counit.app L)).app (f ⁻¹ᵁ V)
      (liftSection f ((ι Y).obj L) V s) = pullbackLocalSection f s := by
  have h := congr($((adj Y).right_triangle_components L).app (op V) s)
  exact (pullbackLocalSection_app f ((adj Y).counit.app L)
    (((adj Y).unit.app ((ι Y).obj L)).app (op V) s)).symm.trans
      (congrArg (pullbackLocalSection f (L := L) (U := V)) h)

end AlgebraicGeometry.Scheme.Modules.PullbackTensorSections

namespace AlgebraicGeometry.Scheme.Modules

open PullbackTensorSections

private theorem mapTensor {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    (F : C ⥤ D) (G : D ⥤ E) [F.OplaxMonoidal] [G.OplaxMonoidal]
    {P Q : C} {L M : D} (a : F.obj P ⟶ L) (b : F.obj Q ⟶ M) :
    G.map (δ F P Q ≫ (a ⊗ₘ b)) ≫ δ G L M =
      δ (F ⋙ G) P Q ≫ (G.map a ⊗ₘ G.map b) := by
  rw [G.map_comp, Category.assoc, ← δ_natural, comp_δ, Category.assoc]

private theorem tensorHom_eq {Y : Scheme.{u}} (L M : Y.Modules) :
    (tensorIsoSheafify L M).hom = δ (Modules.sheafify Y) L.val M.val ≫
      ((adj Y).counit.app L ⊗ₘ (adj Y).counit.app M) := rfl

private theorem pullHom_eq {X Y : Scheme.{u}} (φ : X ⟶ Y) (L M : Y.Modules) :
    (pullbackTensorObjIso φ L M).hom = δ (Modules.pullback φ) L M := rfl

private theorem naturalTensor {X Y : Scheme.{u}} (φ : X ⟶ Y) (L M : Y.Modules) :
    let P := L.val
    let Q := M.val
    (Modules.pullback φ).map (tensorIsoSheafify L M).hom ≫
      (pullbackTensorObjIso φ L M).hom =
      δ (Modules.sheafify Y ⋙ Modules.pullback φ) P Q ≫
        ((Modules.pullback φ).map ((adj Y).counit.app L) ⊗ₘ
          (Modules.pullback φ).map ((adj Y).counit.app M)) := by
    intro P Q
    rw [tensorHom_eq, pullHom_eq]
    exact mapTensor (Modules.sheafify Y) (Modules.pullback φ) (P := L.val)
      (Q := M.val) ((adj Y).counit.app L) ((adj Y).counit.app M)

private theorem naturalApp {X Y : Scheme.{u}} (φ : X ⟶ Y) (L M : Y.Modules)
    (U : Y.Opens) (z : (L.val ⊗ M.val).obj (op U)) :
    (pullbackTensorObjIso φ L M).hom.app (φ ⁻¹ᵁ U)
      (((Modules.pullback φ).map (tensorIsoSheafify L M).hom).app (φ ⁻¹ᵁ U)
        (liftSection φ (L.val ⊗ M.val) U z)) =
      ((Modules.pullback φ).map ((adj Y).counit.app L) ⊗ₘ
        (Modules.pullback φ).map ((adj Y).counit.app M)).app (φ ⁻¹ᵁ U)
        ((δ (Modules.sheafify Y ⋙ Modules.pullback φ) L.val M.val).app (φ ⁻¹ᵁ U)
          (liftSection φ (L.val ⊗ M.val) U z)) := by
  have result := congrArg (fun k => Hom.app k (φ ⁻¹ᵁ U) (liftSection φ (L.val ⊗ M.val) U z))
    (naturalTensor φ L M)
  dsimp only at result
  simp only [Hom.comp_app, CategoryTheory.comp_apply] at result
  exact result

private theorem liftTensor {X Y : Scheme.{u}} (φ : X ⟶ Y) {L M : Y.Modules}
    {U : Y.Opens} (s : Γ(L, U)) (t : Γ(M, U)) :
    pullbackLocalSection φ (tensorSections s t) =
      ((Modules.pullback φ).map (tensorIsoSheafify L M).hom).app (φ ⁻¹ᵁ U)
        (liftSection φ (L.val ⊗ M.val) U (s ⊗ₜ[Γ(Y, U)] t)) := by
  exact pullbackLocalSection_app φ (tensorIsoSheafify L M).hom
    (((adj Y).unit.app (L.val ⊗ M.val)).app (op U) (s ⊗ₜ[Γ(Y, U)] t))

theorem pullbackTensorObjIso_hom_app_pullbackLocalSection {X Y : Scheme.{u}}
    (φ : X ⟶ Y) {L M : Y.Modules} {U : Y.Opens} (s : Γ(L, U)) (t : Γ(M, U)) :
    (pullbackTensorObjIso φ L M).hom.app (φ ⁻¹ᵁ U)
        (pullbackLocalSection φ (tensorSections s t)) =
      tensorSections (pullbackLocalSection φ s) (pullbackLocalSection φ t) := by
  rw [liftTensor]
  refine (naturalApp φ L M U (s ⊗ₜ[Γ(Y, U)] t)).trans ?_
  erw [evaluate φ L.val M.val U s t, tensorHom_app_tensorSections, descend, descend]

end AlgebraicGeometry.Scheme.Modules

end
