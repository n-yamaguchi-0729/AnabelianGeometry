/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Final
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackMonoidal

/-! # Strong monoidality for finite-product preserving inverse image

Use the Stacks unit and tensor comparisons. The tensor calculation is made
on a limiting binary fan, so it can be repeated on its image without a
change of chosen products. Free representables then detect invertibility.
-/

@[expose] public section

universe u u₁ v₁ u₂ v₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Limits

lemma isIso_app_of_isColimit {𝒜 : Type*} [Category 𝒜] {ℬ : Type*} [Category ℬ]
    {J : Type*} [Category J] {H₁ H₂ : 𝒜 ⥤ ℬ} (τ : H₁ ⟶ H₂) {K : J ⥤ 𝒜} {c : Cocone K}
    (hc : IsColimit c) [PreservesColimit K H₁] [PreservesColimit K H₂]
    (h : ∀ j, IsIso (τ.app (K.obj j))) : IsIso (τ.app c.pt) := by
  let e : K ⋙ H₁ ≅ K ⋙ H₂ := NatIso.ofComponents (fun j => asIso (τ.app (K.obj j)))
    (fun f => τ.naturality (K.map f))
  let a := isColimitOfPreserves H₁ hc
  let b := (IsColimit.precomposeHomEquiv e (H₂.mapCocone c)).symm
    (isColimitOfPreserves H₂ hc)
  have eq : τ.app c.pt = (a.coconePointUniqueUpToIso b).hom := by
    apply a.hom_ext
    intro j
    rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
    exact τ.naturality (c.ι.app j)
  rw [eq]
  infer_instance

end CategoryTheory.Limits

namespace PresheafOfModules

section Scalars

variable {C : Type u₁} [Category.{v₁} C] {S T : Cᵒᵖ ⥤ CommRingCat.{u}}

/-- Forget commutativity in a morphism of presheaves of rings. -/
abbrev ringCatHom (φ : S ⟶ T) : S ⋙ forget₂ CommRingCat RingCat ⟶ T ⋙ forget₂ CommRingCat RingCat :=
  Functor.whiskerRight φ (forget₂ CommRingCat RingCat)

noncomputable instance restrictScalars_laxMonoidal (φ : S ⟶ T) :
    (restrictScalars (ringCatHom φ)).LaxMonoidal :=
  pushforwardLaxMonoidal (F := 𝟭 C) (R := T) (S := S) (ringCatHom φ)

variable {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) {R : Dᵒᵖ ⥤ CommRingCat.{u}}
    (φ : S ⟶ F.op ⋙ R)

noncomputable instance pushforward_laxMonoidal :
    (pushforward (R := R ⋙ forget₂ _ _) (ringCatHom φ)).LaxMonoidal :=
  pushforwardLaxMonoidal (F := F) (R := R) (S := S) (ringCatHom φ)

noncomputable instance pullback_oplaxMonoidal
    [(pushforward (R := R ⋙ forget₂ _ _) (ringCatHom φ)).IsRightAdjoint] :
    (pullback (R := R ⋙ forget₂ _ _) (ringCatHom φ)).OplaxMonoidal :=
  pullbackOplaxMonoidal (F := F) (R := R) (S := S) (ringCatHom φ)

end Scalars

local instance PullbackMonoidal.commRingAt {E : Type u₁} [Category.{v₁} E]
    (T : Eᵒᵖ ⥤ CommRingCat.{u}) (X : Eᵒᵖ) :
    CommRing ((T ⋙ forget₂ CommRingCat RingCat).obj X) :=
  inferInstanceAs (CommRing (T.obj X))

local instance PullbackMonoidal.moduleAt {E : Type u₁} [Category.{v₁} E]
    (T : Eᵒᵖ ⥤ CommRingCat.{u})
    (M : PresheafOfModules.{u} (T ⋙ forget₂ CommRingCat RingCat)) (X : Eᵒᵖ) :
    Module (T.obj X) (M.obj X) := (M.obj X).isModule

section Free

variable {C : Type u₁} [Category.{v₁} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
local notation "R'" => R ⋙ forget₂ CommRingCat RingCat

lemma freeObj_map_freeMk (T : Cᵒᵖ ⥤ Type u) {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : T.obj X) :
    (freeObj (R := R') T).map f (ModuleCat.freeMk x) = ModuleCat.freeMk (T.map f x) :=
  (ConcreteCategory.congr_hom ((freeAdjunctionUnit R' T).naturality f) x).symm

/-- The augmentation of the free module on a singleton is an isomorphism. -/
noncomputable def freeεIso :
    𝟙_ (PresheafOfModules.{u} R') ≅ (free R').obj (𝟙_ (Cᵒᵖ ⥤ Type u)) := by
  refine Iso.symm ?_
  refine isoMk (fun X => (ModuleCat.FreeMonoidal.εIso (R.obj X)).symm) ?_
  intro X Y f
  apply ModuleCat.free_hom_ext
  intro x
  change (ModuleCat.FreeMonoidal.εIso (R.obj Y)).inv
      ((freeObj (R := R') (𝟙_ (Cᵒᵖ ⥤ Type u))).map f (ModuleCat.freeMk x)) =
    R.map f ((ModuleCat.FreeMonoidal.εIso (R.obj X)).inv (ModuleCat.freeMk x))
  erw [freeObj_map_freeMk, ModuleCat.FreeMonoidal.εIso_inv_freeMk,
    ModuleCat.FreeMonoidal.εIso_inv_freeMk, map_one]

/-- Define the tensor comparison in the direction taking pairs to pure tensors. -/
noncomputable def freeμIso (F G : Cᵒᵖ ⥤ Type u) :
    (free R').obj F ⊗ (free R').obj G ≅ (free R').obj (F ⊗ G) := by
  refine Iso.symm ?_
  refine isoMk (fun X => (ModuleCat.FreeMonoidal.μIso (R.obj X) (F.obj X) (G.obj X)).symm) ?_
  intro X Y f
  apply ModuleCat.free_hom_ext
  intro z
  change (ModuleCat.FreeMonoidal.μIso (R.obj Y) (F.obj Y) (G.obj Y)).inv
      ((freeObj (R := R') (F ⊗ G)).map f (ModuleCat.freeMk z)) =
    ((free R').obj F ⊗ (free R').obj G).map f
      ((ModuleCat.FreeMonoidal.μIso (R.obj X) (F.obj X) (G.obj X)).inv (ModuleCat.freeMk z))
  erw [freeObj_map_freeMk, ModuleCat.FreeMonoidal.μIso_inv_freeMk,
    ModuleCat.FreeMonoidal.μIso_inv_freeMk, PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul,
    freeObj_map_freeMk, freeObj_map_freeMk]
  rfl

@[simp] lemma freeεIso_hom_app (X : Cᵒᵖ) :
    (freeεIso (R := R)).hom.app X = (ModuleCat.FreeMonoidal.εIso (R.obj X)).hom := rfl

@[simp] lemma freeμIso_hom_app (F G : Cᵒᵖ ⥤ Type u) (X : Cᵒᵖ) :
    (freeμIso (R := R) F G).hom.app X =
      (ModuleCat.FreeMonoidal.μIso (R.obj X) (F.obj X) (G.obj X)).hom := rfl

/-- The tensor and unit isomorphisms of the free module functor. -/
noncomputable def freeStructure : (free R').CoreMonoidal where
  εIso := freeεIso
  μIso := freeμIso
  left_unitality F := by
    ext1 X
    exact left_unitality (ModuleCat.free (R.obj X)) (F.obj X)
  right_unitality F := by
    ext1 X
    exact right_unitality (ModuleCat.free (R.obj X)) (F.obj X)
  associativity F G H := by
    ext1 X
    exact associativity (ModuleCat.free (R.obj X)) (F.obj X) (G.obj X) (H.obj X)
  μIso_hom_natural_left {F F'} f G := by
    ext1 X
    exact μ_natural_left (ModuleCat.free (R.obj X)) (f.app X) (G.obj X)
  μIso_hom_natural_right {F F'} G f := by
    ext1 X
    exact μ_natural_right (ModuleCat.free (R.obj X)) (G.obj X) (f.app X)

noncomputable instance free_monoidal : (free R').Monoidal :=
  Functor.CoreMonoidal.toMonoidal (freeStructure (R := R))

end Free

namespace PullbackMonoidal

section Product

variable {E : Type u} [SmallCategory E] {T : Eᵒᵖ ⥤ CommRingCat.{u}}
    {U V W : E} (a : W ⟶ U) (b : W ⟶ V)

local notation "T'" => T ⋙ forget₂ CommRingCat RingCat

private noncomputable def fanEquiv (Z : E) (h : IsLimit (BinaryFan.mk a b)) :
    (Z ⟶ W) ≃ ((Z ⟶ U) × (Z ⟶ V)) where
  toFun t := (t ≫ a, t ≫ b)
  invFun p := h.lift (BinaryFan.mk p.1 p.2)
  left_inv t := by
    apply h.hom_ext
    rintro ⟨j⟩
    cases j
    · exact h.fac (BinaryFan.mk (t ≫ a) (t ≫ b)) ⟨WalkingPair.left⟩
    · exact h.fac (BinaryFan.mk (t ≫ a) (t ≫ b)) ⟨WalkingPair.right⟩
  right_inv p := Prod.ext (h.fac (BinaryFan.mk p.1 p.2) ⟨WalkingPair.left⟩)
    (h.fac (BinaryFan.mk p.1 p.2) ⟨WalkingPair.right⟩)

private noncomputable def projectPair (h : IsLimit (BinaryFan.mk a b)) :
    yoneda.obj W ≅ yoneda.obj U ⊗ yoneda.obj V :=
  NatIso.ofComponents (fun Z => (fanEquiv a b Z.unop h).toIso) (by
    intro X Y f
    apply ConcreteCategory.hom_ext
    intro t
    exact Prod.ext (Category.assoc f.unop t a) (Category.assoc f.unop t b))

private noncomputable def splitPair (h : IsLimit (BinaryFan.mk a b)) :
    (free T').obj (yoneda.obj W) ≅
      (free T').obj (yoneda.obj U) ⊗ (free T').obj (yoneda.obj V) :=
  (free T').mapIso (projectPair a b h) ≪≫ (freeμIso _ _).symm

private theorem splitGenerator (h : IsLimit (BinaryFan.mk a b)) :
    (splitPair (T := T) a b h).hom.app (op W) (ModuleCat.freeMk (𝟙 W)) =
      (ModuleCat.freeMk a ⊗ₜ[T.obj (op W)] ModuleCat.freeMk b :
        (((free T').obj (yoneda.obj U)).obj (op W) ⊗
          ((free T').obj (yoneda.obj V)).obj (op W) :)) := by
  have move := ModuleCat.free_map_apply (R := T.obj (op W))
    ((projectPair a b h).hom.app (op W)) (𝟙 W)
  change (ModuleCat.FreeMonoidal.μIso (T.obj (op W)) _ _).inv
    ((ModuleCat.free (T.obj (op W))).map ((projectPair a b h).hom.app (op W))
      (ModuleCat.freeMk (𝟙 W))) = _
  erw [move, ModuleCat.FreeMonoidal.μIso_inv_freeMk]
  change ModuleCat.freeMk (𝟙 W ≫ a) ⊗ₜ[T.obj (op W)] ModuleCat.freeMk (𝟙 W ≫ b) = _
  rw [Category.id_comp, Category.id_comp]
  rfl

end Product

lemma tensorHom_app_tmul {E : Type u} [SmallCategory E] {T : Eᵒᵖ ⥤ CommRingCat.{u}}
    {M₁ M₂ M₃ M₄ : PresheafOfModules.{u} (T ⋙ forget₂ CommRingCat RingCat)}
    (f : M₁ ⟶ M₂) (g : M₃ ⟶ M₄) (X : Eᵒᵖ) (m : M₁.obj X) (n : M₃.obj X) :
    DFunLike.coe (α := (M₁.obj X ⊗ M₃.obj X :)) (β := fun _ => (M₂.obj X ⊗ M₄.obj X :))
      ((f ⊗ₘ g).app X).hom (m ⊗ₜ[T.obj X] n) = f.app X m ⊗ₜ[T.obj X] g.app X n := by
  exact ModuleCat.MonoidalCategory.tensorHom_tmul (f.app X) (g.app X) m n

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)
  {R : Dᵒᵖ ⥤ CommRingCat.{u}} {S : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ F.op ⋙ R)

local notation "R'" => R ⋙ forget₂ CommRingCat RingCat
local notation "S'" => S ⋙ forget₂ CommRingCat RingCat

/-- Direct image of modules along the given ring map. -/
noncomputable abbrev pf : PresheafOfModules.{u} R' ⥤ PresheafOfModules.{u} S' :=
  pushforward (F := F) (ringCatHom φ)
/-- Inverse image of modules along the given ring map. -/
noncomputable abbrev pb : PresheafOfModules.{u} S' ⥤ PresheafOfModules.{u} R' :=
  pullback (F := F) (ringCatHom φ)
/-- The inverse image and direct image adjunction. -/
noncomputable abbrev adj : pb F φ ⊣ pf F φ :=
  pullbackPushforwardAdjunction (F := F) (R := R') (S := S') (ringCatHom φ)

/-- The free module on a representable presheaf on the source. -/
noncomputable abbrev gS (U : C) : PresheafOfModules.{u} S' := (free S').obj (yoneda.obj U)
/-- The free module on a representable presheaf on the target. -/
noncomputable abbrev gR (V : D) : PresheafOfModules.{u} R' := (free R').obj (yoneda.obj V)

lemma pf_μ_app_tmul (M N : PresheafOfModules.{u} R') (W : C)
    (m : M.obj (op (F.obj W))) (n : N.obj (op (F.obj W))) :
    DFunLike.coe (α := (((pf F φ).obj M).obj (op W) ⊗ ((pf F φ).obj N).obj (op W) :))
      (β := fun _ => ((pf F φ).obj (M ⊗ N)).obj (op W))
      ((μ (pf F φ) M N).app (op W)).hom ((show ((pf F φ).obj M).obj (op W) from m) ⊗ₜ[S.obj (op W)]
        (show ((pf F φ).obj N).obj (op W) from n)) = m ⊗ₜ[R.obj (op (F.obj W))] n := by
  exact pushforwardMu_app_tmul (S := S) (R := R) (F := F) (ringCatHom φ) M N (op W) m n

/-- The adjunction represents evaluation at a free generator after pullback. -/
noncomputable def adjointRepresentation (U : C) :
    (pf F φ ⋙ coyoneda.obj (op (gS U))).CorepresentableBy ((pb F φ).obj (gS U)) where
  homEquiv {N} := (adj F φ).homEquiv _ N
  homEquiv_comp g f := (adj F φ).homEquiv_naturality_right f g

/-- Both objects corepresent evaluation at the image of U. -/
noncomputable def e (U : C) : (pb F φ).obj (gS U) ≅ gR (F.obj U) :=
  (adjointRepresentation F φ U).uniqueUpToIso
    (pushforwardCompCoyonedaFreeYonedaCorepresentableBy
      (F := F) (R := R') (S := S') (ringCatHom φ) U)

private theorem liftBasis {U W : C} (a : W ⟶ U) :
    (e F φ U).hom.app (op (F.obj W))
      (pullbackAdjUnit (S := S) (R := R) (F := F) (ringCatHom φ) (gS U)
        (op W) (ModuleCat.freeMk a)) =
        (ModuleCat.freeMk (F.map a) : (gR (R := R) (F.obj U)).obj (op (F.obj W))) := by
  let t := ((adj F φ).homEquiv _ _) (e F φ U).hom
  have start : t.app (op U) (ModuleCat.freeMk (𝟙 U)) =
      (ModuleCat.freeMk (𝟙 (F.obj U)) : (gR (R := R) (F.obj U)).obj (op (F.obj U))) := by
    change freeYonedaEquiv (((adj F φ).homEquiv _ _)
      (((adj F φ).homEquiv _ _).symm
        ((pushforwardCompCoyonedaFreeYonedaCorepresentableBy
      (F := F) (R := R') (S := S') (ringCatHom φ) U).homEquiv (𝟙 _)))) = _
    rw [Equiv.apply_symm_apply]
    change freeYonedaEquiv ((freeYonedaEquiv
      (M := (pf F φ).obj (gR (F.obj U))) (X := U)).symm
      (ModuleCat.freeMk (𝟙 (F.obj U)))) = _
    exact Equiv.apply_symm_apply _ _
  refine (homEquiv_app_pullbackAdjUnit (F := F) (S := S) (R := R) (ringCatHom φ) (e F φ U).hom
    (op W) (ModuleCat.freeMk a)).symm.trans ?_
  have res : (gS (S := S) U).map a.op (ModuleCat.freeMk (𝟙 U)) = ModuleCat.freeMk a := by
    refine (freeObj_map_freeMk (R := S) (yoneda.obj U) a.op (𝟙 U)).trans ?_
    change ModuleCat.freeMk (a ≫ 𝟙 U) = _
    rw [Category.comp_id]
  have nat := naturality_apply t a.op (ModuleCat.freeMk (𝟙 U))
  rw [res, start] at nat
  refine nat.trans ?_
  refine (freeObj_map_freeMk (R := R) (yoneda.obj (F.obj U)) (F.map a).op (𝟙 (F.obj U))).trans ?_
  change ModuleCat.freeMk (F.map a ≫ 𝟙 (F.obj U)) = _
  rw [Category.comp_id]

/-- A commuting square for any binary fan whose image is also limiting. -/
private theorem mapFan {W U V : C} (a : W ⟶ U) (b : W ⟶ V)
    (h : IsLimit (BinaryFan.mk a b)) (k : IsLimit (BinaryFan.mk (F.map a) (F.map b))) :
    (pb F φ).map (splitPair (T := S) a b h).hom ≫
      δ (pb F φ) (gS U) (gS V) ≫ ((e F φ U).hom ⊗ₘ (e F φ V).hom) =
    (e F φ W).hom ≫ (splitPair (T := R) (F.map a) (F.map b) k).hom := by
  apply ((adj F φ).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left]
  apply freeYonedaEquiv.injective
  let r := splitPair (T := R) (F.map a) (F.map b) k
  let c := δ (pb F φ) (gS U) (gS V) ≫ ((e F φ U).hom ⊗ₘ (e F φ V).hom)
  change (((adj F φ).homEquiv _ _ c).app (op W))
      ((splitPair (T := S) a b h).hom.app (op W) (ModuleCat.freeMk (𝟙 W))) =
    (((adj F φ).homEquiv _ _ ((e F φ W).hom ≫ r.hom)).app (op W)) (ModuleCat.freeMk (𝟙 W))
  rw [splitGenerator]
  erw [homEquiv_app_pullbackAdjUnit (F := F) (S := S) (R := R) (ringCatHom φ),
    homEquiv_app_pullbackAdjUnit (F := F) (S := S) (R := R) (ringCatHom φ)]
  unfold c
  simp only [comp_app, ModuleCat.comp_apply]
  erw [delta_pullbackAdjUnit_tmul (F := F) (S := S) (R := R) (ringCatHom φ), tensorHom_app_tmul,
    liftBasis, liftBasis, liftBasis, F.map_id]
  exact (splitGenerator (T := R) (F.map a) (F.map b) k).symm

private theorem coproductTest {ℬ : Type*} [Category ℬ] {A B : PresheafOfModules.{u} S' ⥤ ℬ}
    [PreservesColimitsOfSize.{u, u} A] [PreservesColimitsOfSize.{u, u} B]
    (t : A ⟶ B) (test : ∀ U : C, IsIso (t.app (gS U))) (P : PresheafOfModules.{u} S') :
    IsIso (t.app P.freeYonedaCoproduct) := by
  apply isIso_app_of_isColimit t (coproductIsCoproduct (Elements.freeYoneda (M := P)))
  intro z
  exact test z.as.obj.unop

lemma isIso_app_of_freeYoneda {ℬ : Type*} [Category ℬ]
    {H₁ H₂ : PresheafOfModules.{u} S' ⥤ ℬ}
    [PreservesColimitsOfSize.{u, u} H₁] [PreservesColimitsOfSize.{u, u} H₂] (τ : H₁ ⟶ H₂)
    (h : ∀ U : C, IsIso (τ.app (gS U))) (M : PresheafOfModules.{u} S') : IsIso (τ.app M) := by
  have : PreservesColimitsOfSize.{0, 0} H₁ := preservesSmallestColimits_of_preservesColimits H₁
  have : PreservesColimitsOfSize.{0, 0} H₂ := preservesSmallestColimits_of_preservesColimits H₂
  apply isIso_app_of_isColimit τ M.isColimitFreeYonedaCoproductsCokernelCofork
  intro j
  cases j <;> exact coproductTest (S := S) τ h _

instance : PreservesColimitsOfSize.{u, u} (pb F φ) :=
  (adj F φ).leftAdjoint_preservesColimits

variable [HasFiniteProducts C] [HasFiniteProducts D] [PreservesFiniteProducts F]

instance isIso_δ_gS (U V : C) : IsIso (δ (pb F φ) (gS U) (gS V)) := by
  let a := (pb F φ).map (splitPair (T := S) _ _ (prodIsProd U V)).hom
  let b := (e F φ U).hom ⊗ₘ (e F φ V).hom
  let d := δ (pb F φ) (gS U) (gS V)
  have : IsIso (a ≫ d ≫ b) := by
    unfold a d b
    rw [mapFan F φ _ _ (prodIsProd U V)
      (mapIsLimitOfPreservesOfIsLimit F _ _ (prodIsProd U V))]
    infer_instance
  have : IsIso (d ≫ b) := IsIso.of_isIso_comp_left a _
  exact IsIso.of_isIso_comp_right d b

omit [HasFiniteProducts D] in
private theorem δ_rightFree (A : PresheafOfModules.{u} S') (V : C) :
    IsIso (δ (pb F φ) A (gS V)) := by
  let t : tensorRight (gS (S := S) V) ⋙ pb F φ ⟶ pb F φ ⋙ tensorRight ((pb F φ).obj (gS V)) :=
    { app := fun P => δ (pb F φ) P (gS V)
      naturality := fun _ _ f => (δ_natural_left (pb F φ) f (gS V)).symm }
  exact isIso_app_of_freeYoneda (S := S) t (fun U => isIso_δ_gS F φ U V) A

instance isIso_δ (A B : PresheafOfModules.{u} S') : IsIso (δ (pb F φ) A B) := by
  let t : tensorLeft A ⋙ pb F φ ⟶ pb F φ ⋙ tensorLeft ((pb F φ).obj A) :=
    { app := fun P => δ (pb F φ) A P
      naturality := fun _ _ f => (δ_natural_right (pb F φ) A f).symm }
  exact isIso_app_of_freeYoneda (S := S) t (δ_rightFree F φ A) B

instance isIso_η : IsIso (η (pb F φ)) :=
  isIso_eta (S := S) (R := R) (F := F) (ringCatHom φ)

noncomputable instance pullback_monoidal : (pb F φ).Monoidal :=
  Functor.Monoidal.ofOplaxMonoidal (pb F φ)

end PullbackMonoidal

noncomputable instance pullback_monoidal' {C D : Type u} [SmallCategory C] [SmallCategory D]
    [HasFiniteProducts C] [HasFiniteProducts D] (F : C ⥤ D) [PreservesFiniteProducts F]
    {R : Dᵒᵖ ⥤ CommRingCat.{u}} {S : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ F.op ⋙ R) :
    (pullback (R := R ⋙ forget₂ _ _) (ringCatHom φ)).Monoidal :=
  PullbackMonoidal.pullback_monoidal F φ

end PresheafOfModules
