/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.MonoidalClosed

/-! # Arrow coordinates for the closed structure on module presheaves

Evaluation on every arrow embeds the families into a product of modules
over the base ring. This works without smallness assumptions. On small
sites the resulting module presheaf is canonically the Stacks internal
Hom, so we can transport the tensor adjunction.
-/

@[expose] public section

noncomputable section

universe u v' u'

open CategoryTheory MonoidalCategory Limits Opposite

namespace PresheafOfModules

section general

variable {C : Type u'} [Category.{v'} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  (F N : PresheafOfModules.{u} (R ⋙ forget₂ _ _))

namespace InternalHom

lemma map_id_apply (M : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) (X : Cᵒᵖ) (x : M.obj X) :
    M.map (𝟙 X) x = x :=
  ConcreteCategory.congr_hom (M.presheaf.map_id X) x

/-- A linear map for each arrow out of the given object. -/
abbrev PiFamily (X : Cᵒᵖ) : Type (max u u' v') :=
  ∀ ⦃Y : Cᵒᵖ⦄ (_ : X ⟶ Y), (F.obj Y →ₗ[R.obj Y] N.obj Y)

variable {F N} in
/-- Compatibility with restriction along a second arrow. -/
def IsNatural {X : Cᵒᵖ} (φ : PiFamily F N X) : Prop :=
  ∀ ⦃Y Z : Cᵒᵖ⦄ (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj Y), N.map g (φ f x) = φ (f ≫ g) (F.map g x)

/-- The compatibility equations are additive in the components. -/
def naturalFamilies (X : Cᵒᵖ) : AddSubgroup (PiFamily F N X) where
  carrier := {φ | IsNatural (F := F) (N := N) (X := X) φ}
  zero_mem' := fun _ _ _ g _ => (N.map g).hom.map_zero
  neg_mem' := by
    intro a ha U V i j m
    change N.map j (-a i m) = -a (i ≫ j) (F.map j m)
    erw [(N.map j).hom.map_neg, ha i j m]
    rfl
  add_mem' := by
    intro a b ha hb U V i j m
    change N.map j (a i m + b i m) = a (i ≫ j) (F.map j m) + b (i ≫ j) (F.map j m)
    erw [(N.map j).hom.map_add, ha i j m, hb i j m]
    rfl

variable {F N}

@[ext] lemma naturalFamilies_ext {X : Cᵒᵖ} {φ ψ : naturalFamilies F N X}
    (h : ∀ ⦃Y : Cᵒᵖ⦄ (f : X ⟶ Y) (x : F.obj Y), φ.val f x = ψ.val f x) : φ = ψ :=
  by
    apply Subtype.ext
    funext Y f
    exact LinearMap.ext (fun x => h f x)

lemma naturality {X : Cᵒᵖ} (φ : naturalFamilies F N X) ⦃Y Z : Cᵒᵖ⦄ (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : F.obj Y) : N.map g (φ.val f x) = φ.val (f ≫ g) (F.map g x) := φ.property f g x

lemma congr_app {X : Cᵒᵖ} (φ : naturalFamilies F N X) {Y : Cᵒᵖ} {f g : X ⟶ Y} (h : f = g)
    (x : F.obj Y) : φ.val f x = φ.val g x := congrArg (fun k => φ.val k x) h

theorem along {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (a : R.obj X) :
    R.map (f ≫ g) a = R.map g (R.map f a) :=
  ConcreteCategory.congr_hom (R.map_comp f g) a

instance (X : Cᵒᵖ) : SMul (R.obj X) (naturalFamilies F N X) :=
  ⟨fun a φ => ⟨fun _ i => R.map i a • φ.val i, fun _ Z i j m =>
    (N.map_smul j (R.map i a) (φ.val i m)).trans
      (congrArg₂ (fun (b : R.obj Z) (z : N.obj Z) => b • z)
        (along i j a).symm (naturality φ i j m))⟩⟩

@[simp] lemma smul_app {X : Cᵒᵖ} (r : R.obj X) (φ : naturalFamilies F N X) {Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : F.obj Y) : (r • φ).val f x = R.map f r • φ.val f x := rfl
@[simp] lemma add_app {X : Cᵒᵖ} (φ ψ : naturalFamilies F N X) {Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : F.obj Y) : (φ + ψ).val f x = φ.val f x + ψ.val f x := rfl
@[simp] lemma zero_app {X : Cᵒᵖ} {Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : F.obj Y) : (0 : naturalFamilies F N X).val f x = 0 := rfl
@[simp] lemma neg_app {X : Cᵒᵖ} (φ : naturalFamilies F N X) {Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : F.obj Y) : (-φ).val f x = - φ.val f x := rfl
@[simp] lemma sub_app {X : Cᵒᵖ} (φ ψ : naturalFamilies F N X) {Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : F.obj Y) : (φ - ψ).val f x = φ.val f x - ψ.val f x := rfl

/-- Retain every value, with scalars restricted along its indexing arrow. -/
def coordinates (X : Cᵒᵖ) : naturalFamilies F N X →+
    ∀ (Y : Cᵒᵖ) (f : X ⟶ Y), F.obj Y →
      (ModuleCat.restrictScalars (R.map f).hom).obj (N.obj Y) where
  toFun φ _ f m := φ.val f m
  map_zero' := rfl
  map_add' _ _ := rfl

instance (X : Cᵒᵖ) : Module (R.obj X) (naturalFamilies F N X) :=
  Function.Injective.module (R.obj X) (coordinates (F := F) (N := N) X)
    (fun {_ _} e => naturalFamilies_ext fun Y f x =>
      congrArg (fun p => p Y f x) e)
    (fun _ _ => rfl)

variable (F N)

/-- Restrict a natural family by precomposing its indexing arrows. -/
def restrict {X X' : Cᵒᵖ} (h : X ⟶ X') : naturalFamilies F N X →+ naturalFamilies F N X' where
  toFun φ := ⟨fun _ g => φ.val (h ≫ g), fun _ _ i j m =>
    (naturality φ (h ≫ i) j m).trans (congr_app φ (Category.assoc h i j) _)⟩
  map_add' _ _ := rfl
  map_zero' := rfl

@[simp] lemma restrict_app {X X' : Cᵒᵖ} (h : X ⟶ X') (φ : naturalFamilies F N X) {Y : Cᵒᵖ}
    (f : X' ⟶ Y) (x : F.obj Y) : (restrict F N h φ).val f x = φ.val (h ≫ f) x := rfl

/-- The abelian presheaf of natural families. -/
@[simps obj] def presheaf : Cᵒᵖ ⥤ Ab.{max u u' v'} where
  obj X := AddCommGrpCat.of (naturalFamilies F N X)
  map h := AddCommGrpCat.ofHom (restrict F N h)
  map_id X := by
    ext φ Y f x
    exact congr_app φ (Category.id_comp f) x
  map_comp i j := by
    ext φ Y f x
    exact congr_app φ (Category.assoc i j f) x

@[simp] lemma presheaf_map_apply {X X' : Cᵒᵖ} (h : X ⟶ X') (φ : naturalFamilies F N X) {Y : Cᵒᵖ}
    (f : X' ⟶ Y) (x : F.obj Y) : ((presheaf F N).map h φ).val f x = φ.val (h ≫ f) x := rfl

instance (X : Cᵒᵖ) : Module ((R ⋙ forget₂ CommRingCat RingCat).obj X) ((presheaf F N).obj X) :=
  inferInstanceAs (Module (R.obj X) (naturalFamilies F N X))

variable {N} in
/-- Postcomposition with a morphism of module presheaves. -/
def postcomp {N' : PresheafOfModules.{u} (R ⋙ forget₂ _ _)} (ψ : N ⟶ N') (X : Cᵒᵖ) :
    naturalFamilies F N X →+ naturalFamilies F N' X where
  toFun φ := ⟨fun Y f => LinearMap.comp
      (show N.obj Y →ₗ[R.obj Y] N'.obj Y from (ψ.app Y).hom) (φ.val f),
    fun _ Z i j m => (naturality_apply ψ j (φ.val i m)).symm.trans
      (congrArg (ψ.app Z) (naturality φ i j m))⟩
  map_add' _ _ := naturalFamilies_ext fun Y _ _ => (ψ.app Y).hom.map_add _ _
  map_zero' := naturalFamilies_ext fun Y _ _ => (ψ.app Y).hom.map_zero

@[simp] lemma postcomp_app {N' : PresheafOfModules.{u} (R ⋙ forget₂ _ _)} (ψ : N ⟶ N') {X : Cᵒᵖ}
    (φ : naturalFamilies F N X) {Y : Cᵒᵖ} (f : X ⟶ Y) (x : F.obj Y) :
    (postcomp F ψ X φ).val f x = ψ.app Y (φ.val f x) := rfl

namespace IsSheafAux

/-- Regard an arrow family as a natural transformation over the slice. -/
def toPresheafHom (X : Cᵒᵖ) (φ : naturalFamilies F N X) :
  (presheafHom F.presheaf N.presheaf).obj X where
  app U := AddCommGrpCat.ofHom (φ.val U.unop.hom.op).toAddMonoidHom
  naturality {U V} f := by
    ext m
    have e : V.unop.hom.op = U.unop.hom.op ≫ f.unop.left.op := by
      rw [← op_comp, Over.w f.unop]
    exact (congr_app φ e (F.map f.unop.left.op m)).trans
      (naturality φ U.unop.hom.op f.unop.left.op m).symm

variable {F N} in
/-- Evaluation of a presheaf morphism at a slice object. -/
abbrev appAt {X : Cᵒᵖ} (s : (presheafHom F.presheaf N.presheaf).obj X) (U : (Over X.unop)ᵒᵖ)
    (m : F.obj (op U.unop.left)) : N.obj (op U.unop.left) := s.app U m

lemma appAt_toPresheafHom (X : Cᵒᵖ) (φ : naturalFamilies F N X) (U : (Over X.unop)ᵒᵖ)
    (m : F.obj (op U.unop.left)) :
    appAt (toPresheafHom F N X φ) U m = φ.val U.unop.hom.op m := rfl

end IsSheafAux

end InternalHom

open InternalHom

/-- The internal Hom object built from natural families. -/
@[simps! obj] noncomputable def ihomObj : PresheafOfModules.{max u u' v'} (R ⋙ forget₂ _ _) :=
  ofPresheaf (InternalHom.presheaf F N) fun _ _ i a φ =>
    naturalFamilies_ext fun _ f x =>
      congrArg (fun r => r • φ.val (i ≫ f) x) (InternalHom.along i f a)

@[simp] lemma ihomObj_map_val {X X' : Cᵒᵖ} (h : X ⟶ X') (φ : (ihomObj F N).obj X) {Y : Cᵒᵖ}
    (f : X' ⟶ Y) (x : F.obj Y) :
    ((ihomObj F N).map h φ).val f x = φ.val (h ≫ f) x := rfl

variable {N} in
/-- The internal Hom map induced by postcomposition. -/
noncomputable def ihomMap {N' : PresheafOfModules.{u} (R ⋙ forget₂ _ _)} (ψ : N ⟶ N') :
    ihomObj F N ⟶ ihomObj F N' where
  app X := ModuleCat.ofHom
    { toFun := postcomp F ψ X
      map_add' := (postcomp F ψ X).map_add
      map_smul' := fun _ _ => naturalFamilies_ext fun Y _ _ => (ψ.app Y).hom.map_smul _ _ }
  naturality {X Y} f := by
    ext φ
    rfl

@[simp] lemma ihomMap_app_val {N' : PresheafOfModules.{u} (R ⋙ forget₂ _ _)} (ψ : N ⟶ N')
    {X : Cᵒᵖ} (φ : (ihomObj F N).obj X) {Y : Cᵒᵖ} (f : X ⟶ Y) (x : F.obj Y) :
    ((ihomMap F ψ).app X φ).val f x = ψ.app Y (φ.val f x) := rfl

/-- The internal Hom functor in the second argument. -/
noncomputable def ihomFunctor :
    PresheafOfModules.{u} (R ⋙ forget₂ _ _) ⥤ PresheafOfModules.{max u u' v'} (R ⋙ forget₂ _ _)
      where
  obj N := ihomObj F N
  map ψ := ihomMap F ψ
  map_id _ := by ext X φ; rfl
  map_comp _ _ := by ext X φ; rfl

@[simp] lemma ihomFunctor_obj (N' : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) :
    (ihomFunctor F).obj N' = ihomObj F N' := rfl
@[simp] lemma ihomFunctor_map {N' N'' : PresheafOfModules.{u} (R ⋙ forget₂ _ _)} (ψ : N' ⟶ N'') :
    (ihomFunctor F).map ψ = ihomMap F ψ := rfl

end general

section closed

variable {C : Type u} [Category.{u} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  (F : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) {G N : PresheafOfModules.{u} (R ⋙ forget₂ _ _)}

local instance commRingAt (X : Cᵒᵖ) : CommRing ((R ⋙ forget₂ CommRingCat RingCat).obj X) :=
  inferInstanceAs (CommRing (R.obj X))

namespace InternalHom

namespace IsSheafAux

variable (N)

/-- Evaluate a section of the slice internal Hom along one arrow. -/
def readArrow {X Y : Cᵒᵖ} (s : (ihom F N).obj X) (i : X ⟶ Y) :
    F.obj Y →ₗ[R.obj Y] N.obj Y where
  toFun := (ihomVal s).app (op (Over.mk i.unop))
  map_add' := ((ihomVal s).app (op (Over.mk i.unop))).hom.map_add
  map_smul' a m := ConcreteCategory.congr_hom
    ((show IsLinearSection F N (ihomVal s) from s.property) (op (Over.mk i.unop)) a) m

/-- Coordinates on Stacks' internal Hom. The isomorphism is linear because
the source and target scalar actions agree on linear sections. -/
def sliceEquiv (X : Cᵒᵖ) :
    (ihomObj F N).obj X ≃ₗ[(R ⋙ forget₂ CommRingCat RingCat).obj X] (ihom F N).obj X where
  toFun φ := ⟨toPresheafHom F N X φ, by
    intro U a
    ext m
    exact (φ.val U.unop.hom.op).map_smul a m⟩
  invFun s := ⟨fun _ i => readArrow F N s i, by
    intro Y Z i j m
    let k : Over.mk (j.unop ≫ i.unop) ⟶ Over.mk i.unop := Over.homMk j.unop rfl
    exact (ConcreteCategory.congr_hom ((ihomVal s).naturality k.op) m).symm⟩
  left_inv _ := naturalFamilies_ext fun _ _ _ => rfl
  right_inv s := by
    apply Subtype.ext
    change (_ : coindSections F N.presheaf X) = _
    ext U m
    rfl
  map_add' _ _ := by
    apply Subtype.ext
    change (_ : coindSections F N.presheaf X) = _
    ext U m
    rfl
  map_smul' a φ := by
    apply Subtype.ext
    change (_ : coindSections F N.presheaf X) = _
    ext U m
    exact ((φ.val U.unop.hom.op).map_smul (R.map U.unop.hom.op a) m).symm

/-- Comparison with the internal Hom defined using slice categories. -/
def sliceIso : ihomObj F N ≅ ihom F N :=
  isoMk (fun X => (sliceEquiv F N X).toModuleIso) (by
    intro X Y f
    ext φ
    rfl)

end IsSheafAux

open IsSheafAux

/-- Tensor transposition in arrow coordinates. -/
def transpose : (F ⊗ G ⟶ N) ≃ (G ⟶ ihomObj F N) :=
  (ihomHomEquiv (M := F) (L := G) (N := N)).trans
    { toFun := fun t => t ≫ (sliceIso F N).inv
      invFun := fun t => t ≫ (sliceIso F N).hom
      left_inv := fun t => by dsimp only; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      right_inv := fun t => by dsimp only; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] }

/-- The family obtained by fixing a section of the second tensor factor. -/
noncomputable def curryFamily (θ : F ⊗ G ⟶ N) {X : Cᵒᵖ} (y : G.obj X) : naturalFamilies F N X :=
  (transpose F θ).app X y

@[simp] lemma curryFamily_app (θ : F ⊗ G ⟶ N) {X : Cᵒᵖ} (y : G.obj X) {Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : F.obj Y) : (curryFamily F θ y).val f x = θ.app Y (x ⊗ₜ[R.obj Y] G.map f y) := rfl

end InternalHom

open InternalHom

/-- Transpose a map out of a tensor product. -/
noncomputable def curry' (θ : F ⊗ G ⟶ N) : G ⟶ ihomObj F N :=
  transpose F θ

@[simp] lemma curry'_app_val (θ : F ⊗ G ⟶ N) {X : Cᵒᵖ} (y : G.obj X) {Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : F.obj Y) : ((curry' F θ).app X y).val f x = θ.app Y (x ⊗ₜ[R.obj Y] G.map f y) := rfl

/-- Recover a map out of the tensor product from its transpose. -/
noncomputable def uncurry' (κ : G ⟶ ihomObj F N) : F ⊗ G ⟶ N :=
  (transpose F).symm κ

/-- Evaluate the uncurried morphism on one object. -/
noncomputable def uncurryApp (κ : G ⟶ ihomObj F N) (X : Cᵒᵖ) : (F ⊗ G).obj X ⟶ N.obj X :=
  (uncurry' F κ).app X

lemma uncurry'_curry' (θ : F ⊗ G ⟶ N) : uncurry' F (curry' F θ) = θ :=
  (transpose F).symm_apply_apply θ

lemma curry'_uncurry' (κ : G ⟶ ihomObj F N) : curry' F (uncurry' F κ) = κ :=
  (transpose F).apply_symm_apply κ

/-- Tensoring on the left is left adjoint to internal Hom. -/
noncomputable def tensorIhomAdj : tensorLeft F ⊣ ihomFunctor F :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G N => transpose F
      homEquiv_naturality_left_symm := fun {G G' N} γ κ => by
        apply (transpose F).injective
        erw [Equiv.apply_symm_apply]
      homEquiv_naturality_right := fun _ _ => by
        ext X y
        exact naturalFamilies_ext fun _ _ _ => rfl }

noncomputable instance instMonoidalClosed :
    MonoidalClosed (PresheafOfModules.{u} (R ⋙ forget₂ _ _)) where
  closed F := { rightAdj := ihomFunctor F, adj := tensorIhomAdj F }

end closed

end PresheafOfModules
