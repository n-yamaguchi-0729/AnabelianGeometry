/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.InternalHomCoherent.RestrictOpenSections
public import StacksFrontier.AlgebraicGeometry.InternalHomCoherent.TopSections
public import Nyll.SchemeTheory.Modules.InternalHomSheaf
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections

/-!
# Internal hom sections and module morphisms

Identifies internal hom sections with natural linear families and morphisms of restricted modules.
-/

@[expose] public section

universe u v' u'

open CategoryTheory MonoidalCategory Limits Opposite
open scoped TensorProduct

attribute [simp] PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom

noncomputable section

namespace PresheafOfModules

variable {C : Type u} [Category.{u} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  (F : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) {G N N' : PresheafOfModules.{u} (R ⋙ forget₂ _ _)}

end PresheafOfModules

end

namespace CategoryTheory.MonoidalClosed

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [MonoidalClosed C]

theorem unitIsoSelf_hom_eq (X : C) :
    (unitIsoSelf X).hom = (λ_ _).inv ≫ (ihom.ev (𝟙_ C)).app X := by
  refine (Category.comp_id _).symm.trans ?_
  exact conjugateEquiv_counit (ihom.adjunction (𝟙_ C)) (Adjunction.id (C := C))
    (leftUnitorNatIso C).inv X

end CategoryTheory.MonoidalClosed

noncomputable section

open CategoryTheory.Functor.LaxMonoidal

private theorem reflective_curry {A B : Type*} [Category* A] [Category* B]
    [MonoidalCategory B] [SymmetricCategory B] [MonoidalClosed B] [MonoidalCategory A]
    {L : B ⥤ A} [L.Monoidal] {R : A ⥤ B} [R.Faithful] [R.Full] (adj : L ⊣ R)
    {M P N : A} (θ : M ⊗ P ⟶ N) :
    let _ := Monoidal.Reflective.monoidalClosed adj
    let _ := adj.rightAdjointLaxMonoidal
    R.map (MonoidalClosed.curry θ) =
      MonoidalClosed.curry (μ R M P ≫ R.map θ) ≫
        adj.unit.app ((ihom (R.obj M)).obj (R.obj N)) := by
  let _ := Monoidal.Reflective.monoidalClosed adj
  let _ := adj.rightAdjointLaxMonoidal
  dsimp only
  have hm : μ R M P = adj.unit.app _ ≫ R.map
      (Functor.OplaxMonoidal.δ L _ _ ≫ (adj.counit.app M ⊗ₘ adj.counit.app P)) := rfl
  have hc (f : R.obj M ⊗ R.obj P ⟶ R.obj N) :
      MonoidalClosed.curry f =
        (ihom.adjunction (R.obj M)).unit.app (R.obj P) ≫ (ihom (R.obj M)).map f := rfl
  rw [hc, CategoryTheory.Functor.map_comp, hm, CategoryTheory.Functor.map_comp]
  dsimp only [MonoidalClosed.curry, ihom.adjunction, Monoidal.Reflective.monoidalClosed,
    Monoidal.Reflective.closed]
  erw [Adjunction.restrictFullyFaithful_homEquiv_apply, Functor.FullyFaithful.map_preimage]
  simp only [Adjunction.comp_unit_app, Category.assoc, Functor.comp_map, Functor.id_map,
    NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom, asIso_hom,
    Functor.Monoidal.μIso_inv]
  rfl

namespace SheafOfModules

open PresheafOfModules hiding ihom
open PresheafOfModules.InternalHom Functor.Monoidal Functor.LaxMonoidal
  Functor.OplaxMonoidal

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{u}) (h𝒪 : Presheaf.IsSheaf J (𝒪 ⋙ forget₂ CommRingCat RingCat))
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]

section unit

variable {𝒪 h𝒪}

lemma sheafify_map_val_app_unit {P P' : PMod 𝒪} (g : P ⟶ P') (X : Cᵒᵖ) (z : P.obj X) :
    (((sheafifyFunctor 𝒪 h𝒪).map g).val.app X) (((sheafifyAdj 𝒪 h𝒪).unit.app P).app X z) =
      ((sheafifyAdj 𝒪 h𝒪).unit.app P').app X (g.app X z) := by
  exact congr($(((sheafifyAdj 𝒪 h𝒪).unit.naturality g).symm).app X z)

lemma counit_val_app_unit (N : SheafOfModules.{u} (ringSheaf 𝒪 h𝒪)) (X : Cᵒᵖ) (y : N.val.obj X) :
    (((sheafifyAdj 𝒪 h𝒪).counit.app N).val.app X)
      (((sheafifyAdj 𝒪 h𝒪).unit.app ((toPMod 𝒪 h𝒪).obj N)).app X y) = y := by
  have e := ((sheafifyAdj 𝒪 h𝒪).homEquiv _ N).apply_symm_apply (𝟙 ((toPMod 𝒪 h𝒪).obj N))
  rw [Adjunction.homEquiv_symm_id] at e
  exact congr($(e).app X y)

omit [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}] in
lemma toPMod_obj_map_apply (S : SheafOfModules.{u} (ringSheaf 𝒪 h𝒪)) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : S.val.obj X) : ((toPMod 𝒪 h𝒪).obj S).map f x = S.val.map f x := rfl

end unit

variable (M N : SheafOfModules.{u} (ringSheaf 𝒪 h𝒪))

/-- The presheaf of natural linear families underlying the internal Hom of two module sheaves. -/
abbrev ihomModel : PMod 𝒪 :=
  PresheafOfModules.ihomObj ((toPMod 𝒪 h𝒪).obj M) ((toPMod 𝒪 h𝒪).obj N)

omit [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}] in
theorem isSheaf_ihomModel : Presheaf.IsSheaf J (ihomModel 𝒪 h𝒪 M N).presheaf :=
  PresheafOfModules.isSheaf_ihomObj _ _ N.isSheaf

variable [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
theorem ihom_obj_eq : (ihom M).obj N = (sheafifyFunctor 𝒪 h𝒪).obj (ihomModel 𝒪 h𝒪 M N) := rfl

/-- The sheafification unit from the natural-family model to the internal Hom sheaf. -/
def ihomModelToIhom : ihomModel 𝒪 h𝒪 M N ⟶ (toPMod 𝒪 h𝒪).obj ((ihom M).obj N) :=
  (sheafifyAdj 𝒪 h𝒪).unit.app (ihomModel 𝒪 h𝒪 M N)

open AlgebraicCurves.Foundations.Algebra.Proofs in
open PresheafOfModules_isMonoidal_inverseImage_W_toPresheaf.PresheafOfModules.IsMonoidalW in
instance isIso_ihomModelToIhom : IsIso (ihomModelToIhom 𝒪 h𝒪 M N) :=
  isIso_unit_app_of_isSheaf 𝒪 (ringSheaf 𝒪 h𝒪) (𝟙 _) (ihomModel 𝒪 h𝒪 M N)
    (isSheaf_ihomModel 𝒪 h𝒪 M N)

/-- The sectionwise isomorphism from the natural-family model to its internal Hom sheaf. -/
def ihomModelSectionsIso (X : Cᵒᵖ) :
    (ihomModel 𝒪 h𝒪 M N).obj X ≅ ((toPMod 𝒪 h𝒪).obj ((ihom M).obj N)).obj X :=
  (PresheafOfModules.evaluation _ X).mapIso (asIso (ihomModelToIhom 𝒪 h𝒪 M N))

/-- The additive equivalence between internal Hom sections and natural linear families. -/
def ihomSectionsEquivFamily (X : Cᵒᵖ) :
    ((ihom M).obj N).val.obj X ≃+ naturalFamilies ((toPMod 𝒪 h𝒪).obj M) ((toPMod 𝒪 h𝒪).obj N) X :=
  ((ihomModelSectionsIso 𝒪 h𝒪 M N X).toLinearEquiv.toAddEquiv).symm

variable {M N}

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma ihomSectionsEquivFamily_symm_apply (X : Cᵒᵖ)
    (φ : naturalFamilies ((toPMod 𝒪 h𝒪).obj M) ((toPMod 𝒪 h𝒪).obj N) X) :
    (ihomSectionsEquivFamily 𝒪 h𝒪 M N X).symm φ = (ihomModelToIhom 𝒪 h𝒪 M N).app X φ := rfl

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma ihomSectionsEquivFamily_apply (X : Cᵒᵖ) (t : ((ihom M).obj N).val.obj X) :
    ihomSectionsEquivFamily 𝒪 h𝒪 M N X t = (inv (ihomModelToIhom 𝒪 h𝒪 M N)).app X t := rfl

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
@[simp] lemma ihomSectionsEquivFamily_unit (X : Cᵒᵖ)
    (φ : naturalFamilies ((toPMod 𝒪 h𝒪).obj M) ((toPMod 𝒪 h𝒪).obj N) X) :
    ihomSectionsEquivFamily 𝒪 h𝒪 M N X ((ihomModelToIhom 𝒪 h𝒪 M N).app X φ) = φ :=
  (ihomSectionsEquivFamily 𝒪 h𝒪 M N X).apply_symm_apply φ

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
@[simp] lemma unit_ihomSectionsEquivFamily (X : Cᵒᵖ) (t : ((ihom M).obj N).val.obj X) :
    (ihomModelToIhom 𝒪 h𝒪 M N).app X (ihomSectionsEquivFamily 𝒪 h𝒪 M N X t) = t :=
  (ihomSectionsEquivFamily 𝒪 h𝒪 M N X).symm_apply_apply t

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma ihomSectionsEquivFamily_map {X Y : Cᵒᵖ} (f : X ⟶ Y) (t : ((ihom M).obj N).val.obj X) :
    ihomSectionsEquivFamily 𝒪 h𝒪 M N Y (((ihom M).obj N).val.map f t) =
      (ihomModel 𝒪 h𝒪 M N).map f (ihomSectionsEquivFamily 𝒪 h𝒪 M N X t) := by
  exact naturality_apply (inv (ihomModelToIhom 𝒪 h𝒪 M N)) f t

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma ihomSectionsEquivFamily_map_app {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (t : ((ihom M).obj N).val.obj X)
    (g : Y ⟶ Z) (m : M.val.obj Z) :
    (ihomSectionsEquivFamily 𝒪 h𝒪 M N Y (((ihom M).obj N).val.map f t)).val g m =
      (ihomSectionsEquivFamily 𝒪 h𝒪 M N X t).val (f ≫ g) m := by
  exact congrArg
    (fun φ : naturalFamilies ((toPMod 𝒪 h𝒪).obj M) ((toPMod 𝒪 h𝒪).obj N) Y => φ.val g m)
    (ihomSectionsEquivFamily_map 𝒪 h𝒪 f t)

variable (M N)

/-- Place the family in the first argument. At the identity the action of the
scalar presheaf is the identity, hence this is bilinear over the same ring. -/
def evalPairing (X : Cᵒᵖ) :
    ((ihom M).obj N).val.obj X →ₗ[𝒪.obj X] M.val.obj X →ₗ[𝒪.obj X] N.val.obj X where
  toFun t := (ihomSectionsEquivFamily 𝒪 h𝒪 M N X t).val (𝟙 X)
  map_add' t u := by
    rw [map_add]
    rfl
  map_smul' a t := by
    have e : ihomSectionsEquivFamily 𝒪 h𝒪 M N X (a • t) =
        a • ihomSectionsEquivFamily 𝒪 h𝒪 M N X t :=
      (ihomModelSectionsIso 𝒪 h𝒪 M N X).symm.toLinearEquiv.map_smul a t
    rw [e]
    ext m
    rw [InternalHom.smul_app, 𝒪.map_id]
    rfl

/-- Evaluate using the linear map associated to a fixed argument. -/
def ihomEval (X : Cᵒᵖ) (m : M.val.obj X) (t : ((ihom M).obj N).val.obj X) : N.val.obj X :=
  (evalPairing 𝒪 h𝒪 M N X).flip m t

variable {M N}

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma ihomEval_def (X : Cᵒᵖ) (m : M.val.obj X) (t : ((ihom M).obj N).val.obj X) :
    ihomEval 𝒪 h𝒪 M N X m t = (ihomSectionsEquivFamily 𝒪 h𝒪 M N X t).val (𝟙 X) m := rfl

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma ihomSectionsEquivFamily_app_eq_ihomEval {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (t : ((ihom M).obj N).val.obj X) (m : M.val.obj Y) :
    (ihomSectionsEquivFamily 𝒪 h𝒪 M N X t).val f m =
      ihomEval 𝒪 h𝒪 M N Y m (((ihom M).obj N).val.map f t) := by
  exact (congr_app (ihomSectionsEquivFamily 𝒪 h𝒪 M N X t) (Category.comp_id f).symm m).trans
    (ihomSectionsEquivFamily_map_app 𝒪 h𝒪 f t (𝟙 Y) m).symm

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
@[simp] lemma ihomEval_unit_app (X : Cᵒᵖ) (m : M.val.obj X)
    (φ : naturalFamilies ((toPMod 𝒪 h𝒪).obj M) ((toPMod 𝒪 h𝒪).obj N) X) :
    ihomEval 𝒪 h𝒪 M N X m ((ihomModelToIhom 𝒪 h𝒪 M N).app X φ) = φ.val (𝟙 X) m := by
  exact congrArg
    (fun ψ : naturalFamilies ((toPMod 𝒪 h𝒪).obj M) ((toPMod 𝒪 h𝒪).obj N) X => ψ.val (𝟙 X) m)
    (ihomSectionsEquivFamily_unit 𝒪 h𝒪 X φ)

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma map_ihomEval {X Y : Cᵒᵖ} (f : X ⟶ Y) (m : M.val.obj X) (t : ((ihom M).obj N).val.obj X) :
    N.val.map f (ihomEval 𝒪 h𝒪 M N X m t) =
      ihomEval 𝒪 h𝒪 M N Y (M.val.map f m) (((ihom M).obj N).val.map f t) := by
  exact ((ihomSectionsEquivFamily 𝒪 h𝒪 M N X t).property (𝟙 X) f m).trans
    ((congr_app _ (Category.id_comp f) _).trans
      (ihomSectionsEquivFamily_app_eq_ihomEval 𝒪 h𝒪 f t (M.val.map f m)))

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma ihom_sections_ext {X : Cᵒᵖ} {t t' : ((ihom M).obj N).val.obj X}
    (h : ∀ ⦃Y : Cᵒᵖ⦄ (f : X ⟶ Y) (m : M.val.obj Y),
      ihomEval 𝒪 h𝒪 M N Y m (((ihom M).obj N).val.map f t) =
        ihomEval 𝒪 h𝒪 M N Y m (((ihom M).obj N).val.map f t')) : t = t' := by
  refine (ihomSectionsEquivFamily 𝒪 h𝒪 M N X).injective (naturalFamilies_ext ?_)
  intro Y f m
  erw [ihomSectionsEquivFamily_app_eq_ihomEval, ihomSectionsEquivFamily_app_eq_ihomEval, h]

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma ihomEval_add_right (X : Cᵒᵖ) (m : M.val.obj X) (t t' : ((ihom M).obj N).val.obj X) :
    ihomEval 𝒪 h𝒪 M N X m (t + t') = ihomEval 𝒪 h𝒪 M N X m t + ihomEval 𝒪 h𝒪 M N X m t' := by
  exact map_add ((evalPairing 𝒪 h𝒪 M N X).flip m) t t'

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma ihomEval_add_left (X : Cᵒᵖ) (m m' : M.val.obj X) (t : ((ihom M).obj N).val.obj X) :
    ihomEval 𝒪 h𝒪 M N X (m + m') t = ihomEval 𝒪 h𝒪 M N X m t + ihomEval 𝒪 h𝒪 M N X m' t :=
  map_add (evalPairing 𝒪 h𝒪 M N X t) m m'

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma ihomEval_smul_left (X : Cᵒᵖ) (r : 𝒪.obj X) (m : M.val.obj X)
    (t : ((ihom M).obj N).val.obj X) :
    ihomEval 𝒪 h𝒪 M N X (r • m) t = r • ihomEval 𝒪 h𝒪 M N X m t :=
  map_smul (evalPairing 𝒪 h𝒪 M N X t) r m

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma ihomEval_smul_right (X : Cᵒᵖ) (r : 𝒪.obj X) (m : M.val.obj X)
    (t : ((ihom M).obj N).val.obj X) :
    ihomEval 𝒪 h𝒪 M N X m (r • t) = r • ihomEval 𝒪 h𝒪 M N X m t := by
  exact map_smul ((evalPairing 𝒪 h𝒪 M N X).flip m) r t

variable (M) (P : SheafOfModules.{u} (ringSheaf 𝒪 h𝒪))

local instance sectionTensorLax : (toPMod 𝒪 h𝒪).LaxMonoidal :=
  (sheafifyAdj 𝒪 h𝒪).rightAdjointLaxMonoidal

/-- Curry the tensorator of the right adjoint on each object of the site. -/
def sectionTensorPairing (X : Cᵒᵖ) :
    M.val.obj X →ₗ[𝒪.obj X] P.val.obj X →ₗ[𝒪.obj X] (M ⊗ P).val.obj X :=
  TensorProduct.curry
    (show M.val.obj X ⊗[𝒪.obj X] P.val.obj X →ₗ[𝒪.obj X] (M ⊗ P).val.obj X from
      ((μ (toPMod 𝒪 h𝒪) M P).app X).hom)

/-- Pair sections via the lax monoidal forgetful functor. -/
def tmulSection (X : Cᵒᵖ) (m : M.val.obj X) (p : P.val.obj X) : (M ⊗ P).val.obj X :=
  sectionTensorPairing 𝒪 h𝒪 M P X m p

variable {M P}

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma tmulSection_def (X : Cᵒᵖ) (m : M.val.obj X) (p : P.val.obj X) :
    tmulSection 𝒪 h𝒪 M P X m p = (tensorIsoSheafify 𝒪 h𝒪 M P).hom.val.app X
      (((sheafifyAdj 𝒪 h𝒪).unit.app ((toPMod 𝒪 h𝒪).obj M ⊗ (toPMod 𝒪 h𝒪).obj P)).app X
        (m ⊗ₜ[𝒪.obj X] p)) := rfl

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma tensorHom_val_app_tmulSection {M' P' : SheafOfModules.{u} (ringSheaf 𝒪 h𝒪)}
    (f : M ⟶ M') (g : P ⟶ P') (X : Cᵒᵖ) (m : M.val.obj X) (p : P.val.obj X) :
    (f ⊗ₘ g).val.app X (tmulSection 𝒪 h𝒪 M P X m p) =
      tmulSection 𝒪 h𝒪 M' P' X (f.val.app X m) (g.val.app X p) := by
  have natural := Functor.LaxMonoidal.μ_natural (toPMod 𝒪 h𝒪) f g
  exact congr($(natural.symm).app X (m ⊗ₜ[𝒪.obj X] p))

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma whiskerLeft_val_app_tmulSection {P' : SheafOfModules.{u} (ringSheaf 𝒪 h𝒪)} (g : P ⟶ P')
    (X : Cᵒᵖ) (m : M.val.obj X) (p : P.val.obj X) :
    (M ◁ g).val.app X (tmulSection 𝒪 h𝒪 M P X m p) =
      tmulSection 𝒪 h𝒪 M P' X m (g.val.app X p) := by
  rw [← MonoidalCategory.id_tensorHom, tensorHom_val_app_tmulSection]; rfl

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma whiskerRight_val_app_tmulSection {M' : SheafOfModules.{u} (ringSheaf 𝒪 h𝒪)} (f : M ⟶ M')
    (X : Cᵒᵖ) (m : M.val.obj X) (p : P.val.obj X) :
    (f ▷ P).val.app X (tmulSection 𝒪 h𝒪 M P X m p) =
      tmulSection 𝒪 h𝒪 M' P X (f.val.app X m) p := by
  rw [← MonoidalCategory.tensorHom_id, tensorHom_val_app_tmulSection]; rfl

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma map_tmulSection {X Y : Cᵒᵖ} (f : X ⟶ Y) (m : M.val.obj X) (p : P.val.obj X) :
    (M ⊗ P).val.map f (tmulSection 𝒪 h𝒪 M P X m p) =
      tmulSection 𝒪 h𝒪 M P Y (M.val.map f m) (P.val.map f p) := by
  exact (naturality_apply (μ (toPMod 𝒪 h𝒪) M P) f (m ⊗ₜ[𝒪.obj X] p)).symm

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma tmulSection_add_left (X : Cᵒᵖ) (m m' : M.val.obj X) (p : P.val.obj X) :
    tmulSection 𝒪 h𝒪 M P X (m + m') p =
      tmulSection 𝒪 h𝒪 M P X m p + tmulSection 𝒪 h𝒪 M P X m' p := by
  exact map_add ((sectionTensorPairing 𝒪 h𝒪 M P X).flip p) m m'

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma tmulSection_add_right (X : Cᵒᵖ) (m : M.val.obj X) (p p' : P.val.obj X) :
    tmulSection 𝒪 h𝒪 M P X m (p + p') =
      tmulSection 𝒪 h𝒪 M P X m p + tmulSection 𝒪 h𝒪 M P X m p' := by
  exact map_add (sectionTensorPairing 𝒪 h𝒪 M P X m) p p'

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma tmulSection_smul_left (X : Cᵒᵖ) (r : 𝒪.obj X) (m : M.val.obj X) (p : P.val.obj X) :
    tmulSection 𝒪 h𝒪 M P X (r • m) p = r • tmulSection 𝒪 h𝒪 M P X m p := by
  exact map_smul ((sectionTensorPairing 𝒪 h𝒪 M P X).flip p) r m

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
lemma tmulSection_smul_right (X : Cᵒᵖ) (r : 𝒪.obj X) (m : M.val.obj X) (p : P.val.obj X) :
    tmulSection 𝒪 h𝒪 M P X m (r • p) = r • tmulSection 𝒪 h𝒪 M P X m p := by
  exact map_smul (sectionTensorPairing 𝒪 h𝒪 M P X m) r p

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
theorem ihomEval_curry (θ : M ⊗ P ⟶ N) (X : Cᵒᵖ) (m : M.val.obj X) (p : P.val.obj X) :
    ihomEval 𝒪 h𝒪 M N X m ((MonoidalClosed.curry θ).val.app X p) =
      θ.val.app X (tmulSection 𝒪 h𝒪 M P X m p) := by
  let φ := (ihomModelToIhom 𝒪 h𝒪 M N)
  let s := (PresheafOfModules.curry' ((toPMod 𝒪 h𝒪).obj M)
    (μ (toPMod 𝒪 h𝒪) M P ≫ (toPMod 𝒪 h𝒪).map θ)).app X p
  have e : (MonoidalClosed.curry θ).val.app X p = φ.app X s :=
    congr($(reflective_curry (sheafifyAdj 𝒪 h𝒪) θ).app X p)
  rw [e]
  exact (ihomEval_unit_app 𝒪 h𝒪 X m s).trans
    (congrArg (fun q => θ.val.app X (tmulSection 𝒪 h𝒪 M P X m q))
      (PresheafOfModules.InternalHom.map_id_apply ((toPMod 𝒪 h𝒪).obj P) X p))

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
theorem uncurry_val_app_tmulSection (κ : P ⟶ (ihom M).obj N) (X : Cᵒᵖ) (m : M.val.obj X)
    (p : P.val.obj X) :
    (MonoidalClosed.uncurry κ).val.app X (tmulSection 𝒪 h𝒪 M P X m p) =
      ihomEval 𝒪 h𝒪 M N X m (κ.val.app X p) := by
  rw [← ihomEval_curry, MonoidalClosed.curry_uncurry]

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
theorem ihom_ev_val_app_tmulSection (X : Cᵒᵖ) (m : M.val.obj X) (t : ((ihom M).obj N).val.obj X) :
    ((ihom.ev M).app N).val.app X (tmulSection 𝒪 h𝒪 M ((ihom M).obj N) X m t) =
      ihomEval 𝒪 h𝒪 M N X m t := by
  rw [← MonoidalClosed.uncurry_id_eq_ev]
  exact uncurry_val_app_tmulSection 𝒪 h𝒪 (𝟙 _) X m t

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
theorem tensor_hom_ext {θ θ' : M ⊗ P ⟶ N}
    (h : ∀ (X : Cᵒᵖ) (m : M.val.obj X) (p : P.val.obj X),
      θ.val.app X (tmulSection 𝒪 h𝒪 M P X m p) = θ'.val.app X (tmulSection 𝒪 h𝒪 M P X m p)) :
    θ = θ' := by
  apply (cancel_epi (tensorIsoSheafify 𝒪 h𝒪 M P).hom).mp
  apply ((sheafifyAdj 𝒪 h𝒪).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
  ext X z
  let T := μ (toPMod 𝒪 h𝒪) M P
  let atX (g : M ⊗ P ⟶ N) :
      M.val.obj X ⊗[𝒪.obj X] P.val.obj X →ₗ[𝒪.obj X] N.val.obj X :=
    ((T ≫ (toPMod 𝒪 h𝒪).map g).app X).hom
  have e : atX θ = atX θ' := TensorProduct.ext' (h X)
  exact DFunLike.congr_fun e z

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
theorem ihom_hom_ext {κ κ' : P ⟶ (ihom M).obj N}
    (h : ∀ (X : Cᵒᵖ) (m : M.val.obj X) (p : P.val.obj X),
      ihomEval 𝒪 h𝒪 M N X m (κ.val.app X p) = ihomEval 𝒪 h𝒪 M N X m (κ'.val.app X p)) :
    κ = κ' := by
  apply MonoidalClosed.uncurry_injective
  apply tensor_hom_ext 𝒪 h𝒪
  intro X m p
  rw [uncurry_val_app_tmulSection, uncurry_val_app_tmulSection, h]

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
theorem ihomEval_ihom_map_val_app {N' : SheafOfModules.{u} (ringSheaf 𝒪 h𝒪)} (g : N ⟶ N')
    (X : Cᵒᵖ) (m : M.val.obj X) (t : ((ihom M).obj N).val.obj X) :
    ihomEval 𝒪 h𝒪 M N' X m (((ihom M).map g).val.app X t) =
      g.val.app X (ihomEval 𝒪 h𝒪 M N X m t) := by
  rw [← uncurry_val_app_tmulSection, MonoidalClosed.uncurry_ihom_map,
    SheafOfModules.comp_val, PresheafOfModules.comp_app, ConcreteCategory.comp_apply,
    ihom_ev_val_app_tmulSection]

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
theorem ihomEval_pre_val_app {A B : SheafOfModules.{u} (ringSheaf 𝒪 h𝒪)} (f : B ⟶ A) (X : Cᵒᵖ)
    (b : B.val.obj X) (t : ((ihom A).obj N).val.obj X) :
    ihomEval 𝒪 h𝒪 B N X b (((MonoidalClosed.pre f).app N).val.app X t) =
      ihomEval 𝒪 h𝒪 A N X (f.val.app X b) t := by
  rw [← uncurry_val_app_tmulSection, MonoidalClosed.uncurry_pre,
    SheafOfModules.comp_val, PresheafOfModules.comp_app, ConcreteCategory.comp_apply,
    whiskerRight_val_app_tmulSection, ihom_ev_val_app_tmulSection]

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
theorem leftUnitor_hom_val_app_tmulSection (X : Cᵒᵖ) (r : 𝒪.obj X) (p : P.val.obj X) :
    (λ_ P).hom.val.app X (tmulSection 𝒪 h𝒪 (𝟙_ _) P X r p) = r • p := by
  have h := Functor.LaxMonoidal.left_unitality (toPMod 𝒪 h𝒪) P
  have e : ε (toPMod 𝒪 h𝒪) = 𝟙 (𝟙_ (PMod 𝒪)) :=
    (sheafifyAdj 𝒪 h𝒪).right_triangle_components (𝟙_ _)
  erw [e, MonoidalCategory.id_whiskerRight, Category.id_comp] at h
  exact (congr($(h.symm).app X (r ⊗ₜ[𝒪.obj X] p))).trans (TensorProduct.lid_tmul p r)

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
theorem leftUnitor_inv_val_app (X : Cᵒᵖ) (p : P.val.obj X) :
    (λ_ P).inv.val.app X p = tmulSection 𝒪 h𝒪 (𝟙_ _) P X (1 : 𝒪.obj X) p := by
  have e := congr($((λ_ P).hom_inv_id).val.app X
    (tmulSection 𝒪 h𝒪 (𝟙_ _) P X (1 : 𝒪.obj X) p))
  rw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ConcreteCategory.comp_apply,
    leftUnitor_hom_val_app_tmulSection, one_smul] at e
  exact e

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
theorem unitIsoSelf_hom_val_app (X : Cᵒᵖ) (t : ((ihom (𝟙_ _)).obj N).val.obj X) :
    (MonoidalClosed.unitIsoSelf N).hom.val.app X t = ihomEval 𝒪 h𝒪 (𝟙_ _) N X (1 : 𝒪.obj X) t := by
  have e := congr($(MonoidalClosed.unitIsoSelf_hom_eq N).val.app X t)
  refine e.trans ?_
  rw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ConcreteCategory.comp_apply]
  rw [leftUnitor_inv_val_app]
  exact ihom_ev_val_app_tmulSection 𝒪 h𝒪 (M := 𝟙_ _) (N := N) X (1 : 𝒪.obj X) t

end SheafOfModules

end

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

open TopologicalSpace

variable {X : Scheme.{u}}

variable (X) in
/-- The functor taking a module sheaf on a scheme to its underlying module presheaf. -/
abbrev toPMod : X.Modules ⥤ X.PresheafOfModules :=
  SheafOfModules.toPMod X.sheaf.obj X.ringCatSheaf.property

lemma toPMod_obj_map_apply (S : X.Modules) {V V' : (X.Opens)ᵒᵖ} (f : V ⟶ V') (x : S.val.obj V) :
    ((toPMod X).obj S).map f x = S.val.map f x := rfl

section restrict

variable (U : X.Opens)

/-- The opposite restriction morphism from an open subset to the image of an open in its
  associated scheme. -/
abbrev opHomImage (W : (U : Scheme.{u}).Opens) : Opposite.op U ⟶ Opposite.op (U.ι ''ᵁ W) :=
  (homOfLE (U.ι_image_le W)).op

lemma restrict_ringHom_apply (W : (U : Scheme.{u}).Opens) (a : Γ(X, U.ι ''ᵁ W)) :
    (U.ι.appIso W).inv.hom a = a := by
  rw [Scheme.Opens.ι_appIso]; rfl

variable (M N : X.Modules)

variable {U M} in
lemma restrict_smul_eq (W : (U : Scheme.{u}).Opens) (a : Γ(↑U, W)) (y : Γ(M.restrict U.ι, W)) :
    (a • y : Γ(M.restrict U.ι, W)) =
      ((show Γ(X, U.ι ''ᵁ W) from a) • (show Γ(M, U.ι ''ᵁ W) from y) : Γ(M, U.ι ''ᵁ W)) :=
  congrArg (fun b : Γ(X, U.ι ''ᵁ W) => b • (show Γ(M, U.ι ''ᵁ W) from y))
    (restrict_ringHom_apply U W a)

/-- Express the slice morphism defining a section of the sheaf Hom in arrow coordinates. -/
def familySliceEquiv :
    PresheafOfModules.InternalHom.naturalFamilies ((toPMod X).obj M) ((toPMod X).obj N)
      (op U) ≃+ ((Stacks.Algebraization.sheafHomFunctor X M).obj N).val.obj (op U) where
  toFun φ := PresheafOfModules.homMk
    (PresheafOfModules.InternalHom.IsSheafAux.toPresheafHom
      ((toPMod X).obj M) ((toPMod X).obj N) (op U) φ)
    (fun T r m => (φ.val T.unop.hom.op).map_smul r m)
  invFun s := ⟨fun _ i => (s.app (op (Over.mk i.unop))).hom, by
    intro V W i j m
    let k : Over.mk (j.unop ≫ i.unop) ⟶ Over.mk i.unop := Over.homMk j.unop rfl
    exact (PresheafOfModules.naturality_apply s k.op m).symm⟩
  left_inv _ := PresheafOfModules.InternalHom.naturalFamilies_ext fun _ _ _ => rfl
  right_inv _ := by
    apply PresheafOfModules.hom_ext
    intro T
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun _ => rfl
  map_add' _ _ := by
    apply PresheafOfModules.hom_ext
    intro T
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun _ => rfl

/-- Global sections on the subscheme, with the top open written as the preimage of U. -/
def restrictTopSections :
    (M.restrict U.ι ⟶ N.restrict U.ι) ≃+
      ((Stacks.Algebraization.sheafHomFunctor U.toScheme (M.restrict U.ι)).obj
        (N.restrict U.ι)).val.obj
        (op (U.ι ⁻¹ᵁ U)) :=
  (Stacks.Algebraization.internalHomSectionsTopMapAddEquiv _ _).trans
    (((Stacks.Algebraization.sheafHomFunctor U.toScheme
      (M.restrict U.ι)).obj (N.restrict U.ι)).presheaf.mapIso
      (eqToIso U.ι_preimage_self).op).addCommGroupIsoToAddEquiv

/-- Restriction to the subscheme via the Stacks comparison on the slice site. -/
def restrictHomEquivFamily :
    (M.restrict U.ι ⟶ N.restrict U.ι) ≃+
      PresheafOfModules.InternalHom.naturalFamilies ((toPMod X).obj M) ((toPMod X).obj N)
        (op U) :=
  (restrictTopSections U M N).trans
    ((Stacks.Algebraization.internalHomRestrictOpenSectionsEquiv M N U U le_rfl).symm.trans
      (familySliceEquiv U M N).symm)

/-- The morphism between restricted module sheaves induced by a natural family below an open
  subset. -/
def restrictHomOfFamily
    (φ : PresheafOfModules.InternalHom.naturalFamilies ((toPMod X).obj M) ((toPMod X).obj N)
      (Opposite.op U)) :
    M.restrict U.ι ⟶ N.restrict U.ι :=
  (restrictHomEquivFamily U M N).symm φ

@[simp] lemma restrictHomOfFamily_app_apply
    (φ : PresheafOfModules.InternalHom.naturalFamilies ((toPMod X).obj M) ((toPMod X).obj N)
      (Opposite.op U))
    (W : (U : Scheme.{u}).Opens) (x : Γ(M, U.ι ''ᵁ W)) :
    (restrictHomOfFamily U M N φ).app W x = φ.val (opHomImage U W) x := by
  let T := op (Over.mk (homOfLE (show W ≤ U.ι ⁻¹ᵁ U from le_top.trans U.ι_preimage_self.ge)))
  have h := (restrictTopSections U M N).apply_symm_apply
    (Stacks.Algebraization.internalHomRestrictOpenSectionsEquiv M N U U le_rfl
      (familySliceEquiv U M N φ))
  exact congr($(h).app T x)

/-- The natural family of section maps below an open induced by a morphism of restricted module
  sheaves. -/
def familyOfRestrictHom (ψ : M.restrict U.ι ⟶ N.restrict U.ι) :
    PresheafOfModules.InternalHom.naturalFamilies ((toPMod X).obj M) ((toPMod X).obj N)
      (Opposite.op U) :=
  restrictHomEquivFamily U M N ψ

@[simp] lemma restrictHomEquivFamily_apply (ψ : M.restrict U.ι ⟶ N.restrict U.ι) :
    restrictHomEquivFamily U M N ψ = familyOfRestrictHom U M N ψ := rfl

@[simp] lemma restrictHomEquivFamily_symm_apply
    (φ : PresheafOfModules.InternalHom.naturalFamilies ((toPMod X).obj M) ((toPMod X).obj N)
      (Opposite.op U)) :
    (restrictHomEquivFamily U M N).symm φ = restrictHomOfFamily U M N φ := rfl

end restrict

variable (M N : X.Modules)

/-- The evaluation pairing on the site of opens. -/
def sectionEval (U : X.Opens) :
    Γ((ihom M).obj N, U) →ₗ[Γ(X, U)] Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) :=
  SheafOfModules.evalPairing X.sheaf.obj X.ringCatSheaf.property M N (op U)

/-- Evaluate a section of the internal Hom. -/
def ihomEval (U : X.Opens) (m : Γ(M, U)) (t : Γ((ihom M).obj N, U)) : Γ(N, U) :=
  sectionEval M N U t m

variable {M N} {P : X.Modules}

theorem tmulSection_eq_tensorSections {U : X.Opens} (m : Γ(M, U)) (p : Γ(P, U)) :
    SheafOfModules.tmulSection X.sheaf.obj X.ringCatSheaf.property M P (Opposite.op U) m p =
      tensorSections m p := rfl

lemma map_ihomEval {U V : X.Opens} (i : V ⟶ U) (m : Γ(M, U)) (t : Γ((ihom M).obj N, U)) :
    N.presheaf.map i.op (ihomEval M N U m t) =
      ihomEval M N V (M.presheaf.map i.op m) (((ihom M).obj N).presheaf.map i.op t) :=
  SheafOfModules.map_ihomEval _ _ i.op m t

lemma ihom_sections_ext {U : X.Opens} {t t' : Γ((ihom M).obj N, U)}
    (h : ∀ ⦃V : X.Opens⦄ (i : V ⟶ U) (m : Γ(M, V)),
      ihomEval M N V m (((ihom M).obj N).presheaf.map i.op t) =
        ihomEval M N V m (((ihom M).obj N).presheaf.map i.op t')) : t = t' :=
  SheafOfModules.ihom_sections_ext _ _ (fun _ f m => h f.unop m)

lemma ihomEval_add_left (U : X.Opens) (m m' : Γ(M, U)) (t : Γ((ihom M).obj N, U)) :
    ihomEval M N U (m + m') t = ihomEval M N U m t + ihomEval M N U m' t :=
  map_add (sectionEval M N U t) m m'

lemma ihomEval_add_right (U : X.Opens) (m : Γ(M, U)) (t t' : Γ((ihom M).obj N, U)) :
    ihomEval M N U m (t + t') = ihomEval M N U m t + ihomEval M N U m t' :=
  map_add ((sectionEval M N U).flip m) t t'

lemma ihomEval_smul_left (U : X.Opens) (r : Γ(X, U)) (m : Γ(M, U)) (t : Γ((ihom M).obj N, U)) :
    ihomEval M N U (r • m) t = r • ihomEval M N U m t :=
  LinearMap.map_smul (sectionEval M N U t) r m

lemma ihomEval_smul_right (U : X.Opens) (r : Γ(X, U)) (m : Γ(M, U)) (t : Γ((ihom M).obj N, U)) :
    ihomEval M N U m (r • t) = r • ihomEval M N U m t :=
  LinearMap.map_smul ((sectionEval M N U).flip m) r t

@[simp] lemma ihomEval_zero_left (U : X.Opens) (t : Γ((ihom M).obj N, U)) :
    ihomEval M N U 0 t = 0 := map_zero (sectionEval M N U t)

@[simp] lemma ihomEval_zero_right (U : X.Opens) (m : Γ(M, U)) :
    ihomEval M N U m 0 = 0 := map_zero ((sectionEval M N U).flip m)

theorem ihomEval_curry_app (θ : M ⊗ P ⟶ N) (U : X.Opens) (m : Γ(M, U)) (p : Γ(P, U)) :
    ihomEval M N U m ((MonoidalClosed.curry θ).app U p) = θ.app U (tensorSections m p) := by
  exact SheafOfModules.ihomEval_curry X.sheaf.obj X.ringCatSheaf.property θ (op U) m p

theorem uncurry_app_tensorSections (κ : P ⟶ (ihom M).obj N) (U : X.Opens) (m : Γ(M, U))
    (p : Γ(P, U)) :
    (MonoidalClosed.uncurry κ).app U (tensorSections m p) = ihomEval M N U m (κ.app U p) := by
  rw [← ihomEval_curry_app, MonoidalClosed.curry_uncurry]

theorem ihom_ev_app_tensorSections (U : X.Opens) (m : Γ(M, U)) (t : Γ((ihom M).obj N, U)) :
    ((ihom.ev M).app N).app U (tensorSections m t) = ihomEval M N U m t := by
  rw [← MonoidalClosed.uncurry_id_eq_ev]
  exact uncurry_app_tensorSections (𝟙 _) U m t

theorem ihom_hom_ext {κ κ' : P ⟶ (ihom M).obj N}
    (h : ∀ (U : X.Opens) (m : Γ(M, U)) (p : Γ(P, U)),
      ihomEval M N U m (κ.app U p) = ihomEval M N U m (κ'.app U p)) : κ = κ' :=
  SheafOfModules.ihom_hom_ext _ _ (fun U m p => h U.unop m p)

theorem tensor_hom_ext {θ θ' : M ⊗ P ⟶ N}
    (h : ∀ (U : X.Opens) (m : Γ(M, U)) (p : Γ(P, U)),
      θ.app U (tensorSections m p) = θ'.app U (tensorSections m p)) : θ = θ' :=
  SheafOfModules.tensor_hom_ext X.sheaf.obj X.ringCatSheaf.property (fun ⟨U⟩ m p => h U m p)

theorem ihomEval_ihom_map_app {N' : X.Modules} (g : N ⟶ N') (U : X.Opens) (m : Γ(M, U))
    (t : Γ((ihom M).obj N, U)) :
    ihomEval M N' U m (((ihom M).map g).app U t) = g.app U (ihomEval M N U m t) :=
  SheafOfModules.ihomEval_ihom_map_val_app _ _ g _ m t

theorem ihomEval_pre_app {A B : X.Modules} (f : B ⟶ A) (U : X.Opens) (b : Γ(B, U))
    (t : Γ((ihom A).obj N, U)) :
    ihomEval B N U b (((MonoidalClosed.pre f).app N).app U t) = ihomEval A N U (f.app U b) t :=
  SheafOfModules.ihomEval_pre_val_app _ _ f _ b t

variable (N) in
theorem unitIsoSelf_hom_app (U : X.Opens) (t : Γ((ihom (𝟙_ X.Modules)).obj N, U)) :
    (MonoidalClosed.unitIsoSelf N).hom.app U t = ihomEval (𝟙_ X.Modules) N U (unitSection U) t :=
  SheafOfModules.unitIsoSelf_hom_val_app _ _ _ t

variable (M N)

/-- The additive equivalence between internal Hom sections on an open and morphisms of the
  restricted sheaves. -/
def ihomSectionsEquiv (U : X.Opens) :
    Γ((ihom M).obj N, U) ≃+ (M.restrict U.ι ⟶ N.restrict U.ι) :=
  (SheafOfModules.ihomSectionsEquivFamily X.sheaf.obj X.ringCatSheaf.property M N
    (Opposite.op U)).trans (restrictHomEquivFamily U M N).symm

variable {M N}

lemma ihomSectionsEquiv_apply (U : X.Opens) (t : Γ((ihom M).obj N, U)) :
    ihomSectionsEquiv M N U t = restrictHomOfFamily U M N
      (SheafOfModules.ihomSectionsEquivFamily X.sheaf.obj X.ringCatSheaf.property M N
        (Opposite.op U) t) := rfl

theorem ihomSectionsEquiv_app_apply (U : X.Opens) (t : Γ((ihom M).obj N, U))
    (W : (U : Scheme.{u}).Opens) (m : Γ(M, U.ι ''ᵁ W)) :
    (ihomSectionsEquiv M N U t).app W m =
      ihomEval M N (U.ι ''ᵁ W) m (((ihom M).obj N).presheaf.map (homOfLE (U.ι_image_le W)).op t)
        := by
  rw [ihomSectionsEquiv_apply, restrictHomOfFamily_app_apply]
  exact SheafOfModules.ihomSectionsEquivFamily_app_eq_ihomEval
    X.sheaf.obj X.ringCatSheaf.property (M := M) (N := N)
    (opHomImage U W) t m

variable (M N)

/-- Global morphisms as the slice sections at the terminal object. -/
def homEquivFamily :
    (M ⟶ N) ≃+ PresheafOfModules.InternalHom.naturalFamilies ((toPMod X).obj M)
      ((toPMod X).obj N) (op ⊤) :=
  (Stacks.Algebraization.internalHomSectionsTopMapAddEquiv M N).trans
    (familySliceEquiv ⊤ M N).symm

/-- The global morphism of module sheaves induced by a natural linear family below the top open. -/
def homOfFamily (φ : PresheafOfModules.InternalHom.naturalFamilies ((toPMod X).obj M) ((toPMod
  X).obj N)
      (Opposite.op ⊤)) :
    M ⟶ N :=
  (homEquivFamily M N).symm φ

@[simp] lemma homOfFamily_app_apply
    (φ : PresheafOfModules.InternalHom.naturalFamilies ((toPMod X).obj M) ((toPMod X).obj N)
      (Opposite.op ⊤))
    (V : X.Opens) (x : Γ(M, V)) : (homOfFamily M N φ).app V x = φ.val (homOfLE le_top).op x := by
  have h := (homEquivFamily M N).apply_symm_apply φ
  exact congr($(h).val (homOfLE (show V ≤ ⊤ from le_top)).op x)

/-- The natural family of section maps induced by a morphism of module sheaves. -/
def familyOfHom (ψ : M ⟶ N) :
    PresheafOfModules.InternalHom.naturalFamilies ((toPMod X).obj M) ((toPMod X).obj N)
      (Opposite.op ⊤) :=
  homEquivFamily M N ψ

@[simp] lemma familyOfHom_app (ψ : M ⟶ N) {V : (X.Opens)ᵒᵖ} (f : Opposite.op ⊤ ⟶ V)
    (x : Γ(M, V.unop)) : (familyOfHom M N ψ).val f x = ψ.app V.unop x := rfl

/-- The additive equivalence between global internal Hom sections and morphisms of module
  sheaves. -/
def ihomGlobalSectionsEquiv : Γ((ihom M).obj N, ⊤) ≃+ (M ⟶ N) :=
  (SheafOfModules.ihomSectionsEquivFamily X.sheaf.obj X.ringCatSheaf.property M N
    (Opposite.op ⊤)).trans (homEquivFamily M N).symm

variable {M N}

theorem ihomGlobalSectionsEquiv_app_apply (t : Γ((ihom M).obj N, ⊤)) (V : X.Opens) (m : Γ(M, V)) :
    (ihomGlobalSectionsEquiv M N t).app V m =
      ihomEval M N V m (((ihom M).obj N).presheaf.map (homOfLE le_top).op t) := by
  exact (homOfFamily_app_apply M N
    (SheafOfModules.ihomSectionsEquivFamily X.sheaf.obj X.ringCatSheaf.property M N
      (op ⊤) t) V m).trans
    (SheafOfModules.ihomSectionsEquivFamily_app_eq_ihomEval
      X.sheaf.obj X.ringCatSheaf.property (M := M) (N := N)
      (homOfLE le_top).op t m)

section restrictUnit

variable {Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]

/-- The canonical isomorphism between the restricted unit module sheaf along an open immersion
  and the unit sheaf. -/
def restrictUnitIso' : (𝟙_ Y.Modules).restrict f ≅ 𝟙_ X.Modules :=
  restrictUnitIso f

@[simp] lemma restrictUnitIso_hom_app_apply (U : X.Opens) (r : Γ((𝟙_ Y.Modules).restrict f, U)) :
    (restrictUnitIso' f).hom.app U r = (f.appIso U).hom.hom r := rfl

@[simp] lemma restrictUnitIso_inv_app_apply (U : X.Opens) (r : Γ(𝟙_ X.Modules, U)) :
    (restrictUnitIso' f).inv.app U r = (f.appIso U).inv.hom r := rfl

lemma restrictUnitIso_ι_hom_app_apply (U : X.Opens) (W : (U : Scheme.{u}).Opens)
    (r : Γ((𝟙_ X.Modules).restrict U.ι, W)) :
    (restrictUnitIso' U.ι).hom.app W r = (show Γ(X, U.ι ''ᵁ W) from r) := by
  rw [restrictUnitIso_hom_app_apply, Scheme.Opens.ι_appIso]; rfl

end restrictUnit

end AlgebraicGeometry.Scheme.Modules

end
