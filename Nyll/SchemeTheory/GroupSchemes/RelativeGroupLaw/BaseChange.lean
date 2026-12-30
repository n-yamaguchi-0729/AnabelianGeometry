/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.SchemeTheory.BaseChange.SchemeHomOver
public import Nyll.SchemeTheory.BaseChange.Points
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Fibre
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-! # Multiplication in cartesian squares

A product is determined by its projections. This works even when the two
base maps are presented differently, since the underlying morphism of a
product depends only on the underlying morphisms of its arguments.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian
namespace RelativeGroupLaw

section BaseChange

variable {R : Type u} [CommRing R] {R' : Type u} [CommRing R']
variable (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

/-- The inverse image of a group law. -/
def baseChange (G : RelativeGroupLaw R f) : RelativeGroupLaw R' (baseChangeStr ι f) :=
  G.inverseImageLaw ι

@[simp]
theorem baseChange_mul (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of R')) (x y : SchemeHomOver t' (baseChangeStr ι f)) :
    (G.baseChange ι).mul t' x y =
      baseChangePointOfBase ι (G.mul _ (baseChangePointToBase ι x) (baseChangePointToBase ι y)) :=
  rfl
@[simp]
theorem baseChange_one (G : RelativeGroupLaw R f) {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of
  R')) :
    (G.baseChange ι).one t' = baseChangePointOfBase ι (G.one _) :=
  rfl
@[simp]
theorem baseChange_inv (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of R')) (x : SchemeHomOver t' (baseChangeStr ι f)) :
    (G.baseChange ι).inv t' x = baseChangePointOfBase ι (G.inv _ (baseChangePointToBase ι x)) :=
  rfl

theorem baseChangePointToBase_mul (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of R')) (x y : SchemeHomOver t' (baseChangeStr ι f)) :
    baseChangePointToBase ι ((G.baseChange ι).mul t' x y) =
      G.mul _ (baseChangePointToBase ι x) (baseChangePointToBase ι y) :=
  (baseChangePointEquiv ι (f := f) t').apply_symm_apply (G.mul _ (baseChangePointToBase ι x)
    (baseChangePointToBase ι y))

theorem baseChangePointToBase_one (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of R')) :
    baseChangePointToBase ι ((G.baseChange ι).one t') = G.one _ :=
  (baseChangePointEquiv ι (f := f) t').apply_symm_apply (G.one _)

theorem baseChangePointToBase_inv (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of R')) (x : SchemeHomOver t' (baseChangeStr ι f)) :
    baseChangePointToBase ι ((G.baseChange ι).inv t' x) = G.inv _ (baseChangePointToBase ι x) :=
  (baseChangePointEquiv ι (f := f) t').apply_symm_apply (G.inv _ (baseChangePointToBase ι x))

theorem IsCommutative.baseChange {G : RelativeGroupLaw R f} (hG : G.IsCommutative) :
    (G.baseChange ι).IsCommutative :=
  fun t x y => congrArg (baseChangePointOfBase ι (t' := t))
    (hG _ (baseChangePointToBase ι x) (baseChangePointToBase ι y))

/-- First projection of the product, as an equality in the original category. -/
theorem inverseImage_mul_fst (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of R')} (x y : SchemeHomOver t (baseChangeStr ι f)) :
    ((G.baseChange ι).mul t x y).val ≫ pullback.fst f ι =
      (G.mul _ (baseChangePointToBase ι x) (baseChangePointToBase ι y)).val :=
  congrArg Subtype.val (G.baseChangePointToBase_mul ι t x y)

/-- Second projection of the product. -/
theorem inverseImage_mul_snd (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of R')} (x y : SchemeHomOver t (baseChangeStr ι f)) :
    ((G.baseChange ι).mul t x y).val ≫ pullback.snd f ι = t :=
  ((G.baseChange ι).mul t x y).property

/-- The structure morphism of a test point is determined by the point itself. -/
theorem mul_val_congr (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    {s t : T ⟶ Spec (CommRingCat.of R)} {x y : SchemeHomOver s f}
    {x' y' : SchemeHomOver t f} (hx : x.val = x'.val) (hy : y.val = y'.val) :
    (G.mul s x y).val = (G.mul t x' y').val := by
  have eq : s = t := x.property.symm.trans ((congrArg (· ≫ f) hx).trans x'.property)
  subst t
  rw [Subtype.ext hx, Subtype.ext hy]

theorem fibre_eq_baseChange (G : RelativeGroupLaw R f) (s : (Spec (CommRingCat.of R) : Scheme.{u}))
  :
    G.fibre s = G.baseChange (basePointInclusion s) :=
  rfl

end BaseChange

/-- Commutativity descends through the point equivalence. -/
theorem fibre_mul_comm
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (s : (Spec (CommRingCat.of R) : Scheme.{u}))
    {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of (RelativeGroupLaw.baseResidueField s)))
    (x y : SchemeHomOver t' (RelativeGroupLaw.fibreStr f s)) :
    (G.fibre s).mul t' x y = (G.fibre s).mul t' y x :=
  congrArg (fibrePointOfBase s (t' := t')) (hcomm _ (fibrePointToBase s x) (fibrePointToBase s y))

/-- Comparison by pasting the two cartesian squares. -/
theorem exists_schemeHomOver_baseChange_baseChange_iso
    {R : Type u} [CommRing R] {R' : Type u} [CommRing R'] {R'' : Type u} [CommRing R'']
    (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
    (j : Spec (CommRingCat.of R'') ⟶ Spec (CommRingCat.of R'))
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) :
    ∃ (u : SchemeHomOver (RelativeGroupLaw.baseChangeStr j (RelativeGroupLaw.baseChangeStr ι f))
          (RelativeGroupLaw.baseChangeStr (j ≫ ι) f))
      (v : SchemeHomOver (RelativeGroupLaw.baseChangeStr (j ≫ ι) f)
          (RelativeGroupLaw.baseChangeStr j (RelativeGroupLaw.baseChangeStr ι f))),
      u.val ≫ v.val = 𝟙 _ ∧ v.val ≫ u.val = 𝟙 _ ∧
      u.val ≫ pullback.fst f (j ≫ ι) = pullback.fst (pullback.snd f ι) j ≫ pullback.fst f ι ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R''))
        (x y : SchemeHomOver t (RelativeGroupLaw.baseChangeStr j (RelativeGroupLaw.baseChangeStr ι
          f))),
        NeronModelInfra.schemeHomOverComp (((G.baseChange ι).baseChange j).mul t x y) u =
          (G.baseChange (j ≫ ι)).mul t (NeronModelInfra.schemeHomOverComp x u)
            (NeronModelInfra.schemeHomOverComp y u) := by
  have sq := (IsPullback.of_hasPullback (pullback.snd f ι) j).paste_horiz
    (IsPullback.of_hasPullback f ι)
  let u : SchemeHomOver (baseChangeStr j (baseChangeStr ι f)) (baseChangeStr (j ≫ ι) f) :=
    ⟨sq.isoPullback.hom, sq.isoPullback_hom_snd⟩
  refine ⟨u, ⟨sq.isoPullback.inv, sq.isoPullback_inv_snd⟩, sq.isoPullback.hom_inv_id,
    sq.isoPullback.inv_hom_id, sq.isoPullback_hom_fst, ?_⟩
  intro T t x y
  have proj (z : SchemeHomOver t (baseChangeStr j (baseChangeStr ι f))) :
      (NeronModelInfra.schemeHomOverComp z u).val ≫ pullback.fst f (j ≫ ι) =
        (z.val ≫ pullback.fst (pullback.snd f ι) j) ≫ pullback.fst f ι := by
    change (z.val ≫ sq.isoPullback.hom) ≫ _ = _
    rw [Category.assoc, sq.isoPullback_hom_fst, Category.assoc]
  apply Subtype.ext
  apply pullback.hom_ext
  · refine (proj _).trans ?_
    refine Eq.trans ?_ (G.inverseImage_mul_fst (j ≫ ι) _ _).symm
    change ((((G.baseChange ι).baseChange j).mul t x y).val ≫
        pullback.fst (baseChangeStr ι f) j) ≫ pullback.fst f ι = _
    rw [(G.baseChange ι).inverseImage_mul_fst, G.inverseImage_mul_fst]
    exact G.mul_val_congr (proj x).symm (proj y).symm
  · exact (NeronModelInfra.schemeHomOverComp
      (((G.baseChange ι).baseChange j).mul t x y) u).property.trans
        ((G.baseChange (j ≫ ι)).mul t (NeronModelInfra.schemeHomOverComp x u)
          (NeronModelInfra.schemeHomOverComp y u)).property.symm

/-- Factor a cartesian comparison by transposing its top arrow. -/
theorem exists_baseChange_model_map
    {R R₁ R₂ : Type u} [CommRing R] [CommRing R₁] [CommRing R₂]
    {A : Scheme.{u}} {f : A ⟶ Spec (.of R)} (G : RelativeGroupLaw R f)
    (φ₁ : R₁ →+* R) (φ₂ : R₂ →+* R) (ψ : R₁ →+* R₂)
    (hψ : φ₂.comp ψ = φ₁)
    {A₁ : Scheme.{u}} {f₁ : A₁ ⟶ Spec (.of R₁)} (G₁ : RelativeGroupLaw R₁ f₁)
    (a₁ : A ⟶ A₁) (ha₁ : IsPullback a₁ f f₁ (Spec.map (CommRingCat.ofHom φ₁)))
    (hmul : ∀ (T : Scheme.{u}) (t : T ⟶ Spec (.of R)) (P Q : SchemeHomOver t f),
      (G.mul t P Q).val ≫ a₁ =
        (G₁.mul (t ≫ Spec.map (CommRingCat.ofHom φ₁))
          ⟨P.val ≫ a₁, by rw [Category.assoc, ha₁.w, ← Category.assoc, P.property]⟩
          ⟨Q.val ≫ a₁, by rw [Category.assoc, ha₁.w, ← Category.assoc, Q.property]⟩).val) :
    let ι := Spec.map (CommRingCat.ofHom ψ)
    ∃ a₂ : A ⟶ pullback f₁ ι,
      ∃ ha₂ : IsPullback a₂ f (pullback.snd f₁ ι) (Spec.map (CommRingCat.ofHom φ₂)),
        a₂ ≫ pullback.fst f₁ ι = a₁ ∧
        ∀ (T : Scheme.{u}) (t : T ⟶ Spec (.of R)) (P Q : SchemeHomOver t f),
          (G.mul t P Q).val ≫ a₂ =
            ((G₁.baseChange ι).mul (t ≫ Spec.map (CommRingCat.ofHom φ₂))
              ⟨P.val ≫ a₂, by erw [Category.assoc, ha₂.w, ← Category.assoc, P.property]⟩
              ⟨Q.val ≫ a₂, by erw [Category.assoc, ha₂.w, ← Category.assoc, Q.property]⟩).val := by
  intro ι
  let b := Spec.map (CommRingCat.ofHom φ₂)
  have eq : b ≫ ι = Spec.map (CommRingCat.ofHom φ₁) := by
    rw [← hψ, CommRingCat.ofHom_comp, Spec.map_comp]
  let a := baseChangePointOfBase ι (f := f₁) (t' := f ≫ b)
    ⟨a₁, by rw [ha₁.w, Category.assoc, eq]⟩
  have fst : a.val ≫ pullback.fst f₁ ι = a₁ := pullback.lift_fst _ _ _
  have sq : IsPullback a.val f (pullback.snd f₁ ι) b := by
    refine IsPullback.of_right ?_ a.property (IsPullback.of_hasPullback f₁ ι)
    rw [fst, eq]
    exact ha₁
  refine ⟨a.val, sq, fst, ?_⟩
  intro T t P Q
  apply pullback.hom_ext
  · rw [Category.assoc, fst, hmul, G₁.inverseImage_mul_fst]
    apply G₁.mul_val_congr
    · change P.val ≫ a₁ = (P.val ≫ a.val) ≫ pullback.fst f₁ ι
      rw [Category.assoc, fst]
    · change Q.val ≫ a₁ = (Q.val ≫ a.val) ≫ pullback.fst f₁ ι
      rw [Category.assoc, fst]
  · rw [Category.assoc, sq.w, ← Category.assoc, (G.mul t P Q).property, G₁.inverseImage_mul_snd]

section GenericFibre

variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

/-- The base change of the scheme to the fraction field. -/
abbrev genericFibreScheme (f : A ⟶ Spec (CommRingCat.of R)) : Scheme.{u} :=
  baseChangeScheme (specGenericFibreInclusion R K) f

/-- The structure morphism of the generic fibre. -/
abbrev genericFibreStr (f : A ⟶ Spec (CommRingCat.of R)) : genericFibreScheme K f ⟶ Spec
  (CommRingCat.of K) :=
  baseChangeStr (specGenericFibreInclusion R K) f

/-- The relative group law induced on the generic fibre. -/
abbrev genericFibre (G : RelativeGroupLaw R f) : RelativeGroupLaw K (genericFibreStr K f) :=
  G.baseChange (specGenericFibreInclusion R K)

theorem baseChangePointToBase_comp_genericFibreRestrict {B : Scheme.{u}}
    {g : B ⟶ Spec (CommRingCat.of R)} (φ : SchemeHomOver g f)
    {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of K)} (x : SchemeHomOver t' (genericFibreStr K
      g)) :
    baseChangePointToBase (specGenericFibreInclusion R K)
        (NeronModelInfra.schemeHomOverComp x (genericFibreRestrict R K f g φ)) =
      NeronModelInfra.schemeHomOverComp (baseChangePointToBase (specGenericFibreInclusion R K) x) φ
        :=
  baseChangePointToBase_comp_fibreRestrictAlong (specGenericFibreInclusion R K) φ x

end GenericFibre

end RelativeGroupLaw
end GoodReductionJacobian

end
