/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.UnrigidifiedAlgEquivZero
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Data.Quot

/-!
# The commutative group of unrigidified Picard-zero classes

Tensor product and actual tensor inverses give the group structure without a
section. Pullback is a group homomorphism.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open AlgebraicGeometry NeronModelInfra

noncomputable section

namespace AlgebraicGeometry.RelPicard.Unrigidified

variable {R : Type u} [CommRing R] {C : Scheme.{u}}
  {c : C ⟶ Spec (CommRingCat.of R)}

/-- Tensor product of actual invertible modules. -/
def tensorBundle {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (M N : LineBundle c t) : LineBundle c t :=
  ⟨M.val ⊗ N.val, M.property.tensor N.property⟩

theorem baseTwist_tensor_right {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (M : LineBundle c t) {N N' : LineBundle c t} (h : BaseTwist c t N N') :
    BaseTwist c t (tensorBundle M N) (tensorBundle M N') := by
  obtain ⟨Q, hQ, ⟨e⟩⟩ := h
  exact ⟨Q, hQ, ⟨(Iso.refl M.val ⊗ᵢ e) ≪≫ (α_ _ _ _).symm ≪≫
    ((β_ _ _) ⊗ᵢ Iso.refl N.val) ≪≫ α_ _ _ _⟩⟩

theorem baseTwist_tensor_left {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (N : LineBundle c t) {M M' : LineBundle c t} (h : BaseTwist c t M M') :
    BaseTwist c t (tensorBundle M N) (tensorBundle M' N) := by
  obtain ⟨Q, hQ, ⟨e⟩⟩ := h
  exact ⟨Q, hQ, ⟨(e ⊗ᵢ Iso.refl N.val) ≪≫ α_ _ _ _⟩⟩

/-- Tensor product descends to relative line-bundle classes. -/
def classesMul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    Classes c t → Classes c t → Classes c t :=
  Quot.map₂ tensorBundle
    (fun M _ _ h => baseTwist_tensor_right M h)
    (fun _ _ N h => baseTwist_tensor_left N h)

theorem fibrewiseZero_tensor {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {M N : LineBundle c t} (hM : FibrewiseZero M) (hN : FibrewiseZero N) :
    FibrewiseZero (tensorBundle M N) := by
  intro k _ _ s
  exact ((hM k s).tensor (hN k s)).of_iso (Scheme.Modules.pullbackTensorObjIso _ _ _).symm

/-- Every zero class has a representative satisfying the geometric fibre test. -/
theorem zeroInduction {X : (Over (Spec (.of R)))ᵒᵖ}
    {motive : (zeroPresheaf c).obj X → Prop} (x : (zeroPresheaf c).obj X)
    (step : ∀ (M : LineBundle c X.unop.hom) (h : FibrewiseZero M),
      motive ⟨Quot.mk _ M, h⟩) : motive x := by
  obtain ⟨y, hy⟩ := x
  induction y using Quot.ind with
  | _ M => exact step M hy

/-- Tensor product on fibrewise algebraically trivial classes. -/
def zeroMul (X : (Over (Spec (CommRingCat.of R)))ᵒᵖ)
    (x y : (zeroPresheaf c).obj X) : (zeroPresheaf c).obj X :=
  ⟨classesMul X.unop.hom x.val y.val, by
    induction x using zeroInduction with
    | step M hm =>
      induction y using zeroInduction with
      | step N hn => exact fibrewiseZero_tensor hm hn⟩

/-- The identity has trivial restriction to each geometric fibre. -/
def zeroOne (X : (Over (Spec (CommRingCat.of R)))ᵒᵖ) : (zeroPresheaf c).obj X :=
  let unit : LineBundle c X.unop.hom := ⟨_, Scheme.Modules.IsInvertible.unit _⟩
  have trivial : FibrewiseZero unit := fun _ _ _ _ =>
    IsAlgEquivZero.of_trivial _ (Scheme.Modules.pullbackUnitIso _)
  ⟨Quot.mk _ unit, trivial⟩

/-- An actual tensor inverse of an invertible module. -/
def inverseBundle {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (M : LineBundle c t) : LineBundle c t :=
  ⟨Scheme.Modules.tensorDual M.val, M.property.dual.1⟩

theorem inverseBundle_iso {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (M : LineBundle c t) : Nonempty (M.val ⊗ (inverseBundle M).val ≅ 𝟙_ _) :=
  M.property.dual.2

theorem fibrewiseZero_inverse {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {M : LineBundle c t} (hM : FibrewiseZero M) : FibrewiseZero (inverseBundle M) := by
  intro k _ _ s
  exact (hM k s).of_tensor_iso_unit
    ((Scheme.Modules.pullbackTensorObjIso _ _ _).symm ≪≫
      (Scheme.Modules.pullback _).mapIso (inverseBundle_iso M).some ≪≫
      Scheme.Modules.pullbackUnitIso _)

/-- A tensor inverse defines the inverse relative class. -/
def zeroInv (X : (Over (Spec (CommRingCat.of R)))ᵒᵖ)
    (x : (zeroPresheaf c).obj X) : (zeroPresheaf c).obj X :=
  ⟨Quot.mk _ (inverseBundle (Quot.out x.val)), fibrewiseZero_inverse (by
    have hx := x.property
    rw [← Quot.out_eq x.val] at hx
    exact hx)⟩

/-- Cancellation is independent of the representative chosen for the dual. -/
theorem zeroInv_cancel (X : (Over (Spec (.of R)))ᵒᵖ) (x : (zeroPresheaf c).obj X) :
    zeroMul X (zeroInv X x) x = zeroOne X := by
  apply Subtype.ext
  let M : LineBundle c X.unop.hom := Quot.out x.val
  let D : Classes c X.unop.hom := Quot.mk _ (inverseBundle M)
  change classesMul X.unop.hom D x.val = _
  refine (congrArg (classesMul X.unop.hom D) (Quot.out_eq x.val).symm).trans ?_
  exact Quot.sound (baseTwist_of_iso
    (β_ (inverseBundle M).val M.val ≪≫ (inverseBundle_iso M).some))

/-- The coherence isomorphisms of the tensor product descend to equalities. -/
@[reducible]
def zeroCommGroup (X : (Over (Spec (CommRingCat.of R)))ᵒᵖ) :
    CommGroup ((zeroPresheaf c).obj X) where
  mul := zeroMul X
  one := zeroOne X
  inv := zeroInv X
  inv_mul_cancel := zeroInv_cancel X
  mul_assoc x y z := by
    induction x using zeroInduction
    induction y using zeroInduction
    induction z using zeroInduction
    exact Subtype.ext (Quot.sound (baseTwist_of_iso (α_ _ _ _)))
  one_mul x := by
    induction x using zeroInduction
    exact Subtype.ext (Quot.sound (baseTwist_of_iso (λ_ _)))
  mul_one x := by
    induction x using zeroInduction
    exact Subtype.ext (Quot.sound (baseTwist_of_iso (ρ_ _)))
  mul_comm x y := by
    induction x using zeroInduction
    induction y using zeroInduction
    exact Subtype.ext (Quot.sound (baseTwist_of_iso (β_ _ _)))

/-- The actual commutative-group-valued unrigidified Picard-zero presheaf. -/
def zeroCommGrpPresheaf (c : C ⟶ Spec (CommRingCat.of R)) :
    (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ CommGrpCat.{u + 1} where
  obj X := @CommGrpCat.of ((zeroPresheaf c).obj X) (zeroCommGroup X)
  map {X Y} φ :=
    let _ : CommGroup ((zeroPresheaf c).obj X) := zeroCommGroup X
    let _ : CommGroup ((zeroPresheaf c).obj Y) := zeroCommGroup Y
    CommGrpCat.ofHom
      { toFun := (zeroPresheaf c).map φ
        map_one' := by
          apply Subtype.ext
          exact Quot.sound (baseTwist_of_iso (Scheme.Modules.pullbackUnitIso _))
        map_mul' := by
          intro x y
          induction x using zeroInduction
          induction y using zeroInduction
          exact Subtype.ext (Quot.sound (baseTwist_of_iso
            (Scheme.Modules.pullbackTensorObjIso _ _ _))) }
  map_id X := by
    let _ : CommGroup ((zeroPresheaf c).obj X) := zeroCommGroup X
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    exact ConcreteCategory.congr_hom ((zeroPresheaf c).map_id X) x
  map_comp {X Y Z} φ ψ := by
    let _ : CommGroup ((zeroPresheaf c).obj X) := zeroCommGroup X
    let _ : CommGroup ((zeroPresheaf c).obj Y) := zeroCommGroup Y
    let _ : CommGroup ((zeroPresheaf c).obj Z) := zeroCommGroup Z
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    exact ConcreteCategory.congr_hom ((zeroPresheaf c).map_comp φ ψ) x

end AlgebraicGeometry.RelPicard.Unrigidified
