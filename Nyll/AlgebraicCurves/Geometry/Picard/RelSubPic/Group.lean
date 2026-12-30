/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.SubPicCondition
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.GroupLaw.RelativeGroupLawGrpObj
public import Nyll.AbelianVarieties.Basic
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackDual
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify

/-! # Dualisation and tensor products on the pointed Picard functor -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
    AlgebraicGeometry.RelPicard
  NeronModelInfra GoodReductionJacobian

open scoped CategoryTheory.MonObj

noncomputable section

namespace AlgebraicGeometry.RelPicard

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}

/-- The tensor product of rigidified line bundles, with the induced rigidification. -/
def RigidifiedLineBundle.tensor {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (L M : RigidifiedLineBundle c ε t) : RigidifiedLineBundle c ε t where
  L := L.L ⊗ M.L
  isInvertible := L.isInvertible.tensor M.isInvertible
  rigidified := by
    obtain ⟨i⟩ := L.rigidified
    obtain ⟨j⟩ := M.rigidified
    exact ⟨Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫ (i ⊗ᵢ j) ≪≫ λ_ _⟩

/-- Duality preserves triviality along the marked section. -/
def RigidifiedLineBundle.dualBundle {T : Scheme.{u}} {t : T ⟶ Spec (.of R)}
    (M : RigidifiedLineBundle c ε t) : RigidifiedLineBundle c ε t where
  L := Scheme.Modules.tensorDual M.L
  isInvertible := M.isInvertible.dual.1
  rigidified := by
    obtain ⟨d⟩ := Scheme.Modules.IsInvertible.pullback_dual (rigSection c t ε) M.isInvertible
    exact M.rigidified.map fun i => d ≪≫ Scheme.Modules.dualMapIso i ≪≫ MonoidalClosed.unitIsoSelf _

theorem RigidifiedLineBundle.tensor_congr {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {L L' M M' : RigidifiedLineBundle c ε t} (hL : L ≈ L') (hM : M ≈ M') : L.tensor M ≈
      L'.tensor M' := by
  obtain ⟨i⟩ := (hL : Nonempty (L.L ≅ L'.L))
  obtain ⟨j⟩ := (hM : Nonempty (M.L ≅ M'.L))
  exact ⟨i ⊗ᵢ j⟩

theorem RigidifiedLineBundle.nonempty_tensor_pullbackAlong_iso {T T' : Scheme.{u}} {t : T ⟶ Spec
    (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ : SchemeHomOver t' t) (L M : RigidifiedLineBundle c ε
      t) :
    Nonempty (((L.tensor M).pullbackAlong ψ).L ≅ ((L.pullbackAlong ψ).tensor (M.pullbackAlong
      ψ)).L) :=
  ⟨Scheme.Modules.pullbackTensorObjIso _ _ _⟩

theorem RigidifiedLineBundle.exists_tensor_iso_unit {T : Scheme.{u}} {t : T ⟶ Spec
    (CommRingCat.of R)}
    (L : RigidifiedLineBundle c ε t) :
    ∃ M : RigidifiedLineBundle c ε t, Nonempty ((L.tensor M).L ≅ (RigidifiedLineBundle.unit (c
      := c) (ε := ε) t).L) := by
  exact ⟨L.dualBundle, L.isInvertible.dual.2⟩

/-- A Picard condition closed under tensor products and under taking tensor inverses. -/
structure SubPicGroupCondition (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) extends SubPicCondition c ε where
  /-- The tensor product of two bundles satisfying the condition also satisfies it. -/
  tensor_mem : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (L M : RigidifiedLineBundle
    c ε t),
    toSubPicCondition.P t L → toSubPicCondition.P t M → toSubPicCondition.P t (L.tensor M)
  /-- A tensor inverse of a bundle satisfying the condition also satisfies the condition. -/
  inv_mem : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (L M : RigidifiedLineBundle c ε t),
    Nonempty ((L.tensor M).L ≅ (RigidifiedLineBundle.unit (c := c) (ε := ε) t).L) →
      toSubPicCondition.P t L → toSubPicCondition.P t M

/-- Prove a statement about a selected class using a representative in the condition. -/
theorem SubPicGroupCondition.inductionOnClass {P : SubPicGroupCondition c ε}
    {X : (Over (Spec (.of R)))ᵒᵖ}
    {motive : (relSubPicPresheaf c ε P.toSubPicCondition).obj X → Prop}
    (x : (relSubPicPresheaf c ε P.toSubPicCondition).obj X)
    (step : ∀ (L : RigidifiedLineBundle c ε X.unop.hom) (h : P.toSubPicCondition.P X.unop.hom L),
      motive ⟨Quotient.mk _ L, h⟩) : motive x := by
  obtain ⟨y, hy⟩ := x
  induction y using Quotient.ind with
  | _ M => exact step M hy

/-- Multiplication induced by tensoring rigidified line bundles. -/
def SubPicGroupCondition.mulObj (P : SubPicGroupCondition c ε) (X : (Over (Spec (.of R)))ᵒᵖ)
    (x y : (relSubPicPresheaf c ε P.toSubPicCondition).obj X) :
    (relSubPicPresheaf c ε P.toSubPicCondition).obj X :=
  ⟨Quotient.map₂ RigidifiedLineBundle.tensor
    (fun _ _ h _ _ k => RigidifiedLineBundle.tensor_congr h k) x.val y.val, by
      induction x using SubPicGroupCondition.inductionOnClass with
      | step M hm =>
        induction y using SubPicGroupCondition.inductionOnClass with
        | step N hn => exact P.tensor_mem _ M N hm hn⟩

/-- The unit class in the sub-Picard presheaf. -/
def SubPicGroupCondition.oneObj (P : SubPicGroupCondition c ε) (X : (Over (Spec (CommRingCat.of
    R)))ᵒᵖ) :
    (relSubPicPresheaf c ε P.toSubPicCondition).obj X :=
  ⟨relPicardPresheaf.unitClass c ε X.unop, P.toSubPicCondition.unit_mem _⟩

/-- Apply duality on the quotient itself. -/
def SubPicGroupCondition.invObj (P : SubPicGroupCondition c ε) (X : (Over (Spec (.of R)))ᵒᵖ)
    (x : (relSubPicPresheaf c ε P.toSubPicCondition).obj X) :
    (relSubPicPresheaf c ε P.toSubPicCondition).obj X :=
  ⟨Quotient.map RigidifiedLineBundle.dualBundle
    (fun M N h => by
      obtain ⟨i⟩ := (h : Nonempty (M.L ≅ N.L))
      exact ⟨Scheme.Modules.dualMapIso i⟩) x.val, by
      induction x using SubPicGroupCondition.inductionOnClass with
      | step M hm => exact P.inv_mem _ M M.dualBundle M.isInvertible.dual.2 hm⟩

/-- The commutative group structure on classes supplied by the group-stable Picard condition. -/
@[reducible]
def SubPicGroupCondition.commGroupObj (P : SubPicGroupCondition c ε) (X : (Over (Spec
    (CommRingCat.of R)))ᵒᵖ) :
    CommGroup ((relSubPicPresheaf c ε P.toSubPicCondition).obj X) where
  mul := P.mulObj X
  one := P.oneObj X
  inv := P.invObj X
  mul_assoc x y z := by
    induction x using SubPicGroupCondition.inductionOnClass
    induction y using SubPicGroupCondition.inductionOnClass
    induction z using SubPicGroupCondition.inductionOnClass
    apply Subtype.ext
    exact Quotient.sound ⟨α_ _ _ _⟩
  one_mul x := by
    induction x using SubPicGroupCondition.inductionOnClass
    apply Subtype.ext
    exact Quotient.sound ⟨λ_ _⟩
  mul_one x := by
    induction x using SubPicGroupCondition.inductionOnClass
    apply Subtype.ext
    exact Quotient.sound ⟨ρ_ _⟩
  mul_comm x y := by
    induction x using SubPicGroupCondition.inductionOnClass
    induction y using SubPicGroupCondition.inductionOnClass
    apply Subtype.ext
    exact Quotient.sound ⟨β_ _ _⟩
  inv_mul_cancel x := by
    induction x using SubPicGroupCondition.inductionOnClass with
    | step M _ =>
      apply Subtype.ext
      exact Quotient.sound (M.isInvertible.dual.2.map fun e => β_ _ _ ≪≫ e)

/-- The commutative-group-valued presheaf of classes satisfying the group-stable Picard
condition.
-/
def relSubPicCommGrpPresheaf (c : C ⟶ Spec (CommRingCat.of R)) (ε : SchemeHomOver (𝟙 (Spec
    (CommRingCat.of R))) c)
    (P : SubPicGroupCondition c ε) : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ CommGrpCat.{u + 1} where
  obj X := @CommGrpCat.of ((relSubPicPresheaf c ε P.toSubPicCondition).obj X) (P.commGroupObj X)
  map {X X'} φ :=
    let := P.commGroupObj X
    let := P.commGroupObj X'
    CommGrpCat.ofHom
      { toFun := (relSubPicPresheaf c ε P.toSubPicCondition).map φ
        map_one' := by
          apply Subtype.ext
          exact Quotient.sound ⟨Scheme.Modules.pullbackUnitIso _⟩
        map_mul' := by
          intro x y
          induction x using SubPicGroupCondition.inductionOnClass
          induction y using SubPicGroupCondition.inductionOnClass
          apply Subtype.ext
          exact Quotient.sound ⟨Scheme.Modules.pullbackTensorObjIso _ _ _⟩ }
  map_id X := by
    let := P.commGroupObj X
    have h := (relSubPicPresheaf c ε P.toSubPicCondition).map_id X
    refine CommGrpCat.hom_ext (MonoidHom.ext fun x => ?_)
    exact ConcreteCategory.congr_hom h x
  map_comp {X Y Z} φ ψ := by
    let := P.commGroupObj X
    let := P.commGroupObj Y
    let := P.commGroupObj Z
    have h := (relSubPicPresheaf c ε P.toSubPicCondition).map_comp φ ψ
    refine CommGrpCat.hom_ext (MonoidHom.ext fun x => ?_)
    exact ConcreteCategory.congr_hom h x

end AlgebraicGeometry.RelPicard

end
