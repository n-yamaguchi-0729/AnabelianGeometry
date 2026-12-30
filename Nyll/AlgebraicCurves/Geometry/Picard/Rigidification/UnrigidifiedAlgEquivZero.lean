/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.Unrigidified
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible
public import Nyll.SchemeTheory.Modules.Invertible.Field
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal

/-!
# The unrigidified degree-zero Picard presheaf

The geometric-fibre condition is invariant under tensoring with a base line bundle.
It therefore defines an actual subfunctor of relative classes. At a chosen section,
normalization identifies this subfunctor with the existing pointed Picard-zero functor.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open AlgebraicGeometry NeronModelInfra

noncomputable section

namespace AlgebraicGeometry.RelPicard.Unrigidified

variable {R : Type u} [CommRing R] {C : Scheme.{u}}
  {c : C ⟶ Spec (CommRingCat.of R)}

/-- Algebraic equivalence to zero on all geometric fibres, without a rigidifying section. -/
def FibrewiseZero {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (M : LineBundle c t) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T),
    IsAlgEquivZero (fibreAt c t s)
      ((Scheme.Modules.pullback (pullback.fst (pullback.snd c t) s)).obj M.val)

theorem fibrewiseZero_baseTwist_iff {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {M N : LineBundle c t} (h : BaseTwist c t M N) : FibrewiseZero M ↔ FibrewiseZero N := by
  have compare (k : Type u) [Field k] (s : Spec (.of k) ⟶ T) :
      let F := Scheme.Modules.pullback (pullback.fst (pullback.snd c t) s)
      Nonempty (F.obj N.val ≅ F.obj M.val) := by
    obtain ⟨D, line, ⟨e⟩⟩ := h.across (pullback.fst (pullback.snd c t) s)
      (fibreAt c t s) s pullback.condition
    obtain ⟨i⟩ := Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field k D line
    let triv := (Scheme.Modules.pullback (fibreAt c t s)).mapIso i ≪≫
      Scheme.Modules.pullbackUnitIso (fibreAt c t s)
    exact ⟨e ≪≫ (triv ⊗ᵢ Iso.refl _) ≪≫ λ_ _⟩
  exact ⟨fun m k _ _ s => (m k s).of_iso (compare k s).some.symm,
    fun n k _ _ s => (n k s).of_iso (compare k s).some⟩

theorem fibrewiseZero_pullback {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ : SchemeHomOver t' t)
    {M : LineBundle c t} (hM : FibrewiseZero M) : FibrewiseZero (pullbackAlong ψ M) := by
  intro k _ _ s
  let x := s ≫ t'
  have w : (s ≫ ψ.val) ≫ t = x := (Category.assoc _ _ _).trans (congrArg (s ≫ ·) ψ.property)
  let a := fibreIso c t' s x rfl
  let b := fibreIso c t (s ≫ ψ.val) x w
  let g := a.hom ≫ b.inv
  have over : g ≫ fibreAt c t (s ≫ ψ.val) = fibreAt c t' s := by
    unfold g
    rw [Category.assoc, fibreIso_inv_fibreAt c t _ x w, fibreIso_hom_snd c t' s x rfl]
  let u := pullback.fst (pullback.snd c t') s
  let v := pullback.fst (pullback.snd c t) (s ≫ ψ.val)
  have factor : g ≫ v = u ≫ baseChangeSnd c ψ := by
    let z : SchemeHomOver x t' := ⟨s, rfl⟩
    have left : b.inv ≫ v = baseChangeSnd c (postComp ψ z) :=
      (Iso.inv_comp_eq b).mpr (fibreIso_hom_baseChangeSnd c t _ x w).symm
    have right : a.hom ≫ baseChangeSnd c z = u := fibreIso_hom_baseChangeSnd c t' s x rfl
    unfold g
    rw [Category.assoc, left, ← baseChangeSnd_comp c ψ z, ← Category.assoc, right]
  exact ((hM k (s ≫ ψ.val)).pullback g over).of_iso
    ((Stacks.Modules.pullbackSquareIso v u (baseChangeSnd c ψ) g factor).app M.val).symm

/-- The fibrewise zero condition descends to actual relative classes. -/
def classesZero {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    Classes c t → Prop :=
  Quot.lift FibrewiseZero (fun _ _ h => propext (fibrewiseZero_baseTwist_iff h))

theorem classesZero_map {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ : SchemeHomOver t' t)
    (x : Classes c t) (hx : classesZero t x) : classesZero t' (classesMap ψ x) := by
  induction x using Quot.ind with
  | _ M => exact fibrewiseZero_pullback ψ hx

/-- The actual subfunctor of fibrewise algebraically trivial relative classes. -/
def zeroSubfunctor (c : C ⟶ Spec (CommRingCat.of R)) : Subfunctor (presheaf c) where
  obj X := {x | classesZero X.unop.hom x}
  map φ := fun x hx => classesZero_map ⟨φ.unop.left, Over.w φ.unop⟩ x hx

/-- The unrigidified Picard-zero presheaf. -/
def zeroPresheaf (c : C ⟶ Spec (CommRingCat.of R)) :
    (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type (u + 1) :=
  (zeroSubfunctor c).toFunctor

theorem normalize_zero_iff
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : Classes c t) :
    classesZero t x ↔ (algEquivZeroCut c ε).onClasses t (normalize ε t x) := by
  have forget_zero (y : RigidifiedLineBundle.Classes c ε t) :
      classesZero t (forget ε t y) ↔ (algEquivZeroCut c ε).onClasses t y :=
    Quotient.inductionOn y fun _ => Iff.rfl
  exact (iff_of_eq (congrArg (classesZero t) ((classesEquiv ε t).symm_apply_apply x).symm)).trans
    (forget_zero (normalize ε t x))

/-- Normalization restricts to the fibrewise-zero classes. -/
def zeroClassesEquiv (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    {x : Classes c t // classesZero t x} ≃
      {x : RigidifiedLineBundle.Classes c ε t // (algEquivZeroCut c ε).onClasses t x} :=
  (classesEquiv ε t).subtypeEquiv (normalize_zero_iff ε t)

/-- The unrigidified and pointed Picard-zero presheaves are naturally isomorphic
whenever the curve is supplied with an actual section. -/
def zeroPresheafIso (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) :
    zeroPresheaf c ≅ relSubPicPresheaf c ε (algEquivZeroCut c ε) :=
  NatIso.ofComponents (fun X => Equiv.toIso (zeroClassesEquiv ε X.unop.hom))
    (fun {X Y} φ => by
      apply TypeCat.homEquiv.injective
      funext x
      apply Subtype.ext
      exact congrArg (fun f => f x.val) ((presheafIso ε).hom.naturality φ))

end AlgebraicGeometry.RelPicard.Unrigidified
