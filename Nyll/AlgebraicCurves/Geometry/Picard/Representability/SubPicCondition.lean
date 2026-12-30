/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor

/-! # Pointed subfunctors of the relative Picard presheaf -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

variable {R : Type u} [CommRing R] {C : Scheme.{u}}

/-- A subfunctor of the relative Picard presheaf containing the unit. -/
structure SubPicCondition (c : C ⟶ Spec (.of R))
    (ε : SchemeHomOver (𝟙 (Spec (.of R))) c) where
  /-- The selected classes over each test scheme. -/
  family : Subfunctor (relPicardPresheaf c ε)
  /-- The trivial bundle belongs to every fibre. -/
  pointed : ∀ X, relPicardPresheaf.unitClass c ε X ∈ family.obj (op X)

namespace SubPicCondition

variable {c : C ⟶ Spec (.of R)} {ε : SchemeHomOver (𝟙 (Spec (.of R))) c}
  (S : SubPicCondition c ε) {T T' : Scheme.{u}}

/-- Membership of an isomorphism class. -/
def onClasses (t : T ⟶ Spec (.of R)) (x : RigidifiedLineBundle.Classes c ε t) : Prop :=
  x ∈ S.family.obj (op (Over.mk t))

/-- Membership tested on a rigidified line bundle. -/
def P (t : T ⟶ Spec (.of R)) (M : RigidifiedLineBundle c ε t) : Prop :=
  S.onClasses t (Quotient.mk _ M)

@[simp] theorem onClasses_mk (t : T ⟶ Spec (.of R)) (M : RigidifiedLineBundle c ε t) :
    S.onClasses t (Quotient.mk _ M) ↔ S.P t M := Iff.rfl

theorem unit_mem (t : T ⟶ Spec (.of R)) : S.P t (RigidifiedLineBundle.unit t) :=
  S.pointed (Over.mk t)

theorem congr (t : T ⟶ Spec (.of R)) (M N : RigidifiedLineBundle c ε t)
    (e : Nonempty (M.L ≅ N.L)) (h : S.P t M) : S.P t N :=
  (congrArg (S.onClasses t) (Quotient.sound e)).mp h

theorem onClasses_classesMap {t : T ⟶ Spec (.of R)} {t' : T' ⟶ Spec (.of R)}
    (ψ : SchemeHomOver t' t) (x : RigidifiedLineBundle.Classes c ε t) (hx : S.onClasses t x) :
    S.onClasses t' (RigidifiedLineBundle.classesMap ψ x) :=
  S.family.map (schemeHomOverToOverHom ψ).op hx

theorem pullback_mem (t : T ⟶ Spec (.of R)) (t' : T' ⟶ Spec (.of R)) (ψ : SchemeHomOver t' t)
    (M : RigidifiedLineBundle c ε t) (h : S.P t M) : S.P t' (M.pullbackAlong ψ) :=
  S.onClasses_classesMap ψ (Quotient.mk _ M) h

theorem ext {S S' : SubPicCondition c ε}
    (same : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (M : RigidifiedLineBundle c ε t),
      S.P t M ↔ S'.P t M) : S = S' := by
  have e : S.family = S'.family := by
    apply le_antisymm
    · intro X x
      exact Quotient.inductionOn x fun M => (same X.unop.hom M).mp
    · intro X x
      exact Quotient.inductionOn x fun M => (same X.unop.hom M).mpr
  obtain ⟨a, u⟩ := S
  obtain ⟨b, v⟩ := S'
  change a = b at e
  subst b
  rfl

/-- Construct a pointed subfunctor by checking a test on representatives. -/
def ofPredicate
    (test : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)), RigidifiedLineBundle c ε t → Prop)
    (one : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)), test t (RigidifiedLineBundle.unit t))
    (iso : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (M N : RigidifiedLineBundle c ε t),
      Nonempty (M.L ≅ N.L) → test t M → test t N)
    (map : ∀ {T T' : Scheme.{u}} {t : T ⟶ Spec (.of R)} {t' : T' ⟶ Spec (.of R)}
      (ψ : SchemeHomOver t' t) (M : RigidifiedLineBundle c ε t),
        test t M → test t' (M.pullbackAlong ψ)) :
    SubPicCondition c ε where
  family :=
    { obj := fun X => {q |
        Quotient.lift (test X.unop.hom) (fun M N e =>
          propext ⟨iso _ M N e, iso _ N M ⟨e.some.symm⟩⟩) q}
      map f x := Quotient.inductionOn x fun M =>
        map (overHomToSchemeHomOver f.unop) M }
  pointed X := one X.hom

/-- The condition satisfied by all classes. -/
def top (c : C ⟶ Spec (.of R)) (ε : SchemeHomOver (𝟙 (Spec (.of R))) c) :
    SubPicCondition c ε := ⟨⊤, fun _ => trivial⟩

end SubPicCondition

end AlgebraicGeometry.RelPicard

end
