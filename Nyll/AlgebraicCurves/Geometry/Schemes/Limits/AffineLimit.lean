/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.Descent.Algebra.SpecProduct

/-!
# Finite stages of a relative affine point

Use the Stacks relative spectrum and its action on algebra maps. Both
existence and eventual equality are tested on the same directed family
of finite type subalgebras. For representable functors we also give the
test on underlying morphisms with the triangle equations explicit.
-/

@[expose] public section

open CategoryTheory Opposite

universe v u

namespace AlgebraicGeometry.AffineLimit

export _root_.AlgebraicGeometry (specOver)

noncomputable section

variable (R : Type u) [CommRing R] {A : Type u} [CommRing A] [Algebra R A]

/-- Projection from the ambient point to a stage. -/
abbrev specOverOfSubalgebra (B : Subalgebra R A) := specOverMap B.val

/-- Transition from the larger stage to the smaller one. -/
abbrev specOverOfLE (B C : Subalgebra R A) (h : B ≤ C) :=
  specOverMap (Subalgebra.inclusion h)

variable {R}

/-- A property holds at some finitely generated stage. -/
def atFiniteStage (P : Subalgebra R A → Prop) : Prop :=
  ∃ B : Subalgebra R A, ∃ _ : B.FG, P B

/-- Two elements with the same image agree after one transition. -/
def detectedAtStage (B : Subalgebra R A) {T U : Type v} (toLimit : T → U)
    (agrees : ∀ C : Subalgebra R A, B ≤ C → T → T → Prop) : Prop :=
  ∀ a b : T, toLimit a = toLimit b →
    atFiniteStage fun C => ∃ h : B ≤ C, agrees C h a b

variable (G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type v)

/-- The points of a presheaf on a relative affine scheme. -/
abbrev affinePointsAt (A : Type u) [CommRing A] [Algebra R A] :=
  G.obj (op (specOver R A))

/-- Each point comes from one finite stage. -/
def IsLFPSurj : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A] (a : affinePointsAt G A),
    atFiniteStage fun B : Subalgebra R A =>
      ∃ b : affinePointsAt G B, G.map (specOverOfSubalgebra R B).op b = a

/-- The equivalence relation on stages is detected by restriction. -/
def IsLFPInj : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A] (B : Subalgebra R A), B.FG →
    detectedAtStage B (fun x : affinePointsAt G B => G.map (specOverOfSubalgebra R B).op x)
      fun C h x y =>
        G.map (specOverOfLE R B C h).op x = G.map (specOverOfLE R B C h).op y

variable {X : Scheme.{u}} (ξ : X ⟶ Spec (CommRingCat.of R))

/-- An affine point of the scheme lies over the prescribed base point. -/
abbrev triangle {A : Type u} [CommRing A] [Algebra R A]
    (x : Spec (CommRingCat.of A) ⟶ X) :=
  x ≫ ξ = Spec.map (CommRingCat.ofHom (algebraMap R A))

/-- Descent of a representable point, keeping its commutativity witness separate. -/
def descends {A : Type u} [CommRing A] [Algebra R A]
    (x : Spec (CommRingCat.of A) ⟶ X) : Prop :=
  atFiniteStage fun B : Subalgebra R A =>
    ∃ y : (specOver R B).left ⟶ X,
      triangle ξ (A := ↥B) y ∧ (specOverOfSubalgebra R B).left ≫ y = x

/-- Two morphisms out of one stage agree over a larger stage. -/
def eventuallyEqual (B : Subalgebra R A) (x y : Spec (CommRingCat.of ↥B) ⟶ X) : Prop :=
  atFiniteStage fun C : Subalgebra R A =>
    ∃ h : B ≤ C, (specOverOfLE R B C h).left ≫ x = (specOverOfLE R B C h).left ≫ y

/-- The finite-stage test in terms of scheme morphisms over the base. -/
def HomIsLFP : Prop :=
  (∀ (A : Type u) [CommRing A] [Algebra R A] (x : Spec (CommRingCat.of A) ⟶ X),
    triangle ξ x → descends ξ x) ∧
  (∀ (A : Type u) [CommRing A] [Algebra R A] (B : Subalgebra R A), B.FG →
    ∀ x y : Spec (CommRingCat.of ↥B) ⟶ X,
      triangle ξ x → triangle ξ y →
      (specOverOfSubalgebra R B).left ≫ x = (specOverOfSubalgebra R B).left ≫ y →
      eventuallyEqual B x y)

end

end AlgebraicGeometry.AffineLimit
