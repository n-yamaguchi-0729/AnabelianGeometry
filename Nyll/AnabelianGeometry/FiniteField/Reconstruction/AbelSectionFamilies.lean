/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseDegEqOne
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelLinearQuantifiers
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPointQuantifiers

/-! # Moving sections of a fixed divisor -/

public section

namespace AlgebraicCurve.Constructible

universe u

variable {K F I A : Type u} [Field K] [Field F] [Algebra K F]
  [IsCurveOver K F] [IsAlgClosed K]
  [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K} {D : Divisor K F}

theorem LinearFamily.evalAtPoint {f : I → LSpace D} (hf : LinearFamily x f)
    {P : I → Place K F} (hP : PointFamily x P) :
    Scalar x (fun i => LSpace.evalAtPoint D (P i) (f i)) :=
  hf.eval (fun i => LSpace.evalAtPoint D (P i)) hP.evalAtPoint

omit [IsCurveOver K F] [IsAlgClosed K] in
theorem LinearFamily.value {f : I → LSpace D} (hf : LinearFamily x f) :
    LinearFamily x (fun i => (f i).val) :=
  hf.map (LSpace D).subtype

theorem finite_sections (R : Place K F) (D : Divisor K F) : Module.Finite K (LSpace D) := by
  have h := constantsAreBase_of_deg_eq_one R (IsCurveOver.deg_eq_one_of_isAlgClosed R)
  have : FiniteDimensional K (LSpace (0 : Divisor K F)) := by
    rw [h]
    infer_instance
  exact finiteDimensional_lSpace D

theorem Family.exists_section (R : Place K F) (D : Divisor K F)
    {p : I → LSpace D → Prop}
    (h : ∀ {J B : Type u} [CommRing B] [Algebra K B] {y : J → B →ₐ[K] K}
      (v : J → I) (f : J → LSpace D), Coordinates y x v → LinearFamily y f →
        Family y (fun j => p (v j) (f j))) :
    Family x (fun i => ∃ f, p i f) := by
  have : Module.Finite K (LSpace D) := finite_sections R D
  exact exists_vector h

theorem Family.forall_section (R : Place K F) (D : Divisor K F)
    {p : I → LSpace D → Prop}
    (h : ∀ {J B : Type u} [CommRing B] [Algebra K B] {y : J → B →ₐ[K] K}
      (v : J → I) (f : J → LSpace D), Coordinates y x v → LinearFamily y f →
        Family y (fun j => p (v j) (f j))) :
    Family x (fun i => ∀ f, p i f) := by
  have : Module.Finite K (LSpace D) := finite_sections R D
  exact forall_vector h

end AlgebraicCurve.Constructible
