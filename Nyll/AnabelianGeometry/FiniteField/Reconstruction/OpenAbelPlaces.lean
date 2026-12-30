/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Generalized.DivisorClassPoints
public import Nyll.JacobianVarieties.Generalized.ModulusAbelDifferenceBaseChange
public import Nyll.JacobianVarieties.Generalized.ModulusAbelUniqueness

/-! # Geometric open points and their generalized divisor classes -/

@[expose] public section

universe u v w

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.GeneralizedJacobian
open scoped CategoryTheory.MonObj

namespace AlgebraicCurve.CurveModel

variable {K : Type u} [Field K] [IsAlgClosed K] {F : Type v} [Field F] [Algebra K F]
  (M : CurveModel K F) {d : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (.of K))))

local notation "S" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "U₁" => Over.mk
  (Scheme.Opens.ι (modulusComplement (modulusCurveMap D)) ≫ M.toBase)

/-- Geometric open points are determined by the corresponding places. -/
theorem modulusPlace_injective : Function.Injective (M.modulusPlace D) := by
  intro x y h
  change M.pointEquivPlace (modulusComplementSection M.toBase (modulusCurveMap D)
    ⟨x.left, Over.w x⟩) = M.pointEquivPlace (modulusComplementSection M.toBase
      (modulusCurveMap D) ⟨y.left, Over.w y⟩) at h
  apply Over.OverMorphism.ext
  apply (cancel_mono (modulusComplement (modulusCurveMap D)).ι).mp
  exact congrArg Subtype.val (M.pointEquivPlace.injective h)

/-- Precisely the support of the function-field modulus is omitted by
the geometric open points, with no assumption on multiplicities. -/
theorem compl_range_modulusPlace :
    (Set.range (M.modulusPlace D))ᶜ =
      ((M.functionFieldModulus D).support : Set (Place K F)) := by
  apply Set.ext
  intro v
  rw [Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff]
  apply not_congr
  constructor
  · rintro ⟨x, rfl⟩
    exact M.functionFieldModulus_modulusPlace_eq_zero D x
  · exact M.exists_modulusPlace_eq D v

/-- Only finitely many places have to be recovered. -/
theorem finite_compl_range_modulusPlace :
    Set.Finite (Set.range (M.modulusPlace D))ᶜ := by
  rw [M.compl_range_modulusPlace D]
  exact Finset.finite_toSet _

variable {L : Type w} [Field L] [Algebra K L]
  (N : CurveModel K L) {e : ℕ} (E : RelEffCartierDiv N.toBase e (𝟙 (Spec (.of K))))
  [GeometricallyIntegral M.toBase] [GeometricallyIntegral N.toBase]

local notation "U₂" => Over.mk
  (Scheme.Opens.ι (modulusComplement (modulusCurveMap E)) ≫ N.toBase)
local notation "J₁" => CommGrp.X (groupScheme M.toBase D)
local notation "J₂" => CommGrp.X (groupScheme N.toBase E)

/-- Transport through the constructed comparison of divisor classes
with the points of the generalized Jacobian. -/
noncomputable def modulusClassTransport (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂)) :
    (M.functionFieldModulus D).ClassGroupZero ≃+ (N.functionFieldModulus E).ClassGroupZero :=
  (M.divisorClassPointEquiv D).trans
    (ψ.toAdditive.trans (N.divisorClassPointEquiv E).symm)

/-- The group-scheme points of a transported class are the original
prescribed images under the group isomorphism. -/
theorem modulusClassTransport_apply (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂))
    (z : (M.functionFieldModulus D).ClassGroupZero) :
    N.divisorClassPointEquiv E (M.modulusClassTransport D N E ψ z) =
      ψ.toAdditive (M.divisorClassPointEquiv D z) :=
  (N.divisorClassPointEquiv E).apply_symm_apply _

/-- An Abel difference diagram gives the same diagram on pointed
classes of all open places. -/
theorem modulusClassTransport_classAbel
    (f : (S ⟶ U₁) ≃ (S ⟶ U₂)) (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂))
    (hψ : ∀ x y : S ⟶ U₁, ψ (modulusAbelDifferencePoint M.toBase D x y) =
      modulusAbelDifferencePoint N.toBase E (f x) (f y)) (b x : S ⟶ U₁) :
    M.modulusClassTransport D N E ψ
        ((M.functionFieldModulus D).classAbel (M.modulusPlace D b)
          (M.functionFieldModulus_modulusPlace_eq_zero D b) (M.modulusPlace_deg_eq_one D b)
          (M.modulusPlace D x)) =
      (N.functionFieldModulus E).classAbel (N.modulusPlace E (f b))
        (N.functionFieldModulus_modulusPlace_eq_zero E (f b))
        (N.modulusPlace_deg_eq_one E (f b)) (N.modulusPlace E (f x)) := by
  apply (N.divisorClassPointEquiv E).injective
  rw [M.modulusClassTransport_apply, M.divisorClassPointEquiv_abel, N.divisorClassPointEquiv_abel]
  have h := hψ x b
  rw [modulusAbelDifferencePoint_eq_modulusAbelMap,
    modulusAbelDifferencePoint_eq_modulusAbelMap] at h
  exact congrArg Additive.ofMul h

end AlgebraicCurve.CurveModel
