/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTorusKernel
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.OpenAbelPlaces

/-! # Frobenius-compatible Abel diagrams on pointed geometric models -/

public section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.GeneralizedJacobian
open scoped CategoryTheory.MonObj

namespace AlgebraicCurve.CurveModel

variable {K F L : Type} [Field K] [IsAlgClosed K] [Field F] [Field L]
  [Algebra K F] [Algebra K L] [IsCurveOver K F] [IsCurveOver K L]
  (M : CurveModel K F) {d : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (.of K))))
  (N : CurveModel K L) {e : ℕ} (E : RelEffCartierDiv N.toBase e (𝟙 (Spec (.of K))))
  [GeometricallyIntegral M.toBase] [GeometricallyIntegral N.toBase]

local notation "S" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "U₁" => Over.mk
  (Scheme.Opens.ι (modulusComplement (modulusCurveMap D)) ≫ M.toBase)
local notation "U₂" => Over.mk
  (Scheme.Opens.ι (modulusComplement (modulusCurveMap E)) ≫ N.toBase)
local notation "J₁" => CommGrp.X (groupScheme M.toBase D)
local notation "J₂" => CommGrp.X (groupScheme N.toBase E)

/-- A pointed Abel correspondence carries the toric kernel into the
toric kernel when a split Frobenius acts compatibly on the indexing
set and separates the weights on the target. -/
theorem modulusClassTransport_toPic0_eq_zero
    (f : (S ⟶ U₁) ≃ (S ⟶ U₂)) (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂))
    (hψ : ∀ x y : S ⟶ U₁, ψ (modulusAbelDifferencePoint M.toBase D x y) =
      modulusAbelDifferencePoint N.toBase E (f x) (f y))
    {I : Type*} (x : I ≃ (S ⟶ U₁)) (y : I → Place K L)
    (hy : ∀ i, N.modulusPlace E (f (x i)) = y i) (b : I)
    (g : SemilinearAut K F) (h : SemilinearAut K L) (τ : I → I)
    (hτ : ∀ i, g • M.modulusPlace D (x i) = M.modulusPlace D (x (τ i)))
    (hτ' : ∀ i, h • y i = y (τ i)) (ht' : h • y b = y b)
    (k : Type) [Field k] [Fintype k] [Algebra k K] [Algebra.IsAlgebraic k K]
    (hg : ∀ a, SemilinearAut.baseAut g a = a ^ Fintype.card k)
    (hm : ∀ v, M.functionFieldModulus D v ≠ 0 → M.functionFieldModulus D v = 1)
    (hfix : ∀ v, M.functionFieldModulus D v ≠ 0 → g • v = v)
    (hvan : ∀ {A : Type} [AddCommGroup A] (t : A →+ Pic0 K L),
      (∀ a : A, ∃ r : ℕ+, IsUnit ((r : ℕ) : k) ∧ (r : ℕ) • a = 0) →
      (∀ r : ℕ+, Function.Surjective fun a : A => (r : ℕ) • a) →
      (∀ a, h • t a = Fintype.card k • t a) → t = 0)
    (z : (M.functionFieldModulus D).ClassGroupZero)
    (hz : (M.functionFieldModulus D).toPic0 z = 0) :
    (N.functionFieldModulus E).toPic0 (M.modulusClassTransport D N E ψ z) = 0 := by
  refine (M.functionFieldModulus D).toPic0_eq_zero_of_equivariant_abel
    (N.functionFieldModulus E) g h (M.modulusPlace D (x b))
    (M.functionFieldModulus_modulusPlace_eq_zero D (x b)) (M.modulusPlace_deg_eq_one D (x b))
    (N.modulusPlace E (f (x b))) (N.functionFieldModulus_modulusPlace_eq_zero E (f (x b)))
    (N.modulusPlace_deg_eq_one E (f (x b))) (M.modulusClassTransport D N E ψ)
    (fun i => M.modulusPlace D (x i)) (fun i => N.modulusPlace E (f (x i))) ?_
    (fun i => N.functionFieldModulus_modulusPlace_eq_zero E (f (x i)))
    (fun i => M.modulusClassTransport_classAbel D N E f ψ hψ (x b) (x i))
    τ hτ ?_ ?_ k hg hm hfix hvan z hz
  · intro v hv
    obtain ⟨a, ha⟩ := M.exists_modulusPlace_eq D v hv
    obtain ⟨i, rfl⟩ := x.surjective a
    exact ⟨i, ha⟩
  · intro i
    rw [hy, hy, hτ']
  · rw [hy, ht']

end AlgebraicCurve.CurveModel
