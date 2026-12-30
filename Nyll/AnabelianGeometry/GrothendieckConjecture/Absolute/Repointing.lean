/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticScalarPath

/-! # Changing the base of a curve by a field isomorphism -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AnabelianGeometry.Absolute

variable {k l A B : Type u} [Field k] [Field l] [Field A] [Field B]

/-- The structure map over the reconstructed field. We keep the same
underlying scheme, so the identification is also valid for open models. -/
def changeField {X : Scheme.{u}} (r : l ≃+* k) (f : X ⟶ Spec (.of l)) :
    X ⟶ Spec (.of k) :=
  f ≫ Spec.map (CommRingCat.ofHom r.symm.toRingHom)

variable [Algebra k A] [Algebra l B] [IsSepClosure k A] [IsSepClosure l B]
    [IsAlgClosed A] [IsAlgClosed B] [PerfectField k]

/-- Changing the ground field and the geometric base point together
induces the prescribed conjugation on the arithmetic quotient. -/
theorem exists_semilinear_path {X : Scheme.{u}} [ConnectedSpace X]
    (r : l ≃+* k) (e : B ≃+* A)
    (he : ∀ c, e (algebraMap l B c) = algebraMap k A (r c))
    (f : X ⟶ Spec (.of l)) (g : X ⟶ Spec (.of k)) [GeometricallyConnected g]
    (hg : g = changeField r f)
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ X) :
    ∃ t : fiber x ≅ fiber y, ∀ γ : π₁ᵉᵗ(x), ∀ z : A,
      arithmeticFundamentalGroupHom k A g y (continuousConjAut t γ) z =
        e (arithmeticFundamentalGroupHom l B f x γ (e.symm z)) := by
  let _ : Algebra k l := r.symm.toRingHom.toAlgebra
  let _ : Algebra k B := Algebra.compHom B (algebraMap k l)
  have : IsScalarTower k l B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let b : B ≃ₐ[k] A := AlgEquiv.ofCommutes e fun a ↦ by
    change e (algebraMap l B (r.symm a)) = _
    rw [he, r.apply_symm_apply]
  have : IsAlgClosure k B := ⟨inferInstance, b.symm.isAlgebraic⟩
  obtain ⟨t, ht⟩ := exists_arithmetic_scalar_path f g hg x y b
  exact ⟨t, fun γ z ↦ congrArg (fun σ : Gal(A/k) ↦ σ z) (ht γ)⟩

end AnabelianGeometry.Absolute
