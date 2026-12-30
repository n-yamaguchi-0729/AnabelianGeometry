/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticClosurePath
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFieldExtensionPointedConjugacy

/-! # Arithmetic paths for a change of the ground field -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

variable {k l A B : Type u} [Field k] [Field l] [Field A] [Field B]
    [Algebra k l] [Algebra l B] [Algebra k B] [IsScalarTower k l B]
    [IsSepClosure k B] [IsSepClosure l B] [IsSepClosed B]
    [Algebra k A] [IsSepClosure k A] [IsSepClosed A]

/-- Given a change of scalars and an identification of the closures,
there is a path whose effect on the Galois quotient is precisely
restriction followed by that identification. -/
theorem exists_arithmetic_scalar_path {X : Scheme.{u}} [ConnectedSpace X]
    (f : X ⟶ Spec (.of l)) (g : X ⟶ Spec (.of k)) [GeometricallyConnected g]
    (hg : g = f ≫ Spec.algebraMap k l)
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ X) (e : B ≃ₐ[k] A) :
    ∃ t : fiber x ≅ fiber y, ∀ γ : π₁ᵉᵗ(x),
      arithmeticFundamentalGroupHom k A g y (continuousConjAut t γ) =
        AlgEquiv.autCongr e ((arithmeticFundamentalGroupHom l B f x γ).restrictScalars k) := by
  obtain ⟨α, hα⟩ := arithmeticFundamentalGroupHom_fieldExtension_pointed_conjugate
    k l B g f (𝟙 X) ((Category.id_comp g).trans hg) x x (Category.comp_id x)
  obtain ⟨t, ht⟩ := exists_arithmetic_closure_path g x y (α.trans e)
  refine ⟨t, fun γ ↦ ?_⟩
  rw [ht, hα, pointedFundamentalGroupHom_id]
  rfl

end AlgebraicGeometry.FiniteEtale
