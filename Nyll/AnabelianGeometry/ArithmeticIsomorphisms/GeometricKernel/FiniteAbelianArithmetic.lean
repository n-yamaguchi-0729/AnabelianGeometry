/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.FiniteQuotients
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianArithmetic

/-! # Intrinsic arithmetic kernels over possibly different finite fields -/

public section

universe u

open Function ClassFormation CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.ArithmeticIsomorphisms

variable {k κ Ω : Type u} [Field k] [Finite k] [Field κ] [Algebra k κ]
    [IsSepClosure k κ] [IsAlgClosed κ] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [GeometricallyConnected f]
    (x : Spec (.of Ω) ⟶ X)
    {l L : Type*} [Field l] [Finite l] [Field L] [Algebra l L] [IsAlgClosure l L]

/-- When the geometric image in the arithmetic abelianization is
finite, every continuous epimorphism to the absolute Galois group of
any finite field recovers the original arithmetic quotient. -/
theorem existsUnique_finite_baseEquiv_of_finite_abelianArithmetic
    (h : Finite (abelianArithmetic k κ f x).toMonoidHom.ker)
    (q : π₁ᵉᵗ(x) →* Gal(L/l)) (hq : Surjective q) (hcq : Continuous q) :
    ∃! e : Gal(κ/k) ≃ₜ* Gal(L/l), ∀ a, e (arithmeticFundamentalGroupHom k κ f x a) = q a := by
  let π := arithmeticFundamentalGroupHom k κ f x
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  refine existsUnique_finite_baseEquiv_of_torsion π.toMonoidHom q
    (arithmeticFundamentalGroupHom_surjective k κ f x) hq π.continuous hcq ?_
  intro a ha
  apply isOfFinOrder_of_finite_abelian_ker (abelianArithmetic k κ f x).toMonoidHom h
  exact (abelianArithmetic_mk k κ f x a).trans ha

end AnabelianGeometry.ArithmeticIsomorphisms
