/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.TameArithmetic

/-! # Arithmetic kernels over finite fields of different characteristics -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AnabelianGeometry.ArithmeticIsomorphisms Function

namespace AnabelianGeometry.FiniteField

attribute [local instance] GeometricallyIrreducible.geometricallyConnected

variable {k : Type u} [Field k] [Finite k]
    (κ : Type u) [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
    {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
    (j : U ⟶ X) [IsOpenImmersion j] [GeometricallyIntegral (j ≫ c)]
    {K : Type u} [Field K] [IsSepClosed K] (x : Spec (.of K) ⟶ U)
    {l : Type v} [Field l] [Finite l]
    (L : Type v) [Field L] [Algebra l L] [IsSepClosure l L] [IsAlgClosed L]
    {Y V : Scheme.{v}} [IsIntegral Y] [IsIntegral V]
    (d : Y ⟶ Spec (.of l)) [SmoothOfRelativeDimension 1 d] [IsProper d]
    (i : V ⟶ Y) [IsOpenImmersion i] [GeometricallyIntegral (i ≫ d)]
    {M : Type v} [Field M] [IsSepClosed M] (y : Spec (.of M) ⟶ V)
    (p r : ℕ) [Fact p.Prime] [Fact r.Prime] [CharP k p] [CharP l r] (hpr : p ≠ r)

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) x
local notation "τ" => arithmeticFundamentalGroupHom l L (i ≫ d) y

include hpr

/-- If the same compact group is an arithmetic quotient of two
open curves in distinct characteristics, their geometric images
coincide. The two quotient maps may retain wild inertia. -/
theorem existsUnique_common_baseEquiv_of_characteristic_ne
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (f : π₁ᵉᵗ(x) →ₜ* G) (g : π₁ᵉᵗ(y) →ₜ* G) (hf : Surjective f) (hg : Surjective g)
    (a : G →ₜ* Gal(κ/k)) (b : G →ₜ* Gal(L/l))
    (ha : ∀ u, a (f u) = π u) (hb : ∀ v, b (g v) = τ v) :
    ∃! e : Gal(κ/k) ≃ₜ* Gal(L/l), ∀ z, e (a z) = b z := by
  have hsa : Surjective a := by
    intro z
    obtain ⟨u, hu⟩ := arithmeticFundamentalGroupHom_surjective k κ (j ≫ c) x z
    exact ⟨f u, (ha u).trans hu⟩
  have hsb : Surjective b := by
    intro z
    obtain ⟨v, hv⟩ := arithmeticFundamentalGroupHom_surjective l L (i ≫ d) y z
    exact ⟨g v, (hb v).trans hv⟩
  apply existsUnique_finite_baseEquiv_of_primary a.toMonoidHom b.toMonoidHom
    hsa hsb a.continuous b.continuous
  intro ℓ hℓ
  by_cases h : p ≠ ℓ
  · left
    intro z hz
    obtain ⟨u, rfl⟩ := hf z
    exact padicCharacter_eq_one_geometric κ c j x p ℓ h
      ((finiteFieldPrimaryDegree l L ℓ).comp (b.comp f)) u ((ha u).symm.trans hz)
  right
  intro z hz
  obtain ⟨v, rfl⟩ := hg z
  have hne : r ≠ ℓ := fun he ↦ h (fun eq ↦ hpr (eq.trans he.symm))
  exact padicCharacter_eq_one_geometric L d i y r ℓ hne
    ((finiteFieldPrimaryDegree k κ ℓ).comp (a.comp g)) v ((hb v).symm.trans hz)

/-- Every isomorphism of the full arithmetic groups identifies
geometric kernels when the characteristics are different. -/
theorem existsUnique_baseEquiv_of_characteristic_ne (s : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y)) :
    ∃! e : Gal(κ/k) ≃ₜ* Gal(L/l), ∀ z, e (π z) = τ (s z) :=
  existsUnique_common_baseEquiv_of_characteristic_ne κ c j x L d i y p r hpr
    (ContinuousMonoidHom.id _) (ContinuousMonoidHom.ofClass s.symm)
    Function.surjective_id s.symm.surjective π ((τ).comp (ContinuousMonoidHom.ofClass s))
    (fun _ ↦ rfl) (fun v ↦ congrArg τ (s.apply_symm_apply v))

end AnabelianGeometry.FiniteField
