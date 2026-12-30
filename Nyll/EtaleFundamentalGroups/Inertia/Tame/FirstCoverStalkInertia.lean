/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverStalkDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildQuotient

/-! # A stalk prime realizing every closed first-cover inertia group -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open SchemeTheory TopologicalSpace ProCGroups ProCGroups.Abelian
open EtaleFundamentalGroups.Inertia
open scoped Pointwise

namespace EtaleFundamentalGroups.Tame

universe u v w

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  Inertia.normalizationCommAlgGaloisAction
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

variable {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (j : U ⟶ X) [IsOpenImmersion j]

local notation "F" => U.functionField
local notation "Ω" => SeparableClosure U.functionField
local notation "p" => U.fromSpecStalk (genericPoint U)

/-- The full geometric intersection of a first-cover stabilizer comes from an
actual maximal ideal of the normalization of the stalk at its center. -/
def FirstCoverHasStalkInertia {Γ : Type w} [Group Γ] [TopologicalSpace Γ]
    (π : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* Γ) : Prop :=
  ∀ x : FirstCoverNormalizationPoint j Ω π,
    IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X) →
    let a := firstCoverNormalizationBase j Ω π x
    let A := X.presheaf.stalk a
    let _ : Algebra A F := genericFieldSourceStalkAlgebra (p ≫ j) a
    let _ : IsFractionRing A F := genericFieldSourceStalk_isFractionRing (p ≫ j) a
    let _ : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
    let _ : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∃ Q : Ideal (normalizationCommAlgCat A Ω), Q.IsMaximal ∧
      MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker) x ⊓
          (arithmeticFirstProjection π).toMonoidHom.ker =
        (Q.inertia Gal(Ω/F)).map
          ((arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom.comp
            (fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom)

variable (k κ : Type u) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsAlgClosed κ] [IsSepClosure k κ]
  (c : X ⟶ Spec (.of k)) [IsProper c]

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)

/-- The arithmetic projection of a finite-field curve has the stated stalk
inertia property at every original closed first-cover point. -/
theorem arithmeticFirstCover_hasStalkInertia :
    FirstCoverHasStalkInertia j π := by
  intro x hclosed
  obtain ⟨z, rfl⟩ : ∃ z : (U.genericExtensionMorphism Ω ≫ j).normalization,
      firstCoverNormalizationPointMk j Ω π z = x := Quotient.exists_rep x
  intro a A instAF instFrac instAΩ instTower
  have hlocal := firstCoverNormalizationPoint_exists_stalkPrime_decomposition_inertia
    k κ Ω c (𝟙 X) j
  obtain ⟨Q, hQ, -, hI⟩ := hlocal z a rfl hclosed
  exact ⟨Q, hQ, hI⟩

end EtaleFundamentalGroups.Tame
