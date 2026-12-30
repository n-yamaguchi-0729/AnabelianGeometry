/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverRationalPointOrbits
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.FirstCoverStalkInertia
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.NormalizationWildImageTest
public import Nyll.EtaleFundamentalGroups.Tame.FundamentalGroup

/-! # Detecting the wild kernel via first-cover stabilizers -/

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

/-- Pull a continuous map back along the full arithmetic first quotient. -/
def firstQuotientPullback {G Γ H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group Γ] [TopologicalSpace Γ] [Group H] [TopologicalSpace H]
    (π : G →ₜ* Γ) (q : ArithmeticFirstQuotient π.toMonoidHom.ker →ₜ* H) : G →ₜ* H :=
  q.comp (arithmeticFirstMk π.toMonoidHom.ker)

variable (k : Type u) [Field k] [Finite k]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]
  {Γ : Type w} [Group Γ] [TopologicalSpace Γ]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]

local notation "F" => U.functionField
local notation "Ω" => SeparableClosure U.functionField
local notation "p" => U.fromSpecStalk (genericPoint U)

variable (vπ : π₁ᵉᵗ(U.genericExtensionMorphism (SeparableClosure U.functionField)) →ₜ* Γ)
  (hπ : FirstCoverHasStalkInertia (Γ := Γ) j vπ)
  (q : ArithmeticFirstQuotient vπ.toMonoidHom.ker →ₜ* H)

include hπ

/-- A first-cover point selects an actual normalization prime. Its stabilizer intersected
with the geometric kernel gives the local inertia image for the wild-kernel test. -/
theorem firstCoverNormalizationPoint_wildImage_le_ker_iff
    (x : FirstCoverNormalizationPoint (Γ := Γ) j Ω vπ)
    (hclosed : IsClosed ({firstCoverNormalizationBase (Γ := Γ) j Ω vπ x} : Set X)) :
    normalizationWildImageAt k F Ω c j p (firstCoverNormalizationBase (Γ := Γ) j Ω vπ x) hclosed ≤
        (firstQuotientPullback (Γ := Γ) (H := H) vπ q).toMonoidHom.ker ↔
      let I := (MulAction.stabilizer (ArithmeticFirstQuotient vπ.toMonoidHom.ker) x ⊓
        (arithmeticFirstProjection vπ).toMonoidHom.ker).map q.toMonoidHom
      (ProC.proCResidualCore (FiniteGroupClass.sigmaGroup ({ringChar k}ᶜ)) I).map
        I.subtype = ⊥ := by
  let a := firstCoverNormalizationBase (Γ := Γ) j Ω vπ x
  let A := X.presheaf.stalk a
  let : Algebra A F := genericFieldSourceStalkAlgebra (p ≫ j) a
  have : IsFractionRing A F := genericFieldSourceStalk_isFractionRing (p ≫ j) a
  let : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨Q, hQ, hI⟩ := hπ x hclosed
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  rw [hI, Subgroup.map_map]
  exact normalizationWildImageAt_le_ker_iff_residualCore
    k F Ω c j p (ringChar k) (firstQuotientPullback (Γ := Γ) (H := H) vπ q) a hclosed Q hQ

/-- The map through the original arithmetic first quotient kills the entire boundary
wild kernel exactly when each boundary inertia image has trivial residual core. -/
theorem tameProjection_ker_le_first_iff :
    (tameProjection c j (U.genericExtensionMorphism Ω)).toMonoidHom.ker ≤
        (firstQuotientPullback (Γ := Γ) (H := H) vπ q).toMonoidHom.ker ↔
      ∀ x : FirstCoverNormalizationPoint (Γ := Γ) j Ω vπ,
        IsClosed ({firstCoverNormalizationBase (Γ := Γ) j Ω vπ x} : Set X) →
        firstCoverNormalizationBase (Γ := Γ) j Ω vπ x ∉ Set.range j →
        let I := (MulAction.stabilizer (ArithmeticFirstQuotient vπ.toMonoidHom.ker) x ⊓
          (arithmeticFirstProjection vπ).toMonoidHom.ker).map q.toMonoidHom
        (ProC.proCResidualCore (FiniteGroupClass.sigmaGroup ({ringChar k}ᶜ)) I).map
          I.subtype = ⊥ := by
  have hker : (tameProjection c j (U.genericExtensionMorphism Ω)).toMonoidHom.ker =
      boundaryWildKernel k F Ω c j p := tameProjection_ker c j
  rw [hker]
  refine (boundaryWildKernel_le_ker_iff k F Ω c j p
    (firstQuotientPullback (Γ := Γ) (H := H) vπ q)).trans ?_
  constructor
  · intro h x hx hb
    apply (firstCoverNormalizationPoint_wildImage_le_ker_iff k c j vπ hπ q x hx).mp
    intro γ hγ
    exact h _ hx hb γ hγ
  intro h a ha hb
  obtain ⟨x, rfl⟩ := firstCoverNormalizationBase_surjective (Γ := Γ) j Ω vπ a
  have hx := (firstCoverNormalizationPoint_wildImage_le_ker_iff k c j vπ hπ q x ha).mpr
    (h x ha hb)
  exact fun _ hγ => hx hγ

end EtaleFundamentalGroups.Tame
