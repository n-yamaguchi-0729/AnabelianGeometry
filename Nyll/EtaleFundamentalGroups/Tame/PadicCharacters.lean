/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Tame.FundamentalGroup
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildCharacters
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.GaloisCohomology.ProfiniteIntegers.PadicPrimaryQuotient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianArithmetic

/-! # Prime-to-characteristic integral characters kill wild inertia -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open ProCGroups.ProC

namespace EtaleFundamentalGroups.Tame

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type u} [Field k] [Finite k]
    {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j]

local notation "F" => U.functionField
local notation "Ω" => SeparableClosure U.functionField
local notation "η" => U.genericExtensionMorphism Ω
local notation "z" => U.fromSpecStalk (genericPoint U)

variable (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] [CharP k p] (h : p ≠ ℓ)

include h

/-- An integral ℓ-adic character of the arithmetic fundamental
group kills wild inertia at the geometric generic point when
ℓ is different from the characteristic. -/
theorem tameProjection_ker_le_padicCharacter_generic
    (χ : π₁ᵉᵗ(η) →ₜ* Multiplicative (PadicInt ℓ)) :
    (tameProjection c j η).toMonoidHom.ker ≤ χ.toMonoidHom.ker := by
  let κ := AlgebraicClosure k
  let : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
  let : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
  let α : κ →ₐ[k] Ω := IsSepClosed.lift
  let : Algebra κ Ω := α.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω := IsScalarTower.of_algebraMap_eq fun a ↦ (α.commutes a).symm
  have hz : (z ≫ j) ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k F)) := by
    rw [Category.assoc]
    exact fromSpecStalk_genericPoint_comp_base (j ≫ c)
  let π := arithmeticFundamentalGroupHom k κ (j ≫ c) η
  let D := π.toMonoidHom.ker
  have : CompactSpace D :=
    (isClosed_singleton.preimage π.continuous).isClosedEmbedding_subtypeVal.compactSpace
  let ρ : D →ₜ* Multiplicative (PadicInt ℓ) :=
    χ.comp ⟨D.subtype, continuous_subtypeVal⟩
  intro x hx
  have he := (tameProjection_ker c j).le hx
  obtain ⟨a, ha, rfl⟩ :=
    boundaryWildKernel_le_geometricProPrimeResidual k F Ω c j z κ hz p ℓ h he
  exact proPResidualCore_le_ker_padicCharacter ρ ha

/-- The same factorization holds at any geometric point. -/
theorem tameProjection_ker_le_padicCharacter
    {K : Type u} [Field K] [IsSepClosed K] (x : Spec (.of K) ⟶ U)
    (χ : π₁ᵉᵗ(x) →ₜ* Multiplicative (PadicInt ℓ)) :
    (tameProjection c j x).toMonoidHom.ker ≤ χ.toMonoidHom.ker := by
  let s := (nonempty_fiber_iso η x).some
  let e := continuousConjAut s
  intro g hg
  obtain ⟨a, rfl⟩ := e.surjective g
  refine tameProjection_ker_le_padicCharacter_generic c j p ℓ h
    (χ.comp (ContinuousMonoidHom.ofClass e)) ?_
  apply (tameBasepointChange c j s).injective
  rw [map_one]
  exact (tameBasepointChange_projection c j s a).trans hg

end EtaleFundamentalGroups.Tame
