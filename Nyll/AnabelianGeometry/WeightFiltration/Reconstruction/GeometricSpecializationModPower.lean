/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveAbelianPowerQuotient
public import Nyll.ProCGroups.Abelian.PowerQuotientSpecialization
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualPrimeExclusion

/-! # Geometric abelian specialization modulo an invertible integer -/

@[expose] public section

open AlgebraicGeometry CategoryTheory AlgebraicCurve
open ProCGroups ProCGroups.Abelian ProCGroups.ProC
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The original full abelian specialization induces a bijection modulo any
positive integer invertible on the base. The kernel is trivial in residue
characteristic zero and pro-residue-primary in positive characteristic. -/
theorem geometricAbelianSpecialization_bijective_modPower
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    {R k : Type*} [CommRing R] [Field k] (a : R →+* k)
    {n : ℕ} (hn : 0 < n) (hu : IsUnit (n : R))
    {H : Type 1} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : TopologicalAbelianization (π₁ᵉᵗ(x)) →ₜ* TopologicalAbelianization H)
    (hf : Function.Surjective f)
    (hker : f.ker = ⊥ ∨ ∃ (p : ℕ) (_ : Fact p.Prime) (_ : CharP k p),
      HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) f.ker) :
    let A := TopologicalAbelianization (π₁ᵉᵗ(x))
    let B := TopologicalAbelianization H
    let map := QuotientGroup.map (powMonoidHom (α := A) n).range
      (powMonoidHom (α := B) n).range f.toMonoidHom (fun _ ⟨y, hy⟩ =>
        ⟨f y, (map_pow f y n).symm.trans (congrArg f hy)⟩)
    Function.Bijective map := by
  intro A B map
  let : Finite (abelianModPower (π₁ᵉᵗ(x)) n) :=
    finite_abelianModPower_of_geometricCurve M j x n hn
  rcases hker with hzero | ⟨p, hprime, hchar, hpro⟩
  · have hAll : FiniteGroupClass.IsSigmaNumber Set.univ n := fun q _ h _ => h (Set.mem_univ q)
    exact bijective_quotientPowerMap_of_ker_le_residual Set.univ n hAll f hf (hzero ▸ bot_le)
  · have hp : p ∉ ({p}ᶜ : Set ℕ) := fun h => h rfl
    exact bijective_quotientPowerMap_of_ker_le_residual _ n
      (isSigmaNumber_compl_singleton_of_isUnit a hprime.out hu) f hf
      (subgroup_le_sigmaResidualCore_of_proP p hp f.ker hpro)

end AnabelianGeometry.WeightFiltration
