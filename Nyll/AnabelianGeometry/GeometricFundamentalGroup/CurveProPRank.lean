/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveProPCharacters
public import Nyll.ProCGroups.Abelian.AbelianProPModule

/-!
# Rank of the actual geometric abelian pro-p quotient

The previously constructed group presentation is linear for the canonical continuous-power
action. Its finite product dimension is therefore the rank appearing of the maximal abelian
pro-p quotient.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open ProCGroups.Abelian

namespace AnabelianGeometry.GeometricFundamentalGroup

/-- The actual abelian pro-p curve group has p-adic rank 2g + max(r−1,0). -/
theorem finrank_abelianProP_curve
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X) :
    Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p (Aut (FiniteEtale.fiber xi)))) =
      2 * genusFF K F + (Nat.card (M.openBoundaryPlaces j) - 1) := by
  obtain ⟨s, hs, ⟨e⟩⟩ := exists_padicProductEquiv_abelianProP_curve M j p hp xi
  let E := padicProductLinearEquiv p (AbelianProPQuotient.hasOpenNormalBasisInClass p _) e
  calc
    _ = Module.finrank ℤ_[p] (s → ℤ_[p]) := E.finrank_eq
    _ = s.card := by rw [Module.finrank_pi, Fintype.card_coe]
    _ = _ := hs

/-- The original group is finite free for the same p-adic action used by the rank formula. -/
theorem finite_free_abelianProP_curve
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X) :
    Module.Free ℤ_[p] (Additive (AbelianProPQuotient p (Aut (FiniteEtale.fiber xi)))) ∧
      Module.Finite ℤ_[p] (Additive (AbelianProPQuotient p (Aut (FiniteEtale.fiber xi)))) := by
  obtain ⟨s, _, ⟨e⟩⟩ := exists_padicProductEquiv_abelianProP_curve M j p hp xi
  let E := padicProductLinearEquiv p (AbelianProPQuotient.hasOpenNormalBasisInClass p _) e
  let b := (Pi.basisFun ℤ_[p] s).map E.symm
  exact ⟨Module.Free.of_basis b, Module.Finite.of_basis b⟩

/-- Positive genus supplies an actual continuous cyclic quotient of the geometric
abelian pro-p group; no quotient existence hypothesis is added to the type test. -/
theorem exists_surjective_prime_character_abelianProP_curve
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (hg : 1 ≤ genusFF K F) :
    ∃ χ : AbelianProPQuotient p (Aut (FiniteEtale.fiber xi)) →ₜ*
      Multiplicative (ZMod p), Function.Surjective χ := by
  obtain ⟨s, hs, ⟨e⟩⟩ := exists_padicProductEquiv_abelianProP_curve M j p hp xi
  have hpos : 0 < s.card := by rw [hs]; omega
  obtain ⟨g, hgmem⟩ := Finset.card_pos.mp hpos
  let i : s := ⟨g, hgmem⟩
  let c : ZMod (p ^ 1) →+* ZMod p := ZMod.castHom (by rw [pow_one]) (ZMod p)
  let ρ : ℤ_[p] →+* ZMod p := c.comp (PadicInt.toZModPow 1)
  have hρ : Continuous ρ :=
    (show Continuous c from continuous_of_discreteTopology).comp
      (PadicInt.continuous_toZModPow 1)
  let χ : AbelianProPQuotient p (Aut (FiniteEtale.fiber xi)) →ₜ*
      Multiplicative (ZMod p) :=
    { toFun a := Multiplicative.ofAdd (ρ (e a i).down.toAdd)
      map_one' := by
        change Multiplicative.ofAdd (ρ (e 1 i).down.toAdd) = 1
        rw [map_one]
        exact congrArg Multiplicative.ofAdd (map_zero ρ)
      map_mul' a b := by
        rw [map_mul]
        exact congrArg Multiplicative.ofAdd (map_add ρ _ _)
      continuous_toFun := continuous_ofAdd.comp (hρ.comp
        ((continuous_toAdd.comp continuous_uliftDown).comp
          ((continuous_apply i).comp e.continuous))) }
  refine ⟨χ, ?_⟩
  intro z
  obtain ⟨a, ha⟩ := ZMod.ringHom_surjective ρ z.toAdd
  refine ⟨e.symm (fun _ => ULift.up (Multiplicative.ofAdd a)), ?_⟩
  change Multiplicative.ofAdd
    (ρ (e (e.symm (fun _ => ULift.up (Multiplicative.ofAdd a))) i).down.toAdd) = z
  rw [e.apply_symm_apply]
  exact congrArg Multiplicative.ofAdd ha

end AnabelianGeometry.GeometricFundamentalGroup
