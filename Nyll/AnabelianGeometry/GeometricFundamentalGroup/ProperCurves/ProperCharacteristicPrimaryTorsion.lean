/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.ProperCurveH1PrimePowerLifts
public import Nyll.EtaleFundamentalGroups.Cohomology.AffinePrimaryTorsionAt

/-!
# Actual proper characteristic-primary abelian torsion-freeness

The original proper curve's actual cyclic H¹ lifts give lifts of every
original finite character at every geometric base point. The already
proved character-detection criterion removes p-torsion from its maximal
abelian pro-p quotient, and primary detection removes p-torsion from its
full topological abelianization.

This concerns the proper full etale group. An affine tame comparison is
not inferred from a quotient of a torsion-free group.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups.Cohomology
open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  (M : CurveModel K F) (p : ℕ) [Fact p.Prime] [CharP K p]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (geom : Spec (.of Ω) ⟶ M.C)

/-- Powers of the residue characteristic are nonzero as natural numbers. -/
theorem curvePrimePower_neZero (n : ℕ) : NeZero (p ^ n) :=
  ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩

attribute [local instance] curvePrimePower_neZero

/-- Every actual finite characteristic-primary character of the original
proper curve group lifts to the next cyclic power. -/
theorem exists_proper_curve_primePower_character_lift (n : ℕ)
    (χ : Aut (FiniteEtale.fiber geom) →ₜ* Multiplicative (ZMod (p ^ n))) :
    ∃ ψ : Aut (FiniteEtale.fiber geom) →ₜ* Multiplicative (ZMod (p ^ (n + 1))),
      ∀ γ, ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
        (ψ γ).toAdd = (χ γ).toAdd := by
  let A := affineWittCoefficient p n
  let B := affineWittCoefficient p (n + 1)
  have hχ : IsLocallyConstant χ := (IsLocallyConstant.iff_continuous χ).mpr χ.continuous
  let : TopologicalSpace (Multiplicative A) := ⊥
  have : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
  let : TopologicalSpace (Multiplicative B) := ⊥
  have : DiscreteTopology (Multiplicative B) := ⟨rfl⟩
  let χ' : Aut (FiniteEtale.fiber geom) →ₜ* Multiplicative A :=
    { χ.toMonoidHom with continuous_toFun := hχ.continuous }
  let a := (finiteH1CharacterEquiv A geom).symm (Additive.ofMul χ')
  obtain ⟨b, hb⟩ := proper_curve_primePowerH1_reduction_surjective M p n a
  let ψ := h1Character B geom b
  have hψ : IsLocallyConstant ψ := (IsLocallyConstant.iff_continuous ψ).mpr ψ.continuous
  refine ⟨{ ψ.toMonoidHom with continuous_toFun := hψ.continuous }, ?_⟩
  intro γ
  let α : B ⟶ A := AddCommGrpCat.ofHom
    (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).toAddMonoidHom
  have hn := congrArg (fun χ₀ => χ₀ γ) (h1Character_naturality α geom b)
  have ha := congrArg (fun χ₀ : Additive (Aut (FiniteEtale.fiber geom) →ₜ* Multiplicative A) =>
    χ₀.toMul γ) ((finiteH1CharacterEquiv A geom).apply_symm_apply (Additive.ofMul χ'))
  have hred := congrArg (fun x => h1Character A geom x γ) hb
  exact congrArg Multiplicative.toAdd (hn.trans (hred.trans ha))

/-- The actual maximal abelian pro-p quotient of the proper curve group has no p-torsion. -/
theorem proper_curve_abelianProP_eq_one_of_pow_prime
    (a : AbelianProPQuotient p (Aut (FiniteEtale.fiber geom)))
    (ha : a ^ p = 1) : a = 1 := by
  let G := Aut (FiniteEtale.fiber geom)
  apply eq_one_of_prime_pow_of_character_lifts
    (AbelianProPQuotient.hasOpenNormalBasisInClass p G) _ a ha
  intro n χ
  obtain ⟨ψ, hψ⟩ := exists_proper_curve_primePower_character_lift M p geom n
    (χ.comp (AbelianProPQuotient.mk p G))
  refine ⟨AbelianProPQuotient.liftPrimePowerCharacter p (n + 1) ψ, fun q => ?_⟩
  obtain ⟨g, rfl⟩ := AbelianProPQuotient.surjective_mk p G q
  exact hψ g

/-- The actual full proper topological abelianization has no torsion in the
characteristic prime, at every original geometric base point. -/
theorem proper_curve_abelianization_eq_one_of_pow_prime
    (a : TopologicalAbelianization (Aut (FiniteEtale.fiber geom)))
    (ha : a ^ p = 1) : a = 1 := by
  let G := Aut (FiniteEtale.fiber geom)
  have : TotallyDisconnectedSpace (TopologicalAbelianization G) :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  apply eq_one_of_prime_torsion_of_primaryQuotient_eq_one a ha
  let q := QuotientGroup.mk'
    (proCResidualCore (FiniteGroupClass.pGroup p) (TopologicalAbelianization G))
  apply proper_curve_abelianProP_eq_one_of_pow_prime M p geom (q a)
  change q a ^ p = 1
  rw [← map_pow, ha, map_one]

end AnabelianGeometry
