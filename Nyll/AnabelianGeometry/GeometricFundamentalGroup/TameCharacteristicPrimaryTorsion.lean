/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Pi1.Tame.TamePrimaryCharacterDescent
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.ProperCharacteristicPrimaryTorsion

/-!
# Characteristic-primary torsion-freeness of the actual tame abelianization

Actual tame primary characters descend to the proper curve, lift there by the proved proper
Witt argument, and pull back through the original tame compactification map.
Finite-character detection then eliminates primary torsion. This does not descend
torsion-freeness through an arbitrary quotient.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

local instance curveModelNormal
    {K F : Type} [Field K] [Field F] [Algebra K F] (M : CurveModel K F) :
    IsNormalIntegral M.C := by
  have : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  exact IsNormalIntegral.of_stalks M.C
    (fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk M.toBase x).2)

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  (M : CurveModel K F) {X : Scheme}
  [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
  (p : ℕ) [Fact p.Prime] [CharP K p]

local notation "η" => X.genericExtensionMorphism (SeparableClosure X.functionField)
local notation "G" => π₁ᵗ(M.toBase, j, η)

local instance (n : ℕ) : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩

/-- Every original tame characteristic-primary cyclic character lifts to
the next power through the actual proper compactification. -/
theorem exists_tame_curve_primePower_character_lift (n : ℕ)
    (χ : G →ₜ* Multiplicative (ZMod (p ^ n))) :
    ∃ ψ : G →ₜ* Multiplicative (ZMod (p ^ (n + 1))),
      ∀ g, ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
        (ψ g).toAdd = (χ g).toAdd := by
  have : IsCurveOver K F :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one
      M.toBase M.ffEquiv M.ffEquiv_algebraMap
  have hB : IsPGroup p (Multiplicative (ZMod (p ^ n))) := by
    apply isPGroup_iff_pow_pow_eq_one.mpr
    intro b
    refine ⟨n, ?_⟩
    change (p ^ n) • b.toAdd = 0
    simp only [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨θ, hθ⟩ := exists_primary_tame_character_descent M j p hB χ
  obtain ⟨θ', hθ'⟩ := exists_proper_curve_primePower_character_lift M p (η ≫ j) n θ
  refine ⟨θ'.comp (tameCompactificationProjection M.toBase j), fun g => ?_⟩
  have hg := DFunLike.congr_fun hθ g
  exact (hθ' (tameCompactificationProjection M.toBase j g)).trans
    (congrArg Multiplicative.toAdd hg)

/-- The original tame maximal abelian pro-p group has no characteristic-p torsion. -/
theorem tame_curve_abelianProP_eq_one_of_pow_prime
    (a : AbelianProPQuotient p G) (ha : a ^ p = 1) : a = 1 := by
  apply eq_one_of_prime_pow_of_character_lifts
    (AbelianProPQuotient.hasOpenNormalBasisInClass p G) _ a ha
  intro n χ
  obtain ⟨ψ, hψ⟩ := exists_tame_curve_primePower_character_lift M j p n
    (χ.comp (AbelianProPQuotient.mk p G))
  refine ⟨AbelianProPQuotient.liftPrimePowerCharacter p (n + 1) ψ, fun q => ?_⟩
  obtain ⟨g, rfl⟩ := AbelianProPQuotient.surjective_mk p G q
  exact hψ g

/-- The original tame full topological abelianization has no torsion at the
characteristic prime, by actual character descent and proper Witt lifting. -/
theorem tame_curve_abelianization_eq_one_of_pow_prime
    (a : TopologicalAbelianization G) (ha : a ^ p = 1) : a = 1 := by
  have : TotallyDisconnectedSpace (TopologicalAbelianization G) :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  apply eq_one_of_prime_torsion_of_primaryQuotient_eq_one a ha
  let q := QuotientGroup.mk'
    (proCResidualCore (FiniteGroupClass.pGroup p) (TopologicalAbelianization G))
  apply tame_curve_abelianProP_eq_one_of_pow_prime M j p (q a)
  change q a ^ p = 1
  rw [← map_pow, ha, map_one]

end AnabelianGeometry
