/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticPrimary
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.CharacteristicPrimaryCompactification
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceBasePointComparison

/-! # Characteristic-primary compactification at a specified geometric point -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale ProCGroups ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The intrinsic characteristic-primary compactification isomorphism at
the specified point of the original open curve. -/
theorem exists_tameCharacteristicPrimaryCompactificationEquiv_at
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) [IsNormalIntegral M.C] {X : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ A : AbelianProPQuotient p (π₁ᵗ(M.toBase, j, x)) ≃ₜ*
      AbelianProPQuotient p (π₁ᵉᵗ(x ≫ j)),
      ∀ g : π₁ᵉᵗ(x), A (AbelianProPQuotient.mk p _ (tameProjection M.toBase j x g)) =
        AbelianProPQuotient.mk p _ (fundamentalGroupHom j x g) := by
  let y := X.genericExtensionMorphism (SeparableClosure X.functionField)
  obtain ⟨t⟩ := nonempty_fiber_iso x y
  let s := (pullbackFiberIso j x).symm ≪≫
    Functor.isoWhiskerLeft (FiniteEtale.pullback j) t ≪≫ pullbackFiberIso j y
  let B := TwoPrimeSet.primaryCongr p (tameBasepointChange M.toBase j t)
  let C := TwoPrimeSet.primaryCongr p (continuousConjAut s)
  let E := tameCharacteristicPrimaryCompactificationEquiv M j p
  refine ⟨B.trans (E.trans C.symm), fun g => ?_⟩
  apply C.injective
  change C (C.symm (E (B (AbelianProPQuotient.mk p _ (tameProjection M.toBase j x g))))) =
    C (AbelianProPQuotient.mk p _ (fundamentalGroupHom j x g))
  rw [C.apply_symm_apply]
  calc
    E (B (AbelianProPQuotient.mk p _ (tameProjection M.toBase j x g))) =
        E (AbelianProPQuotient.mk p _
          (tameProjection M.toBase j y (continuousConjAut t g))) := by
      dsimp only [B]
      rw [TwoPrimeSet.primaryCongr_apply_mk, tameBasepointChange_projection]
    _ = AbelianProPQuotient.mk p _ (fundamentalGroupHom j y (continuousConjAut t g)) := by
      rw [show E = tameCharacteristicPrimaryCompactificationEquiv M j p from rfl,
        tameCharacteristicPrimaryCompactificationEquiv_apply_mk,
        tameCompactificationProjection_apply_projection]
    _ = C (AbelianProPQuotient.mk p _ (fundamentalGroupHom j x g)) := by
      rw [show C = TwoPrimeSet.primaryCongr p (continuousConjAut s) from rfl,
        TwoPrimeSet.primaryCongr_apply_mk]
      exact congrArg (AbelianProPQuotient.mk p _)
        (fundamentalGroupHom_conjAut j x y t g).symm

end EtaleFundamentalGroups.Tame
