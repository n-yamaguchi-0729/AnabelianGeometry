module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.TameCurveRank
public import Nyll.AnabelianGeometry.WeightFiltration.CurveWeightRank

/-!
# Actual compactification ranks for the tame curve group

The canonical comparison, which keeps every original group representative, descends the
original compactification map to the tame abelian pro-p group. Its kernel and quotient have
the ranks in the type reconstruction lemma. No arithmetic weight-invariance premise is
needed for these geometric ranks.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open ProCGroups.Abelian EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)

/-- The original compactification map on the actual tame abelian pro-p quotient. -/
def tameCompactificationLinearMap :
    Additive (AbelianProPQuotient p (π₁ᵗ(M.toBase, j, xi))) →ₗ[ℤ_[p]]
      Additive (AbelianProPQuotient p (π₁ᵉᵗ(xi ≫ j))) :=
  (AbelianProPQuotient.mapLinear p (π₁ᵉᵗ(xi))
    (FiniteEtale.fundamentalGroupHom j xi)).comp
      (tameAbelianProPLinearEquiv M.toBase j p hp xi).symm.toLinearMap

omit [IsAlgClosed K] [CompactSpace X] in
/-- The descended map agrees with the actual open-immersion map on each original element. -/
theorem tameCompactificationLinearMap_apply_mk (g : π₁ᵉᵗ(xi)) :
    tameCompactificationLinearMap M j p hp xi
      (Additive.ofMul (AbelianProPQuotient.mk p _ (tameProjection M.toBase j xi g))) =
        Additive.ofMul (AbelianProPQuotient.mk p _
          (FiniteEtale.fundamentalGroupHom j xi g)) := by
  let E := tameAbelianProPLinearEquiv M.toBase j p hp xi
  let L := AbelianProPQuotient.mapLinear p (π₁ᵉᵗ(xi))
    (FiniteEtale.fundamentalGroupHom j xi)
  change L (E.symm (E (Additive.ofMul (AbelianProPQuotient.mk p _ g)))) = _
  rw [E.symm_apply_apply]
  rfl

/-- The canonical tame compactification kernel has rank r−1 and its quotient rank 2g. -/
theorem tame_compactification_kernel_quotient_finrank :
    let L := tameCompactificationLinearMap M j p hp xi
    Module.finrank ℤ_[p]
        (Additive (AbelianProPQuotient p (π₁ᵗ(M.toBase, j, xi))) ⧸ L.ker) =
        2 * genusFF K F ∧
      Module.finrank ℤ_[p] L.ker = Nat.card (M.openBoundaryPlaces j) - 1 := by
  intro L
  have : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral M.C := IsNormalIntegral.of_stalks M.C
    (fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk M.toBase x).2)
  let E := tameAbelianProPLinearEquiv M.toBase j p hp xi
  have hsurj : Function.Surjective L :=
    (AbelianProPQuotient.mapLinear_surjective p _ _
      (FiniteEtale.fundamentalGroupHom_surjective_of_isOpenImmersion j xi)).comp
        E.symm.surjective
  have : CompactSpace M.C := QuasiCompact.compactSpace_of_compactSpace M.toBase
  have hb : Nat.card (M.openBoundaryPlaces (𝟙 M.C)) = 0 := by
    have hempty : M.openBoundaryPlaces (𝟙 M.C) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact hv ⟨(M.placeEquiv.symm v).val, rfl⟩
    rw [hempty]
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  have hproper := GeometricFundamentalGroup.finrank_abelianProP_curve
    M (𝟙 M.C) p hp (xi ≫ j)
  rw [hb, Nat.zero_sub, Nat.add_zero] at hproper
  have hquot : Module.finrank ℤ_[p]
      (Additive (AbelianProPQuotient p (π₁ᵗ(M.toBase, j, xi))) ⧸ L.ker) =
        2 * genusFF K F := (L.quotKerEquivOfSurjective hsurj).finrank_eq.trans hproper
  have : Module.Finite ℤ_[p] (Additive (AbelianProPQuotient p (π₁ᵉᵗ(xi)))) :=
    (GeometricFundamentalGroup.finite_free_abelianProP_curve M j p hp xi).2
  have : Module.Finite ℤ_[p] (Additive (AbelianProPQuotient p (π₁ᵗ(M.toBase, j, xi)))) :=
    Module.Finite.of_surjective E.toLinearMap E.surjective
  have hsum := L.ker.finrank_quotient_add_finrank
  rw [hquot, GeometricFundamentalGroup.finrank_tameAbelianProP_curve M j p hp xi] at hsum
  exact ⟨hquot, Nat.add_left_cancel hsum⟩

end AnabelianGeometry.WeightFiltration
