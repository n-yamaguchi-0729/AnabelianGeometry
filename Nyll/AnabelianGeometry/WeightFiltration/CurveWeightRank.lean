/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveProPRank
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ConnectedCurveModel
public import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# The actual compactification kernel and quotient ranks

The original open immersion gives a surjective p-adic linear map. Actual curve ranks and
rank-nullity compute its kernel and quotient. Identifying this kernel with the arithmetic
weight subrepresentation is a separate geometric comparison, not an assumption in this
calculation.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The actual compactification kernel has rank max(r−1,0), and its quotient has rank 2g,
in every characteristic with the coefficient prime invertible. -/
theorem compactification_kernel_quotient_finrank
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X) :
    let L := AbelianProPQuotient.mapLinear p (Aut (FiniteEtale.fiber xi))
      (FiniteEtale.fundamentalGroupHom j xi)
    Module.finrank ℤ_[p]
        (Additive (AbelianProPQuotient p (Aut (FiniteEtale.fiber xi))) ⧸ L.ker) =
        2 * genusFF K F ∧
      Module.finrank ℤ_[p] L.ker = Nat.card (M.openBoundaryPlaces j) - 1 := by
  intro L
  have : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral M.C := IsNormalIntegral.of_stalks M.C
    (fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk M.toBase x).2)
  have hsurj : Function.Surjective L :=
    AbelianProPQuotient.mapLinear_surjective p _ _
      (FiniteEtale.fundamentalGroupHom_surjective_of_isOpenImmersion j xi)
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
      (Additive (AbelianProPQuotient p (Aut (FiniteEtale.fiber xi))) ⧸ L.ker) =
        2 * genusFF K F := (L.quotKerEquivOfSurjective hsurj).finrank_eq.trans hproper
  have : Module.Finite ℤ_[p]
      (Additive (AbelianProPQuotient p (Aut (FiniteEtale.fiber xi)))) :=
    (GeometricFundamentalGroup.finite_free_abelianProP_curve M j p hp xi).2
  have hsum := L.ker.finrank_quotient_add_finrank
  rw [hquot, GeometricFundamentalGroup.finrank_abelianProP_curve M j p hp xi] at hsum
  exact ⟨hquot, Nat.add_left_cancel hsum⟩

end AnabelianGeometry.WeightFiltration
