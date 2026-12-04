/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveProPRank
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.OneBoundaryCoverType
public import Nyll.AlgebraicCurves.Models.Construction.SmoothOpenCompactification

/-!
# P-adic ranks of the original cyclic covers

The actual smooth cover has its own compactification by the existing geometric construction.
Thus the finite H¹ type test computes the p-adic rank of its original fundamental group. No
comparison with a replacement cover or assumed free module is used.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve NeronModelInfra
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The actual p-adic rank equals the finite-H¹ exponent for any smooth separated curve. -/
theorem finrank_abelianProP_eq_log_finiteH1
    (K : Type) [Field K] [IsAlgClosed K]
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (f : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 f]
    [IsSeparated f] [QuasiCompact f]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X) :
    Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p (Aut (FiniteEtale.fiber xi)))) =
      Nat.log p (Nat.card (Sheaf.H.{0}
        ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of (Additive (rootsOfUnity p K)))) 1)) := by
  let : Algebra K X.functionField := (baseToFunctionField f).toAlgebra
  obtain ⟨M, j, hj, _, _⟩ := exists_curveModel_openImmersion_of_smooth_curve K f
  let : IsOpenImmersion j := hj
  have hcard : Nat.card (Sheaf.H.{0}
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (Additive (rootsOfUnity p K)))) 1) =
        p ^ (2 * genusFF K X.functionField + (Nat.card (M.openBoundaryPlaces j) - 1)) :=
    GeometricFundamentalGroup.natCard_finiteH1_eq_pow_genus_boundary_of_isUnit
      M j ⟨p, (Fact.out : p.Prime).pos⟩ hp xi
  rw [GeometricFundamentalGroup.finrank_abelianProP_curve M j p hp xi,
    hcard, Nat.log_pow (Fact.out : p.Prime).one_lt]

/-- Every specified degree-p proper cyclic cover has the first p-adic rank in the cyclic-cover
rank formula. -/
theorem proper_cyclic_cover_finrank
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) (hg : 1 ≤ genusFF K F)
    (W : FiniteEtale M.C) [IsGalois W]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ M.C) (xiW : Spec (.of Ω) ⟶ W.left)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    (hdegree : Nat.card ((FiniteEtale.fiber xi).obj W) = p) :
    Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p (Aut (FiniteEtale.fiber xiW)))) =
      2 + 2 * p * (genusFF K F - 1) := by
  have : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral M.C := IsNormalIntegral.of_stalks M.C
    (fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk M.toBase x).2)
  have : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  have : CompactSpace M.C := QuasiCompact.compactSpace_of_compactSpace M.toBase
  have : CompactSpace W.left := QuasiCompact.compactSpace_of_compactSpace
    (show W.left ⟶ M.C from W.hom)
  have : SmoothOfRelativeDimension 1 (W.hom ≫ M.toBase) :=
    smoothOfRelativeDimension_comp 0 1 W.hom M.toBase
  exact (finrank_abelianProP_eq_log_finiteH1 K
    (show W.left ⟶ Spec (.of K) from W.hom ≫ M.toBase) p hp xiW).trans
      (GeometricFundamentalGroup.proper_cover_type_test_of_isUnit M hg W xi xiW
        p hdegree ⟨p, (Fact.out : p.Prime).pos⟩ hp (Fact.out : p.Prime).one_lt)

/-- Every specified invertible degree-p cyclic cover of a once-punctured curve has the second
p-adic rank in the cyclic-cover rank formula, independently of the chosen quotient. -/
theorem one_boundary_cyclic_cover_finrank
    {K F : Type} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    (M : CurveModel K F)
    (ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
    (hg : 1 ≤ genusFF K F)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hr : Nat.card (M.openBoundaryPlaces j) = 1)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    (W : FiniteEtale X) [IsGalois W]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ X) (xiW : Spec (.of Ω) ⟶ W.left)
    (w : (FiniteEtale.fiber xi).obj W)
    (eW : (Aut W)ᵐᵒᵖ ≃* Multiplicative (Additive (rootsOfUnity p K))) :
    Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p (Aut (FiniteEtale.fiber xiW)))) =
      1 + p * (2 * genusFF K F - 1) := by
  have : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral M.C := IsNormalIntegral.of_stalks M.C
    (fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk M.toBase x).2)
  have : IsNormalIntegral X := IsNormalIntegral.of_isOpenImmersion j
  have : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  have : CompactSpace W.left := QuasiCompact.compactSpace_of_compactSpace
    (show W.left ⟶ X from W.hom)
  have : SmoothOfRelativeDimension 1 (j ≫ M.toBase) :=
    smoothOfRelativeDimension_comp 0 1 j M.toBase
  have : SmoothOfRelativeDimension 1 (W.hom ≫ j ≫ M.toBase) :=
    smoothOfRelativeDimension_comp 0 1 W.hom (j ≫ M.toBase)
  exact (finrank_abelianProP_eq_log_finiteH1 K
    (show W.left ⟶ Spec (.of K) from W.hom ≫ j ≫ M.toBase) p hp xiW).trans
      (one_boundary_cyclic_cover_type_test_of_isUnit M ε hg j hj hr
        ⟨p, (Fact.out : p.Prime).pos⟩ hp W xi xiW w eW
        ⟨p, (Fact.out : p.Prime).pos⟩ hp (Fact.out : p.Prime).one_lt)

end AnabelianGeometry.WeightFiltration
