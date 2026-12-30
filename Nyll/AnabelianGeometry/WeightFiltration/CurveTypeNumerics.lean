/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.ResidueNumericalInvariants
public import Nyll.AnabelianGeometry.WeightFiltration.ArithmeticNumericalInvariants
public import Nyll.AnabelianGeometry.WeightFiltration.CompactificationResidueKernel
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveH1Cardinality

/-!
# The actual finite-coefficient type invariants in arbitrary characteristic

The existing residue map and Kummer comparisons already supply the geometric objects. The
invertible-coefficient H1 formula removes the unnecessary characteristic-zero restriction
from the residue-kernel count. These are the finite-level numerical assertions; the adic
rank comparison and the covering test for empty versus singleton boundary are separate
obligations.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicCurve NeronModelInfra

namespace AnabelianGeometry.WeightFiltration

variable {K F : Type} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [IsCurveOver K F]
  (M : CurveModel K F)
  (ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
  (n : ℕ+)
  {X : Scheme} [IsIntegral X] [CompactSpace X]
  (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
  (hn : IsUnit ((n : ℕ) : K))
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)

include ε

/-- The existing actual residue kernel has the expected cardinality in every characteristic
when the coefficient order is invertible. -/
theorem natCard_finiteResidue_ker_of_isUnit :
    Nat.card (finiteResidue M n j hj hn xi).ker = (n : ℕ) ^ (2 * genusFF K F) := by
  have : Algebra.EssFiniteType K F := by
    let : Algebra K M.C.functionField := (baseToFunctionField M.toBase).toAlgebra
    let e : F ≃ₐ[K] M.C.functionField :=
      AlgEquiv.ofCommutes (e := M.ffEquiv) M.ffEquiv_algebraMap
    exact (Algebra.EssFiniteType.iff_of_algEquiv e).mpr
      (AlgebraicCurve.essFiniteType_functionField M.toBase)
  have : GeometricallyIntegral M.toBase := geometricallyIntegral_of_isAlgClosed M.toBase
  calc
    Nat.card (finiteResidue M n j hj hn xi).ker =
        Nat.card (Additive (Pic0.kummerUnits K F n ⧸ Pic0.kummerPowers K F n)) :=
      (Nat.card_congr (properKummerEquivFiniteResidueKernel M n j hj hn xi)).symm
    _ = Nat.card (Pic0.kummerUnits K F n ⧸ Pic0.kummerPowers K F n) := rfl
    _ = Nat.card (Pic0.torsion K F (n : ℕ)) :=
      Nat.card_congr (Pic0.kummerDivisorEquiv K F n).toEquiv
    _ = Nat.card (FiniteKummerH1 K M.C n) :=
      Nat.card_congr (M.kummerTorsionCohomologyEquiv n hn ε.val).toEquiv
    _ = (n : ℕ) ^ (2 * genusFF K F) :=
      M.natCard_finiteH1_eq_pow_genus_of_isUnit ε n hn ε.val

/-- Both finite-level exponents recover the genus and truncated boundary count.
This simultaneously covers zero and one boundary point, whose separation uses a cover. -/
theorem finiteResidue_type_exponents (hn₁ : 1 < (n : ℕ)) :
    Nat.log (n : ℕ) (Nat.card (finiteResidue M n j hj hn xi).ker) = 2 * genusFF K F ∧
      Nat.log (n : ℕ) (Nat.card (finiteResidue M n j hj hn xi).range) =
        Nat.card (M.openBoundaryPlaces j) - 1 := by
  classical
  let : Fintype (M.openBoundaryPlaces j) := (M.openBoundaryPlaces_finite j).fintype
  rw [Nat.card_eq_fintype_card (α := M.openBoundaryPlaces j)]
  rw [natCard_finiteResidue_ker_of_isUnit M ε n j hj hn xi,
    natCard_finiteResidue_range_eq_pow_boundaryCard_sub_one M ε n j hj hn xi,
    Nat.log_pow hn₁, Nat.log_pow hn₁]
  exact ⟨rfl, rfl⟩

/-- With at most one boundary point, every actual finite-coefficient class has zero residue. -/
theorem finiteResidue_eq_zero_of_boundaryCard_le_one
    (hb : Nat.card (M.openBoundaryPlaces j) ≤ 1) (x : FiniteKummerH1 K X n) :
    finiteResidue M n j hj hn xi x = 0 := by
  classical
  let : Fintype (M.openBoundaryPlaces j) := (M.openBoundaryPlaces_finite j).fintype
  have hcard : Nat.card (finiteResidue M n j hj hn xi).range = 1 := by
    rw [natCard_finiteResidue_range_eq_pow_boundaryCard_sub_one M ε n j hj hn xi,
      ← Nat.card_eq_fintype_card, Nat.sub_eq_zero_of_le hb, pow_zero]
  have : Subsingleton (finiteResidue M n j hj hn xi).range :=
    (Nat.card_eq_one_iff_unique.mp hcard).1
  exact congrArg Subtype.val
    (Subsingleton.elim (⟨finiteResidue M n j hj hn xi x, ⟨x, rfl⟩⟩ :
      (finiteResidue M n j hj hn xi).range) 0)

include hj hn xi in
/-- For zero or one boundary point, the actual compactification pullback on every
invertible finite coefficient is bijective. This supplies descent of abelian cyclic covers. -/
theorem compactificationFiniteH1Pullback_bijective_of_boundaryCard_le_one
    [Algebra.EssFiniteType K F] (hb : Nat.card (M.openBoundaryPlaces j) ≤ 1) :
    Function.Bijective (EtaleFundamentalGroups.Cohomology.constantCohomologyPullback j
      (AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K))) 1) := by
  refine ⟨compactificationFiniteH1Pullback_injective M n j xi, ?_⟩
  intro x
  have hx : x ∈ (finiteResidue M n j hj hn xi).ker :=
    finiteResidue_eq_zero_of_boundaryCard_le_one M ε n j hj hn xi hb x
  rw [← compactificationFiniteH1Pullback_range M n j hj hn xi] at hx
  exact hx

end AnabelianGeometry.WeightFiltration
