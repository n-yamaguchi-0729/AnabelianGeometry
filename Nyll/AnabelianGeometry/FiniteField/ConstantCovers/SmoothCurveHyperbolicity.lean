/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Nat.Prime.Infinite
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryPlaceCardinality
public import Nyll.AnabelianGeometry.FiniteField.OriginalOpenBoundaryGeometry
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveH1Cardinality

/-! # A finite cohomology test for hyperbolicity of smooth curves -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve NeronModelInfra

namespace AnabelianGeometry.FiniteField

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ]

/-- The order of geometric étale H¹ with coefficients in the group of nth
roots of unity. The extension and the coefficient order are explicit. -/
def finiteH1Size {X : Scheme} (f : X ⟶ Spec (.of k)) (n : ℕ+) : ℕ :=
  Nat.card (Sheaf.H.{0}
    ((constantSheaf (Limits.pullback (Spec.algebraMap k κ) f).smallEtaleTopology
      AddCommGrpCat.{0}).obj (AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) κ)))) 1)

/-- A smooth curve is geometrically hyperbolic if its first étale
cohomology has order above n for some invertible coefficient order n ≥ 2,
with the stronger threshold n² in the proper case. This extra threshold
excludes proper curves of genus one. -/
def GeometricallyHyperbolic {X : Scheme} (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ n : ℕ+, 2 ≤ (n : ℕ) ∧ IsUnit ((n : ℕ) : κ) ∧
    (n : ℕ) < finiteH1Size k κ f n ∧ (IsProper f → (n : ℕ) ^ 2 < finiteH1Size k κ f n)

variable [IsAlgClosed κ] {C X : Scheme} [IsIntegral C] [IsIntegral X]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] (j : X ⟶ C) [IsOpenImmersion j]

/-- Properness is the vanishing of the number of geometric punctures. -/
theorem isProper_iff_geometricBoundary_card_eq_zero :
    IsProper (j ≫ c) ↔ Nat.card (GeometricBoundaryPoint k κ c j) = 0 := by
  constructor
  · intro hp
    have : IsProper j := IsProper.of_comp j c
    have h : IsClopen (Set.range j) :=
      ⟨j.isClosedMap.isClosed_range, j.isOpenEmbedding.isOpen_range⟩
    apply Nat.eq_zero_of_not_pos
    intro hr
    obtain ⟨x, hx⟩ := (geometricBoundaryPoint_nonempty_iff_range_compl k κ c j).mp
      (Nat.card_pos_iff.mp hr).1
    exact hx ((h.eq_univ (Set.range_nonempty j)).symm ▸ Set.mem_univ x)
  · intro hr
    have : IsIso j := by
      refine (isIso_iff_isOpenImmersion_and_surjective j).mpr ⟨inferInstance, ⟨?_⟩⟩
      intro x
      by_contra hn
      have hb := (geometricBoundaryPoint_nonempty_iff_range_compl k κ c j).mpr ⟨x, hn⟩
      exact (Nat.ne_of_gt (Nat.card_pos_iff.mpr
        ⟨hb, finite_geometricBoundaryPoint k κ c j⟩)) hr
    infer_instance

variable [QuasiCompact (j ≫ c)]

/-- The finite cohomology count uses truncated subtraction on the
boundary cardinality, including when the boundary is empty. -/
theorem finiteH1Size_eq_pow (n : ℕ+) (hn : IsUnit ((n : ℕ) : κ)) :
    finiteH1Size k κ (j ≫ c) n =
      (n : ℕ) ^ (2 * SmoothProperCurve.geometricGenus k c +
        (Nat.card (GeometricBoundaryPoint k κ c j) - 1)) := by
  let b := Spec.algebraMap k κ
  let Cκ := Limits.pullback b c
  let Xκ := Limits.pullback b (j ≫ c)
  let cκ := Limits.pullback.fst b c
  have : IsIntegral Cκ :=
    GeometricallyIntegral.geometrically_isIntegral (f := c) b
      (Limits.pullback.snd b c) cκ (IsPullback.of_hasPullback b c).flip
  have : Surjective (j ≫ c) :=
    ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩
  have : GeometricallyIntegral (j ≫ c) := GeometricallyIntegral.comp_of_isOpenImmersion j c
  have : IsIntegral Xκ := GeometricallyIntegral.isIntegral_of_subsingleton
    (Limits.pullback.fst b (j ≫ c))
  have : CompactSpace Xκ := QuasiCompact.compactSpace_of_compactSpace
    (Limits.pullback.fst b (j ≫ c))
  let : Algebra κ Cκ.functionField := (baseToFunctionField cκ).toAlgebra
  let M := CurveModel.ofSmoothProperCurve cκ
  let i : Xκ ⟶ M.C := EtaleFundamentalGroups.coefficientModelMap b c j
  have : IsOpenImmersion i := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) (EtaleFundamentalGroups.coefficientBaseChange_isPullback b c j).flip
    inferInstance
  let Ω := SeparableClosure Xκ.functionField
  have : IsSepClosed Ω := IsSepClosure.sep_closed Xκ.functionField
  have hg : SmoothProperCurve.geometricGenus k c = genusFF κ Cκ.functionField :=
    geometricGenus_eq_genusFF_coefficientPullback k κ c
  have hr : Nat.card (GeometricBoundaryPoint k κ c j) = Nat.card (M.openBoundaryPlaces i) :=
    Nat.card_congr (geometricBoundaryPointEquiv_baseChangeBoundaryPlaces k κ c j)
  rw [hg, hr]
  exact GeometricFundamentalGroup.natCard_finiteH1_eq_pow_genus_boundary_of_isUnit
    M i n hn (Xκ.genericExtensionMorphism Ω)

/-- The intrinsic test is equivalent to the usual inequality on any
smooth proper compactification. -/
theorem geometricallyHyperbolic_iff :
    GeometricallyHyperbolic k κ (j ≫ c) ↔
      0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
        (Nat.card (GeometricBoundaryPoint k κ c j) : ℤ) := by
  let d := 2 * SmoothProperCurve.geometricGenus k c +
    (Nat.card (GeometricBoundaryPoint k κ c j) - 1)
  have ht (n : ℕ+) (hn : 2 ≤ (n : ℕ)) (hu : IsUnit ((n : ℕ) : κ)) :
      ((n : ℕ) < finiteH1Size k κ (j ≫ c) n ∧
        (IsProper (j ≫ c) → (n : ℕ) ^ 2 < finiteH1Size k κ (j ≫ c) n)) ↔
      0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
        (Nat.card (GeometricBoundaryPoint k κ c j) : ℤ) := by
    have h₁ : (n : ℕ) < (n : ℕ) ^ d ↔ 1 < d := by
      simpa only [pow_one] using
        (Nat.pow_lt_pow_iff_right (show 1 < (n : ℕ) by omega) :
          (n : ℕ) ^ 1 < (n : ℕ) ^ d ↔ 1 < d)
    rw [finiteH1Size_eq_pow k κ c j n hu, isProper_iff_geometricBoundary_card_eq_zero k κ c j]
    change ((n : ℕ) < (n : ℕ) ^ d ∧ (_ → (n : ℕ) ^ 2 < (n : ℕ) ^ d)) ↔ _
    rw [h₁, Nat.pow_lt_pow_iff_right (show 1 < (n : ℕ) by omega)]
    dsimp only [d]
    omega
  constructor
  · rintro ⟨n, hn, hu, h⟩
    exact (ht n hn hu).mp h
  · intro hh
    obtain ⟨l, hbound, hl⟩ := Nat.exists_infinite_primes (ringChar κ + 1)
    let n : ℕ+ := ⟨l, hl.pos⟩
    have hu : IsUnit ((n : ℕ) : κ) := by
      apply isUnit_iff_ne_zero.mpr
      intro hz
      have hdiv := (CharP.cast_eq_zero_iff κ (ringChar κ) l).mp hz
      have he := ((Nat.dvd_prime hl).mp hdiv).resolve_left (CharP.ringChar_ne_one (R := κ))
      exact (Nat.not_succ_le_self l) (he ▸ hbound)
    exact ⟨n, hl.two_le, hu, (ht n hl.two_le hu).mpr hh⟩

end AnabelianGeometry.FiniteField
