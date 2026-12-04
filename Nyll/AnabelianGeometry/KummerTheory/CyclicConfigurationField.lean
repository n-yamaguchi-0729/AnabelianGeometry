/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AnabelianGeometry.KummerTheory.CyclicCuspField
public import Nyll.AlgebraicCurves.Models.Rational.PuncturedProjectiveLineBoundaryPlaces
public import Nyll.AlgebraicCurves.Models.Rational.ProjectiveLineStandardPlace
public import Mathlib.Tactic.NormNum

/-!
# One actual finite cyclic cusp field for both rational configurations

The original homogeneous representatives determine the finite coordinate labels. Their
literal model places retain those values over every constant extension. A single finite
extension contains all radicals for both configurations, and these radicals describe every
actual omitted target place of the two covers.
-/

@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable

open AlgebraicCurve AlgebraicGeometry
open AlgebraicGeometry.ProjSpace
open scoped RatFunc
attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

namespace AnabelianGeometry.KummerTheory

/-- The literal original homogeneous labels give every finite boundary value after
arbitrary constant extension; the remaining labels are poles. -/
theorem rationalConfigurationBoundaryPlaces_coordinate_values
    (K L : Type) [Field K] [Field L] [Algebra K L]
    (s : Finset (Projectivization K (K × K))) :
    ∀ V : (projectiveLineRatFuncModel L).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart K L s),
      V.val.ord (RatFunc.X : RatFunc L) < 0 ∨ ∃ a : s,
        V.val.HasValue RatFunc.X (algebraMap K L (a.val.rep.1 / a.val.rep.2)) := by
  intro V
  obtain ⟨a, rfl⟩ := (rationalConfigurationBoundaryPlaceEquiv K L s).surjective V
  let v := extendedPunctureCoordinates K L a.val
  have hv : v ≠ 0 := extendedPunctureCoordinates_ne_zero K L a.val
  change (literalRationalPuncturePlace L v hv).ord (RatFunc.X : RatFunc L) < 0 ∨ _
  by_cases h2 : v.2 = 0
  · left
    rw [literalRationalPuncturePlace_eq_placeInfty L v hv h2, ← RatFunc.algebraMap_X,
      RationalFunctionField.ord_placeInfty_algebraMap Polynomial.X_ne_zero,
      Polynomial.natDegree_X]
    norm_num
  · right
    refine ⟨a, ?_⟩
    change (literalRationalPuncturePlace L v hv).HasValue RatFunc.X
      (algebraMap K L (a.val.rep.1 / a.val.rep.2))
    have h := literalRationalPuncturePlace_hasValue_X L v hv h2
    simpa only [RatFunc.algebraMap_X, v, extendedPunctureCoordinates, map_div₀] using h

/-- A single finite FG extension provides the actual radicals and boundary values
for both original rational configurations. -/
theorem exists_cyclic_configuration_field
    (K : Type) [Field K] [CharZero K] (hfg : Field.FG K)
    (m : ℕ) (hm : 0 < m)
    (s t : Finset (Projectivization K (K × K))) :
    ∃ L : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K L ∧ Field.FG L ∧ HasEnoughRootsOfUnity L m ∧
      ∃ (rs : s → L) (rt : t → L),
        (∀ a : s, rs a ^ m = algebraMap K L (a.val.rep.1 / a.val.rep.2)) ∧
        (∀ a : t, rt a ^ m = algebraMap K L (a.val.rep.1 / a.val.rep.2)) ∧
        (∀ V : (projectiveLineRatFuncModel L).openBoundaryPlaces
          (rationalConfigurationBaseChangeChart K L s),
          V.val.ord (RatFunc.X : RatFunc L) < 0 ∨
            ∃ a : s, V.val.HasValue RatFunc.X (rs a ^ m)) ∧
        (∀ V : (projectiveLineRatFuncModel L).openBoundaryPlaces
          (rationalConfigurationBaseChangeChart K L t),
          V.val.ord (RatFunc.X : RatFunc L) < 0 ∨
            ∃ a : t, V.val.HasValue RatFunc.X (rt a ^ m)) := by
  classical
  let vs : s → K := fun a => a.val.rep.1 / a.val.rep.2
  let vt : t → K := fun a => a.val.rep.1 / a.val.rep.2
  let E : Finset K := Finset.univ.image vs ∪ Finset.univ.image vt
  obtain ⟨L, hfinite, hfgL, hmu, hrad⟩ := exists_fg_cyclic_cusp_field K hfg m hm E
  have hrs (a : s) : ∃ b : L, b ^ m = algebraMap K L (vs a) :=
    hrad (vs a) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩))
  have hrt (a : t) : ∃ b : L, b ^ m = algebraMap K L (vt a) :=
    hrad (vt a) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩))
  choose rs hrs using hrs
  choose rt hrt using hrt
  refine ⟨L, hfinite, hfgL, hmu, rs, rt, hrs, hrt, ?_, ?_⟩
  · intro V
    rcases rationalConfigurationBoundaryPlaces_coordinate_values K L s V with h | ⟨a, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, (hrs a).symm ▸ h⟩
  · intro V
    rcases rationalConfigurationBoundaryPlaces_coordinate_values K L t V with h | ⟨a, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, (hrt a).symm ▸ h⟩

end AnabelianGeometry.KummerTheory
