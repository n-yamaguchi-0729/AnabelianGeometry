/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Kummer.NativeKummerNormalizationEvaluation
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationGeometricOrbits
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Native separation on punctured affine-line models

For an actual localization of the polynomial ring with the origin removed,
the original polynomial coordinate is a unit. Its original finite Kummer
cover detects the coordinate in the prescribed residue closure. The
universal property of the same localization then detects the entire residue
map and hence the actual geometric normalization orbit.

The localization model is structural input. No equality of Kummer values,
residue embeddings, or geometric orbits is an additional hypothesis.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale SchemeTheory ProCGroups.Abelian
open EtaleFundamentalGroups.Inertia
open scoped Polynomial Pointwise

namespace AnabelianGeometry.FiniteField

attribute [local instance] Ideal.Quotient.field normalizationCommAlgGaloisAction

variable (k R F κ Ω : Type) [Field k] [Fintype k]
  [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field F] [Field κ] [Field Ω]
  [Algebra k R] [Algebra k F] [Algebra k κ] [Algebra k Ω]
  [Algebra R F] [IsFractionRing R F] [Algebra R Ω] [Algebra F Ω] [Algebra κ Ω]
  [IsScalarTower k R Ω] [IsScalarTower k F Ω] [IsScalarTower R F Ω]
  [IsScalarTower k κ Ω] [Algebra.FiniteType k R] [Algebra.IsAlgebraic k κ]
  [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ]
  [IsGalois F Ω] [IsSepClosure F Ω] [IsSepClosed Ω]
  [Algebra k[X] R] [IsScalarTower k k[X] R]
  (f : k[X]) [IsLocalization.Away f R] (hX : Polynomial.X ∣ f)

include f hX

/-- On the actual punctured polynomial model, equal original decomposition
images determine the entire original geometric residue map. The finite
Kummer level and the detecting unit are constructed in the proof. -/
theorem normalizationResidueConstantMap_eq_of_decompositionImage_eq_of_polynomialLocalization
    (Q Q' : Ideal (normalizationCommAlgCat R Ω)) [Q.IsMaximal] [Q'.IsMaximal]
    (hFrob : FiniteField.frobeniusAlgEquivOfAlgebraic k κ ∈
      (normalizationResidueConstantField k R κ Ω Q).fixingSubgroup)
    (hD :
      let π := arithmeticFundamentalGroupHom k κ (Spec.algebraMap k R) (Spec.algebraMap R Ω)
      let q := (arithmeticFirstMk π.toMonoidHom.ker).comp (affineFieldSourceHom R F Ω)
      (q.toMonoidHom.comp (normalizationDecompositionInclusion R F Ω Q)).range =
        (q.toMonoidHom.comp (normalizationDecompositionInclusion R F Ω Q')).range) :
    normalizationResidueConstantMap k R κ Ω Q = normalizationResidueConstantMap k R κ Ω Q' := by
  have hu : IsUnit (algebraMap k[X] R Polynomial.X) :=
    IsLocalization.Away.isUnit_of_dvd (S := R) f hX
  have hvalue := NativeKummer.normalizationValues_eq_of_decompositionImage_eq
    k R κ Ω Q F Q' hFrob hD hu.unit
  apply IsLocalization.algHom_ext (Submonoid.powers f)
  apply Polynomial.algHom_ext
  change normalizationResidueConstantMap k R κ Ω Q (algebraMap k[X] R Polynomial.X) =
    normalizationResidueConstantMap k R κ Ω Q' (algebraMap k[X] R Polynomial.X)
  simpa only [hu.unit_spec] using hvalue

/-- The same original prime representatives are geometrically conjugate,
with trivial literal constant restriction, on the actual punctured
polynomial model. -/
theorem normalizationPrime_exists_geometric_smul_of_decompositionImage_eq_of_polynomialLocalization
    (Q Q' : PrimeSpectrum (normalizationCommAlgCat R Ω))
    [Q.asIdeal.IsMaximal] [Q'.asIdeal.IsMaximal]
    (hFrob : FiniteField.frobeniusAlgEquivOfAlgebraic k κ ∈
      (normalizationResidueConstantField k R κ Ω Q.asIdeal).fixingSubgroup)
    (hD :
      let π := arithmeticFundamentalGroupHom k κ (Spec.algebraMap k R) (Spec.algebraMap R Ω)
      let q := (arithmeticFirstMk π.toMonoidHom.ker).comp (affineFieldSourceHom R F Ω)
      (q.toMonoidHom.comp (normalizationDecompositionInclusion R F Ω Q.asIdeal)).range =
        (q.toMonoidHom.comp (normalizationDecompositionInclusion R F Ω Q'.asIdeal)).range) :
    ∃ σ : Gal(Ω/F), (σ.restrictScalars k).restrictNormal κ = 1 ∧ σ • Q = Q' :=
  normalizationPrime_exists_geometric_smul_of_residue_eq k R F κ Ω Q Q'
    (normalizationResidueConstantMap_eq_of_decompositionImage_eq_of_polynomialLocalization
      k R F κ Ω f hX Q.asIdeal Q'.asIdeal hFrob hD)

end AnabelianGeometry.FiniteField
