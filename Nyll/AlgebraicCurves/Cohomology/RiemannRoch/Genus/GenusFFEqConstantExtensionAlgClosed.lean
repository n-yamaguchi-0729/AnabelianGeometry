/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.BaseChange.EllMapDomainEqConstantExtension
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.StichtenothGenusExists
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.EllEqDegreeAddOneSubGenusFF
public import Nyll.AlgebraicCurves.Places.ConstantExtension.ComapAlgebraMapEqConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseAlgClosedTranscendental

/-! # Computing both genera at a common pole order -/

public section

namespace AlgebraicCurve

private theorem ell_large_single (K F : Type*) [Field K] [IsAlgClosed K] [Field F]
    [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F] (P : Place K F)
    (n : ℤ) (large : 2 * (genusFF K F : ℤ) ≤ n) :
    (ell (Finsupp.single P n) : ℤ) = n + 1 - genusFF K F := by
  have deg : Divisor.degree (Finsupp.single P n) = n := by
    rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
  obtain ⟨_, formula⟩ := exists_canonicalDivisor_genusFF_riemannRoch K F
  rw [ell_of_canonical_formula formula (Finsupp.single P n) (by rw [deg]; omega), deg]

theorem genusFF_eq_of_constantFieldExtension_of_isAlgClosed (K F K' F' :
  Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K] [IsAlgClosed K']
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    [IsCurveOver K F] [IsCurveOver K' F']
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤) :
    genusFF K' F' = genusFF K F := by
  classical
  obtain ⟨x, tr, fin⟩ := id hfg
  obtain ⟨y, tr', fin'⟩ := id hfg'
  have : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional tr fin
  have : Algebra.EssFiniteType K' F' :=
    essFiniteType_of_transcendental_of_finiteDimensional tr' fin'
  obtain ⟨places, finiteZero, _⟩ := stichtenothGenusExists_of_isCurveOver
    (constantsAreBase_of_isAlgClosed_of_transcendental x tr)
  obtain ⟨P⟩ := places
  choose abovePlace lies order unique using
    Place.exists_comap_algebraMap_eq_of_constantFieldExtension_of_isAlgClosed
      K F K' F' hfg hfg' hgen
  have inj : Function.Injective abovePlace := by
    intro p q same
    apply Place.ext
    rw [← lies p, ← lies q, same]
  let n : ℤ := 2 * max (genusFF K F : ℤ) (genusFF K' F' : ℤ)
  have : FiniteDimensional K ↥(LSpace (0 : Divisor K F)) := finiteZero
  have : FiniteDimensional K ↥(riemannRochSpace (Finsupp.single P n)) :=
    finiteDimensional_lSpace _
  have compare := ell_mapDomain_eq_of_constantFieldExtension_of_isAlgClosed
    K F K' F' hfg hfg' hgen abovePlace order inj
    (fun q outside p h => outside p (unique p q h).symm) (Finsupp.single P n)
  rw [Finsupp.mapDomain_single] at compare
  have lower := ell_large_single K F P n (by unfold n; omega)
  have upper := ell_large_single K' F' (abovePlace P) n (by unfold n; omega)
  rw [compare, lower] at upper
  omega

end AlgebraicCurve
