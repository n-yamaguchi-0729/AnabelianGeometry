/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.Henselian.UniformizerDecomposition
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Henselian
import StacksFrontier.RingTheory.DiscreteValuationRing.StrictlyHenselianKummerUnits
import StacksFrontier.RingTheory.DiscreteValuationRing.Kummer.RingOfIntegers
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.FiniteExtension.Defectless
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# A uniformizer radical in prime to residue characteristic degree

For a finite extension of DVR valuation rings, the degree identity
`[L : K] = e f` implies that the inseparable residue degree divides the
field degree. A degree prime to the positive residue characteristic
therefore forces the actual residue extension to be separable.

If both valued fields are henselian and the base residue field is
separably closed, the residue extension is then trivial. Hensel's lemma
absorbs the unit in a uniformizer comparison. The resulting root has an
Eisenstein minimal polynomial of degree `[L : K]`, so it generates `L`.

No Galois assumption is needed for this local result. Finiteness of the
target valuation ring is essential to the degree identity used here.
This supplies the positive characteristic radical calculation for
Stacks Project, Proposition 58.30.3:
https://stacks.math.columbia.edu/tag/0C0R.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open Polynomial
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

universe u v w x

/-- A finite extension of DVR valuation rings of degree prime to the
positive residue characteristic has separable residue extension. The
inseparable degree is ruled out by the actual finite-ring degree identity. -/
theorem residue_isSeparable_of_moduleFinite_of_degree_coprime
    {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (base : DVF.{u, v} K) (target : DVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (p : ℕ) (hp : p.Prime) [CharP base.residueField p]
    (hdegree : Nat.Coprime (Module.finrank K L) p) :
    Algebra.IsSeparable base.residueField target.residueField := by
  obtain ⟨hFinite, hformula⟩ := finite_residue_and_finrank_eq_of_moduleFinite base target
  have : FiniteDimensional base.residueField target.residueField := hFinite
  have hInsepResidue : Field.finInsepDegree base.residueField target.residueField ∣
      Module.finrank base.residueField target.residueField := by
    rw [← Field.finSepDegree_mul_finInsepDegree]
    exact dvd_mul_left _ _
  have hInsepDegree : Field.finInsepDegree base.residueField target.residueField ∣
      Module.finrank K L := hInsepResidue.trans (by
    rw [hformula]
    exact dvd_mul_left _ _)
  have : ExpChar base.residueField p := ExpChar.prime hp
  obtain ⟨m, hm⟩ := finInsepDegree_eq_pow base.residueField target.residueField p
  have hmzero : m = 0 := by
    by_contra hne
    have hpd : p ∣ Module.finrank K L := by
      apply dvd_trans _ hInsepDegree
      rw [hm]
      exact dvd_pow_self p hne
    exact (hp.coprime_iff_not_dvd.mp hdegree.symm) hpd
  rw [isSeparable_iff_finInsepDegree_eq_one, hm, hmzero, pow_zero]

private theorem exists_uniformizer_radical_generator_of_residue_separable
    {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsSepClosed base.residueField]
    [Algebra.IsSeparable base.residueField target.residueField]
    (hunit : IsUnit (Module.finrank K L : base.residueField)) :
    ramificationIndex base.toDVF target.toDVF = Module.finrank K L ∧
    ∃ (ϖ : base.valuationSubring) (α : L)
        (e : AdjoinRoot (X ^ Module.finrank K L - C (ϖ : K)) ≃ₐ[K] L),
      base.valuation.IsUniformizer (ϖ : K) ∧ Prime ϖ ∧
        α ^ Module.finrank K L = algebraMap K L (ϖ : K) ∧
        IntermediateField.adjoin K ({α} : Set L) = ⊤ ∧
        e (AdjoinRoot.root (X ^ Module.finrank K L - C (ϖ : K))) = α := by
  let n := Module.finrank K L
  have hn : 0 < n := Module.finrank_pos
  obtain ⟨hFinite, hformula⟩ :=
    finite_residue_and_finrank_eq_of_moduleFinite base.toDVF target.toDVF
  have : FiniteDimensional base.residueField target.residueField := hFinite
  have hresidue : Module.finrank base.residueField target.residueField = 1 :=
    Module.finrank_of_bijective_algebraMap
      (IsSepClosed.algebraMap_bijective base.residueField target.residueField)
  have hindex : ramificationIndex base.toDVF target.toDVF = n := by
    rw [hresidue, mul_one] at hformula
    exact hformula.symm
  refine ⟨hindex, ?_⟩
  have : IsSepClosed target.residueField :=
    Algebra.IsAlgebraic.isSepClosed (F := base.residueField) (E := target.residueField)
  have hunitTarget : IsUnit (n : target.residueField) := by
    simpa only [map_natCast] using hunit.map (residueMap base.toDVF target.toDVF)
  obtain ⟨ϖ, π, u, hϖ, _hπ, hdecomp⟩ :=
    exists_uniformizers_unit_mul_target_uniformizer_pow_eq_base_uniformizer_image
      base.toDVF target.toDVF
  rw [hindex] at hdecomp
  let : HenselianLocalRing target.valuationSubring :=
    { toIsLocalRing := inferInstance
      is_henselian := fun f hf a hroot hder =>
        HenselianRing.is_henselian f hf a hroot
          (hder.map (Ideal.Quotient.mk target.maximalIdeal)) }
  have exponent : IsUnit (n : target.valuationSubring) := by
    apply IsUnit.of_map (IsLocalRing.residue target.valuationSubring)
    simpa only [map_natCast] using hunitTarget
  obtain ⟨δ, hδ⟩ := Stacks.StrictlyHenselianKummer.exists_pow_eq_of_isUnit
    target.valuationSubring exponent u.isUnit
  let αS : target.valuationSubring := δ * π
  let α : L := (αS : L)
  have hαS : αS ^ n = integerMap base.toDVF target.toDVF ϖ := by
    calc
      αS ^ n = δ ^ n * π ^ n := mul_pow δ π n
      _ = (u : target.valuationSubring) * π ^ n := by rw [hδ]
      _ = integerMap base.toDVF target.toDVF ϖ := hdecomp.symm
  have hαpow : α ^ n = algebraMap K L (ϖ : K) := by
    change ((αS ^ n : target.valuationSubring) : L) = algebraMap K L (ϖ : K)
    rw [hαS]
    exact integerMap_apply base.toDVF target.toDVF ϖ
  let : IsDiscreteValuationRing base.valuationSubring :=
    base.toDVF.valuationSubring_isDiscreteValuationRing
  let : IsFractionRing base.valuationSubring K := base.toDVF.valuationSubring_isFractionRing
  have hϖprime : Prime ϖ := dvfUniformizer_prime base.toDVF ϖ hϖ
  let f : K[X] := X ^ n - C (ϖ : K)
  have hfIrreducible : Irreducible f :=
    Stacks.KummerExtension.kummerPoly_irreducible K ϖ n hn hϖprime.irreducible
  have hfMonic : f.Monic := monic_X_pow_sub_C (ϖ : K) hn.ne'
  have hfRoot : Polynomial.aeval α f = 0 := by
    change Polynomial.aeval α (X ^ n - C (ϖ : K)) = 0
    rw [map_sub, map_pow, aeval_X, aeval_C, hαpow, sub_self]
  have hfMinpoly : f = minpoly K α :=
    minpoly.eq_of_irreducible_of_monic hfIrreducible hfRoot hfMonic
  have hαIntegral : IsIntegral K α := IsIntegral.of_finite K α
  have hadjoinRank : Module.finrank K (IntermediateField.adjoin K ({α} : Set L)) = n := by
    rw [IntermediateField.adjoin.finrank hαIntegral, ← hfMinpoly]
    exact natDegree_X_pow_sub_C _
  have hadjoin : IntermediateField.adjoin K ({α} : Set L) = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_eq le_top
    simpa only [IntermediateField.finrank_top'] using hadjoinRank
  let e : AdjoinRoot f ≃ₐ[K] L :=
    (AdjoinRoot.algEquivOfEq K f (minpoly K α) hfMinpoly).trans
      ((IntermediateField.adjoinRootEquivAdjoin K hαIntegral).trans
        ((IntermediateField.equivOfEq hadjoin).trans IntermediateField.topEquiv))
  have heRoot : e (AdjoinRoot.root f) = α := by
    simp only [e, AlgEquiv.trans_apply, AdjoinRoot.algEquivOfEq_root,
      IntermediateField.adjoinRootEquivAdjoin_apply_root,
      IntermediateField.equivOfEq_apply]
    rfl
  exact ⟨ϖ, α, e, hϖ, hϖprime, hαpow, hadjoin, heRoot⟩

/-- A finite extension of henselian DVR valuation rings of degree prime
to the positive residue characteristic, with separably closed base residue
field, is generated by a root of a base uniformizer of that same degree. -/
theorem exists_uniformizer_radical_generator_of_moduleFinite_of_degree_coprime
    {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsSepClosed base.residueField]
    (p : ℕ) (hp : p.Prime) [CharP base.residueField p]
    (hdegree : Nat.Coprime (Module.finrank K L) p) :
    ∃ (ϖ : base.valuationSubring) (α : L)
        (e : AdjoinRoot (X ^ Module.finrank K L - C (ϖ : K)) ≃ₐ[K] L),
      base.valuation.IsUniformizer (ϖ : K) ∧ Prime ϖ ∧
        α ^ Module.finrank K L = algebraMap K L (ϖ : K) ∧
        IntermediateField.adjoin K ({α} : Set L) = ⊤ ∧
        e (AdjoinRoot.root (X ^ Module.finrank K L - C (ϖ : K))) = α := by
  have : Algebra.IsSeparable base.residueField target.residueField :=
    residue_isSeparable_of_moduleFinite_of_degree_coprime
      base.toDVF target.toDVF p hp hdegree
  have hunit : IsUnit (Module.finrank K L : base.residueField) :=
    (CharP.isUnit_natCast_iff hp).mpr (hp.coprime_iff_not_dvd.mp hdegree.symm)
  exact (exists_uniformizer_radical_generator_of_residue_separable base target hunit).2

/-- A finite extension of Henselian valuation rings over a separably closed
characteristic-zero residue field is generated by a root of a base
uniformizer.  Finiteness and characteristic zero make the residue extension
finite separable, so separable closedness forces residue degree one.  The final
equivalence is the concrete `AdjoinRoot` standard form and sends its
distinguished root to the chosen generator. -/
theorem exists_uniformizer_radical_generator_of_moduleFinite_of_charZeroResidue
    {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsSepClosed base.residueField]
    [CharZero base.residueField] :
    ∃ (ϖ : base.valuationSubring) (α : L)
        (e : AdjoinRoot
          (X ^ ramificationIndex base.toDVF target.toDVF - C (ϖ : K)) ≃ₐ[K] L),
      base.valuation.IsUniformizer (ϖ : K) ∧
        Prime ϖ ∧
          α ^ ramificationIndex base.toDVF target.toDVF =
            algebraMap K L (ϖ : K) ∧
            IntermediateField.adjoin K ({α} : Set L) = ⊤ ∧
              e (AdjoinRoot.root
                (X ^ ramificationIndex base.toDVF target.toDVF - C (ϖ : K))) = α := by
  let : FiniteDimensional base.residueField target.residueField :=
    (finite_residue_and_finrank_eq_of_moduleFinite base.toDVF target.toDVF).1
  let : CharZero target.residueField :=
    charZero_of_injective_algebraMap
      (algebraMap base.residueField target.residueField).injective
  let : Algebra.IsAlgebraic base.residueField target.residueField :=
    Algebra.IsAlgebraic.of_finite base.residueField target.residueField
  let : Algebra.IsSeparable base.residueField target.residueField :=
    Algebra.IsSeparable.of_integral _ _
  have pos : 0 < Module.finrank K L := Module.finrank_pos
  have unit : IsUnit (Module.finrank K L : base.residueField) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr pos.ne')
  obtain ⟨index, radical⟩ := exists_uniformizer_radical_generator_of_residue_separable
    base target unit
  rw [index]
  exact radical

end EtaleFundamentalGroups.Kummer
