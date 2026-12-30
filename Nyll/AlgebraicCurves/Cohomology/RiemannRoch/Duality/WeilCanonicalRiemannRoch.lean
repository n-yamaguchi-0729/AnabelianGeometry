/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.StichtenothGenusExists
public import Nyll.AlgebraicCurves.Differentials.Kaehler.WeilDifferentialRankOne
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.IndexOfSpecialtyEqEllSub
public import Nyll.AlgebraicCurves.Cohomology.IndexOfSpecialtyEqFinrankH1

/-! # The largest bound of a Weil differential

The residue pairing at zero bounds the dimension of every possible section
space. Maximize the degree subject to that bound. If a better order at even
one place were possible, one coordinate could be improved independently.
-/

public section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem tighten_at_place {φ : Module.Dual K (adeleSpace K F)}
    {W E : Divisor K F} (hw : φ ∈ omegaSpace W) (he : φ ∈ omegaSpace E)
    (p : Place K F) (better : W p < E p) :
    φ ∈ omegaSpace (W + Finsupp.single p 1) := by
  classical
  apply (Submodule.mem_dualAnnihilator φ).mpr
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp ha
  have bounded : b.val ∈ adeleBdd (W + Finsupp.single p 1) := hb
  let x : Place K F → F := Pi.single p (b.val p)
  have localPart : x ∈ adeleBdd E := by
    intro v
    unfold x
    by_cases eq : v = p
    · subst v
      rw [Pi.single_eq_same]
      apply (bounded p).trans
      rw [WithZero.exp_le_exp, add_apply, Finsupp.single_eq_same]
      omega
    rw [Pi.single_eq_of_ne eq, map_zero]
    exact zero_le
  let d : adeleSpace K F := ⟨x, adeleBdd_le_adeleSpace localPart⟩
  have other : (b - d).val ∈ adeleBdd W := by
    intro v
    change v.adicValuation (b.val v - (Pi.single p (b.val p) : Place K F → F) v) ≤ _
    by_cases eq : v = p
    · subst v
      rw [Pi.single_eq_same, sub_self, map_zero]
      exact zero_le
    rw [Pi.single_eq_of_ne eq, sub_zero]
    simpa only [add_apply, Finsupp.single_eq_of_ne eq, add_zero] using bounded v
  have vanishes := omegaSpace_vanishBdd hw (α := b - d) other
  rw [map_sub, omegaSpace_vanishBdd he (α := d) localPart, sub_zero] at vanishes
  rw [map_add, vanishes, omegaSpace_vanishGlobal hw (α := c) hc, add_zero]

theorem hasWeilCanonicalDivisor_of_genusReached [IsCurveOver K F]
    [Nonempty (Place K F)] [FiniteDimensional K (LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (reached : RiemannGenusReachedAt γ D₀) :
    HasWeilCanonicalDivisor K F := by
  classical
  intro φ member nz
  have := omegaSpace_finite_of_genusReached reached (0 : Divisor K F)
  let cap := (indexOfSpecialty (0 : Divisor K F) : ℤ) + γ
  have below (E : Divisor K F) (he : φ ∈ omegaSpace E) : E.degree < cap := by
    have inj := ell_sub_le_indexOfSpecialty E (0 : Divisor K F) he nz
    rw [sub_zero] at inj
    have := reached.isMax E
    unfold cap
    omega
  let deficit (E : Divisor K F) := (cap - E.degree).toNat
  obtain ⟨A, ha⟩ := mem_weilDifferentialModule_iff.mp member
  have existsDeficit : ∃ n, ∃ E : Divisor K F, φ ∈ omegaSpace E ∧ deficit E = n :=
    ⟨_, A, ha, rfl⟩
  obtain ⟨W, hw, minimal⟩ := Nat.find_spec existsDeficit
  refine ⟨W, hw, fun E he p => ?_⟩
  by_contra! better
  have improved := tighten_at_place hw he p better
  have smaller : Nat.find existsDeficit ≤ deficit (W + Finsupp.single p 1) :=
    Nat.find_min' existsDeficit ⟨_, improved, rfl⟩
  have room := below W hw
  have : Module.Finite K p.ResidueField := IsCurveOver.finiteResidue p
  have positive : 0 < p.deg := Module.finrank_pos
  unfold deficit at smaller minimal
  rw [map_add, Divisor.degree_single, one_mul] at smaller
  omega

theorem exists_weilCanonical_riemannRoch
    (K F : Type*) [Field K] [PerfectField K] [Field F] [Algebra K F]
    [IsCurveOver K F] [Algebra.EssFiniteType K F] (hC : ConstantsAreBase K F) :
    ∃ W : Divisor K F, ∀ D : Divisor K F,
      (ell D : ℤ) - (ell (W - D) : ℤ) = D.degree + 1 - (genusFF K F : ℤ) := by
  obtain ⟨places, finite, γ, D₀, reached⟩ := stichtenothGenusExists_of_isCurveOver hC
  have index (D) := (indexOfSpecialty_eq_of_genusReached reached D).2
  have genus : (genusFF K F : ℤ) = γ := by
    have zero := index 0
    rw [indexOfSpecialty_eq_finrank_H1, ell_zero_eq_one_of_constantsAreBase hC, map_zero] at zero
    unfold genusFF
    omega
  obtain ⟨p⟩ := id places
  let E : Divisor K F := Finsupp.single p (-2)
  have nontrivial : Nontrivial (omegaSpace E) := by
    apply Module.nontrivial_of_finrank_pos (R := K)
    rw [finrank_omegaSpace_eq_indexOfSpecialty]
    have : Module.Finite K p.ResidueField := IsCurveOver.finiteResidue p
    have positive : 0 < p.deg := Module.finrank_pos
    have bound := index E
    have degree : E.degree = -2 * (p.deg : ℤ) := Divisor.degree_single p _
    omega
  obtain ⟨φ, ne⟩ := exists_ne (0 : omegaSpace E)
  have nz : φ.val ≠ 0 := fun h => ne (Subtype.ext h)
  obtain ⟨W, bound, greatest⟩ := hasWeilCanonicalDivisor_of_genusReached reached
    (omegaSpace_le_weilDifferentialModule E φ.property) nz
  refine ⟨W, fun D => ?_⟩
  have defect := indexOfSpecialty_eq_ell_sub_of_rankOne_max
    (weilDifferentialRankOne_of_isCurveOver hC) bound nz greatest D
  have := index D
  omega

end AlgebraicCurve
