/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MulMemLSpaceAdd
public import Nyll.AlgebraicCurves.Divisors.Degree.PoleData
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Rational.TranscendenceTowerPoleDivisorApply
public import Nyll.AlgebraicCurves.FunctionFields.Rational.TranscendenceTowerDegreePoleDivisorEqFinrank
public import Mathlib.RingTheory.AlgebraTower
public import Nyll.AlgebraicCurves.FunctionFields.LinearAlgebra.LinearIndependentPowTranscendental
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Mathlib.Tactic.Linarith
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import StacksFrontier.RingTheory.Trace.Discriminant

/-!
# Genus bounds by counting monomials

Take an integral basis of the extension field over the rational function field.
Away from infinity all its members are regular. A single pole allowance suffices
for the whole basis. Multiplication by successive powers of the coordinate then
gives a lower bound on the dimension in every larger pole allowance.
-/

@[expose] public section

namespace AlgebraicCurves.Places.Rational.Proofs.RationalFieldStichtenothRatFunc

open Polynomial IsLocalRing
open AlgebraicCurves.Cohomology.RiemannRoch.Proofs
open IndexOfSpecialty_eq_of_genusReached.AlgebraicCurve

namespace AlgebraicCurve
open _root_.AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem stichtenothGenusExists_of_bounded
    [IsCurveOver K F] [Nonempty (Place K F)]
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    (hbdd : RiemannGenusBounded K F) :
    StichtenothGenusExists K F :=
  And.intro inferInstance (And.intro inferInstance
    (exists_riemannGenusReachedAt_of_bounded hbdd))

theorem indexOfSpecialtyFinite_of_stichtenothGenusExists
    [IsCurveOver K F] (hSG : StichtenothGenusExists K F) :
    IndexOfSpecialtyFinite K F := by
  obtain ⟨places, finite, _, D, attained⟩ := hSG
  exact ⟨D, (_root_.AlgebraicCurve.indexOfSpecialty_eq_of_genusReached attained D).1⟩

end AlgebraicCurve

noncomputable section

open Module WithZero

namespace AlgebraicCurve
open _root_.AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem pow_mem_lSpace_nsmul {B : Divisor K F} {f : F} (hf : f ∈ LSpace B) (j : ℕ) :
    f ^ j ∈ LSpace (j • B) := by
  apply mem_lSpace_iff.mpr
  intro v
  rw [map_pow, smul_apply, WithZero.exp_nsmul]
  exact pow_le_pow_left₀ zero_le (mem_lSpace_iff.mp hf v) j

private theorem poleGrowth [IsCurveOver K F]
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    (P : PoleDivisorPackage K F) (m : ℕ) :
    (m + 1) * P.n ≤ ell ((m + P.c) • P.B) := by
  let D := (m + P.c) • P.B
  have : FiniteDimensional K (LSpace D) := _root_.AlgebraicCurve.finiteDimensional_lSpace D
  have bounded (p : Fin (m + 1) × Fin P.n) : P.x ^ (p.1 : ℕ) * P.u p.2 ∈ LSpace D := by
    have leD : ((p.1 : ℕ) + P.c) • P.B ≤ D := by
      intro v
      unfold D
      rw [smul_apply, smul_apply]
      exact nsmul_le_nsmul_left (show (0 : ℤ) ≤ P.B v from P.hB_eff v)
        (Nat.add_le_add_right (Nat.le_of_lt_succ p.1.isLt) P.c)
    apply lSpace_mono leD
    rw [add_nsmul]
    exact mul_mem_lSpace_add (pow_mem_lSpace_nsmul P.hx_mem _) (P.hu_mem _)
  let f : Fin (m + 1) × Fin P.n → LSpace D := fun p => ⟨_, bounded p⟩
  have indep : LinearIndependent K f := by
    apply LinearIndependent.of_comp (LSpace D).subtype
    exact P.lin_indep.comp (Prod.map (Fin.val : Fin (m + 1) → ℕ) (id : Fin P.n → Fin P.n))
      (Function.Injective.prodMap Fin.val_injective Function.injective_id)
  simpa only [Fintype.card_prod, Fintype.card_fin] using indep.fintype_card_le_finrank

theorem riemannGenusBounded_of_poleDivisorPackage [IsCurveOver K F] [Nonempty (Place K F)]
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    (P : PoleDivisorPackage K F) :
    RiemannGenusBounded K F := by
  classical
  refine ⟨(P.c : ℤ) * P.n, fun D => ?_⟩
  let A := D ⊔ 0
  let m := (Divisor.degree A).toNat
  let B := (m + P.c) • P.B
  have : FiniteDimensional K (LSpace B) := _root_.AlgebraicCurve.finiteDimensional_lSpace B
  have growth : ((m : ℤ) + 1) * P.n ≤ (ell B : ℤ) := by exact_mod_cast poleGrowth P m
  -- More independent functions than the number of conditions imposed by A.
  have enough : m + 1 ≤ ell B := (Nat.le_mul_of_pos_right _ P.hn_pos).trans (poleGrowth P m)
  have small : B - A ≤ B := by
    intro v
    rw [sub_apply]
    exact sub_le_self _ ((show 0 ≤ A from le_sup_right) v)
  have loss := _root_.AlgebraicCurve.ell_sub_ell_le_degree_sub_degree small
  rw [map_sub, sub_sub_cancel] at loss
  have nonzero : LSpace (B - A) ≠ ⊥ := by
    intro eq
    have vanishes : ell (B - A) = 0 := by rw [ell, eq, finrank_bot]
    have bound : Divisor.degree A ≤ m := Int.self_le_toNat _
    omega
  obtain ⟨z, hz, nz⟩ := (Submodule.ne_bot_iff _).mp nonzero
  obtain ⟨Z, ord, deg⟩ := HasPrincipalDivisors.exists_divisor (K := K) z nz
  -- Translate B by the principal divisor of z and compare directly with D.
  have shift : D ≤ B + Z := by
    refine le_trans (show D ≤ A from le_sup_left) ?_
    intro v
    have h := ((mem_lSpace_iff_ord.mp hz).resolve_left nz) v
    rw [sub_apply] at h
    rw [add_apply, ord]
    omega
  have : FiniteDimensional K (LSpace (B + Z)) := _root_.AlgebraicCurve.finiteDimensional_lSpace _
  have comp := _root_.AlgebraicCurve.ell_sub_ell_le_degree_sub_degree shift
  have eq : ell (B + Z) = ell B := (LinearEquiv.finrank_eq (lSpaceShiftEquiv B nz ord)).symm
  have d : Divisor.degree B = ((m : ℤ) + P.c) * P.n := by
    unfold B
    rw [map_nsmul, nsmul_eq_mul, Nat.cast_add, P.degB_eq]
  rw [eq, map_add, deg, add_zero, d] at comp
  linarith [Int.natCast_nonneg P.n]

theorem stichtenothGenusExists_of_poleDivisorPackage [IsCurveOver K F] [Nonempty (Place K F)]
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    (P : PoleDivisorPackage K F) :
    StichtenothGenusExists K F :=
  (riemannGenusBounded_of_poleDivisorPackage P) |> stichtenothGenusExists_of_bounded

theorem indexOfSpecialtyFinite_of_poleDivisorPackage [IsCurveOver K F] [Nonempty (Place K F)]
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    (P : PoleDivisorPackage K F) :
    IndexOfSpecialtyFinite K F :=
  indexOfSpecialtyFinite_of_stichtenothGenusExists
    (stichtenothGenusExists_of_poleDivisorPackage P)

theorem indexOfSpecialtyFinite_of_hasPoleDivisorPackage [IsCurveOver K F]
    [Nonempty (Place K F)] [FiniteDimensional K (LSpace (0 : Divisor K F))]
    (h : HasPoleDivisorPackage K F) :
    IndexOfSpecialtyFinite K F :=
  Nonempty.elim h indexOfSpecialtyFinite_of_poleDivisorPackage

theorem stichtenothGenusExists_of_hasPoleDivisorPackage [IsCurveOver K F]
    [Nonempty (Place K F)] [FiniteDimensional K (LSpace (0 : Divisor K F))]
    (h : HasPoleDivisorPackage K F) :
    StichtenothGenusExists K F :=
  Nonempty.elim h stichtenothGenusExists_of_poleDivisorPackage

end AlgebraicCurve

end

noncomputable section

open Module

namespace AlgebraicCurve
open _root_.AlgebraicCurve

variable {K E F : Type*} [Field K] [Field E] [Field F]
  [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F]

namespace TranscendenceTower
open _root_.AlgebraicCurve.TranscendenceTower

variable [FiniteDimensional E F] [Algebra.IsSeparable E F] [HasPrincipalDivisors K F]
variable (T : TranscendenceTower K E F)

omit [FiniteDimensional E F] [Algebra.IsSeparable E F] [HasPrincipalDivisors K F] in
theorem xF_ne_zero : T.xF ≠ 0 := by
  apply (map_ne_zero (algebraMap E F)).mpr
  intro eq
  have pole := T.hxv
  rw [eq, Place.ord_zero] at pole
  omega

omit [FiniteDimensional E F] in
/-- The pole divisor of the tower coordinate is effective. -/
theorem _root_.AlgebraicCurve.TranscendenceTower.poleDivisor_nonneg : 0 ≤ T.poleDivisor
  := by
  intro w
  change (0 : ℤ) ≤ T.poleDivisor w
  rw [T.poleDivisor_apply]
  apply mul_nonneg (Int.natCast_nonneg _)
  by_cases h : w.restrict E = T.v
  · rw [h, Finsupp.single_eq_same]
    exact zero_le_one
  · rw [Finsupp.single_eq_of_ne h]

omit [FiniteDimensional E F] in
/-- The tower coordinate belongs to the Riemann–Roch space of its pole divisor. -/
theorem _root_.AlgebraicCurve.TranscendenceTower.xF_mem_lSpace_poleDivisor : T.xF ∈ LSpace
  T.poleDivisor := by
  refine mem_lSpace_iff_ord.mpr (.inr fun w => ?_)
  rw [T.poleDivisor_apply, ← mul_neg, Place.ord_restrict]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  by_cases h : w.restrict E = T.v
  · rw [h, Finsupp.single_eq_same, T.hxv]
  · rw [Finsupp.single_eq_of_ne h, neg_zero]
    exact T.hxreg _ h

omit [FiniteDimensional E F] in
/-- A finite family regular away from the tower place has a common pole-divisor bound. -/
theorem
  _root_.AlgebraicCurve.TranscendenceTower.exists_forall_mem_lSpace_nsmul_poleDivisor {n : ℕ} (u :
  Fin n → F)
    (hreg : ∀ i, ∀ w : Place K F, w.restrict E ≠ T.v → 0 ≤ w.ord (u i)) :
    ∃ c : ℕ, ∀ i, u i ∈ LSpace (c • T.poleDivisor) := by
  classical
  let S := (Finset.univ : Finset (Fin n)) ×ˢ T.v.fiber F
  let g (p : Fin n × Place K F) := (-(p.2.ord (u p.1))).toNat
  let c := S.sup g
  refine ⟨c, fun i => mem_lSpace_iff_ord.mpr (.inr fun w => ?_)⟩
  rw [smul_apply, nsmul_eq_mul, T.poleDivisor_apply]
  by_cases h : w.restrict E = T.v
  · have mem : (i, w) ∈ S := Finset.mem_product.mpr ⟨Finset.mem_univ _, Place.mem_fiber.mpr h⟩
    have lower : (-(w.ord (u i))).toNat ≤ c := by
      change g (i, w) ≤ S.sup g
      exact Finset.le_sup (f := g) mem
    have mult : (1 : ℤ) ≤ w.ramificationIndex E := by
      exact_mod_cast w.ramificationIndex_pos (F := E)
    have le := mul_le_mul_of_nonneg_left mult (Int.natCast_nonneg c)
    rw [h, Finsupp.single_eq_same, mul_one]
    rw [mul_one] at le
    omega
  · rw [Finsupp.single_eq_of_ne h, mul_zero, mul_zero, neg_zero]
    exact hreg i w h

end TranscendenceTower

variable [FiniteDimensional E F] [Algebra.IsSeparable E F]

section PrincipalDivisors
variable [HasPrincipalDivisors K F]

/-- The integral-basis package built from a basis regular away from the tower place. -/
def IntegralBasisInLSpace.ofRegularOutside (T : TranscendenceTower K E F)
    (u : Fin (Module.finrank E F) → F) (hu_indep : LinearIndependent E u)
    (hreg : ∀ i, ∀ w : Place K F, w.restrict E ≠ T.v → 0 ≤ w.ord (u i)) :
    IntegralBasisInLSpace T :=
  let bounds := T.exists_forall_mem_lSpace_nsmul_poleDivisor u hreg
  ⟨bounds.choose, fun i => ⟨u i, bounds.choose_spec i⟩, hu_indep⟩

omit [FiniteDimensional E F] in
theorem hasIntegralBasisInLSpace_of_regularOutside (T : TranscendenceTower K E F)
    (h : HasIntegralBasisRegularOutside K E F T) :
    HasIntegralBasisInLSpace K E F T := by
  obtain ⟨u, hu⟩ := h
  exact ⟨IntegralBasisInLSpace.ofRegularOutside T (fun i => (u i).val) hu
    (fun i => (u i).property)⟩

/-- The pole-divisor data obtained from a transcendence tower and its integral basis. -/
def PoleDivisorPackage.ofTranscendenceTower (T : TranscendenceTower K E F)
    (IB : IntegralBasisInLSpace T) :
    PoleDivisorPackage K F := by
  refine ⟨⟨T.poleDivisor, T.poleDivisor_nonneg⟩, ⟨finrank E F, finrank_pos⟩,
    T.degree_poleDivisor_eq_finrank, ⟨T.xF, T.xF_mem_lSpace_poleDivisor⟩,
    IB.c, IB.sections, ?_⟩
  have independent := linearIndependent_smul (R := K) (S := E) (A := F) T.hx_indep IB.hu_indep
  simp only [Algebra.smul_def, map_pow] at independent
  exact independent

theorem hasPoleDivisorPackage_of_transcendenceTower
    (T : TranscendenceTower K E F) (IB : IntegralBasisInLSpace T) :
    HasPoleDivisorPackage K F :=
  Nonempty.intro (PoleDivisorPackage.ofTranscendenceTower T IB)

theorem hasPoleDivisorPackage_of_hasIntegralBasisInLSpace
    (T : TranscendenceTower K E F) (h : HasIntegralBasisInLSpace K E F T) :
    HasPoleDivisorPackage K F :=
  Nonempty.map (PoleDivisorPackage.ofTranscendenceTower T) h

theorem hasPoleDivisorPackage_of_hasIntegralBasisRegularOutside
    (T : TranscendenceTower K E F) (h : HasIntegralBasisRegularOutside K E F T) :
    HasPoleDivisorPackage K F :=
  Nonempty.map (PoleDivisorPackage.ofTranscendenceTower T)
    (hasIntegralBasisInLSpace_of_regularOutside T h)

end PrincipalDivisors

theorem indexOfSpecialtyFinite_of_transcendenceTower [IsCurveOver K F] [Nonempty (Place K F)]
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    (T : TranscendenceTower K E F) (IB : IntegralBasisInLSpace T) :
    IndexOfSpecialtyFinite K F :=
  indexOfSpecialtyFinite_of_hasPoleDivisorPackage (hasPoleDivisorPackage_of_transcendenceTower T IB)

theorem stichtenothGenusExists_of_transcendenceTower [IsCurveOver K F] [Nonempty (Place K F)]
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    (T : TranscendenceTower K E F) (IB : IntegralBasisInLSpace T) :
    StichtenothGenusExists K F :=
  stichtenothGenusExists_of_hasPoleDivisorPackage (hasPoleDivisorPackage_of_transcendenceTower T IB)

end AlgebraicCurve

end

noncomputable section

open Module

namespace AlgebraicCurve
open _root_.AlgebraicCurve

namespace Place
open _root_.AlgebraicCurve.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (w : Place K F)

theorem ord_nonneg_of_isIntegral {f : F} (hf : IsIntegral w.toValuationSubring f) :
    0 ≤ w.ord f :=
  w.ord_nonneg_of_mem (w.mem_toValuationSubring_of_isIntegral hf)

theorem ord_nonneg_of_isIntegral_of_algebraMap_mem {A : Type*} [CommRing A] [Algebra A F]
    (hA : ∀ a : A, algebraMap A F a ∈ w.toValuationSubring)
    {f : F} (hf : IsIntegral A f) : 0 ≤ w.ord f := by
  let i := (algebraMap A F).codRestrict w.toValuationSubring.toSubring hA
  apply ord_nonneg_of_isIntegral w
  exact IsIntegral.map_of_comp_eq i (RingHom.id F) (by ext a; rfl) hf

end Place

section Headline

variable {K E F : Type*} [Field K] [Field E] [Field F]
  [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F]
variable [FiniteDimensional E F] [Algebra.IsSeparable E F] [HasPrincipalDivisors K F]

omit [FiniteDimensional E F] [Algebra.IsSeparable E F] in
theorem linearIndependent_reindex_basis {s : Finset F} (b : Basis s E F) :
    LinearIndependent E (fun i : Fin (Module.finrank E F) =>
      b ((Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm).symm i)) :=
  b.linearIndependent.comp _ (fun _ _ eq => Equiv.injective _ eq)

omit [HasPrincipalDivisors K F] in
theorem hasIntegralBasisRegularOutside_of_isFractionRing
    {A : Type*} [CommRing A] [IsDomain A] [Algebra A E] [IsFractionRing A E]
    [Algebra A F] [IsScalarTower A E F]
    (T : TranscendenceTower K E F) (hA : T.RegularOutside A) :
    HasIntegralBasisRegularOutside K E F T := by
  have : IsFractionRing (integralClosure A F) F :=
    integralClosure.isFractionRing_of_finite_extension E F
  obtain ⟨n, b, integral⟩ :=
    Stacks.Trace.exists_basis_mem_range_algebraMap (integralClosure A F) E F
  have size : finrank E F = n := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  subst n
  refine ⟨fun i => ⟨b i, fun w hw => ?_⟩, b.linearIndependent⟩
  obtain ⟨x, hx⟩ := integral i
  rw [← hx]
  refine Place.ord_nonneg_of_isIntegral_of_algebraMap_mem w (A := A) ?_ x.property
  intro a
  rw [IsScalarTower.algebraMap_apply A E F, ← w.mem_restrict_iff]
  exact hA _ hw a

omit [HasPrincipalDivisors K F] in
theorem hasIntegralBasisRegularOutside_of_hasRegularFractionSubring
    (T : TranscendenceTower K E F) (h : HasRegularFractionSubring K E F T) :
    HasIntegralBasisRegularOutside K E F T := by
  rcases h with ⟨A, frac, regular⟩
  apply hasIntegralBasisRegularOutside_of_isFractionRing (A := A) T
  exact regular

theorem hasPoleDivisorPackage_of_isFractionRing
    {A : Type*} [CommRing A] [IsDomain A] [Algebra A E] [IsFractionRing A E]
    [Algebra A F] [IsScalarTower A E F]
    (T : TranscendenceTower K E F) (hA : T.RegularOutside A) :
    HasPoleDivisorPackage K F :=
  hasPoleDivisorPackage_of_hasIntegralBasisInLSpace T
    (hasIntegralBasisInLSpace_of_regularOutside T
      (hasIntegralBasisRegularOutside_of_isFractionRing T hA))

omit [HasPrincipalDivisors K F] in
theorem stichtenothGenusExists_of_isFractionRing [IsCurveOver K F] [Nonempty (Place K F)]
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    {A : Type*} [CommRing A] [IsDomain A] [Algebra A E] [IsFractionRing A E]
    [Algebra A F] [IsScalarTower A E F]
    (T : TranscendenceTower K E F) (hA : T.RegularOutside A) :
    StichtenothGenusExists K F :=
  (hasPoleDivisorPackage_of_isFractionRing T hA) |> stichtenothGenusExists_of_hasPoleDivisorPackage

theorem hasPoleDivisorPackage_of_hasRegularFractionSubring
    (T : TranscendenceTower K E F) (h : HasRegularFractionSubring K E F T) :
    HasPoleDivisorPackage K F :=
  (hasIntegralBasisRegularOutside_of_hasRegularFractionSubring T h) |>
    hasPoleDivisorPackage_of_hasIntegralBasisRegularOutside T

omit [HasPrincipalDivisors K F] in
theorem stichtenothGenusExists_of_hasRegularFractionSubring [IsCurveOver K F]
    [Nonempty (Place K F)] [FiniteDimensional K (LSpace (0 : Divisor K F))]
    (T : TranscendenceTower K E F) (h : HasRegularFractionSubring K E F T) :
    StichtenothGenusExists K F :=
  (hasPoleDivisorPackage_of_hasRegularFractionSubring T h) |>
    stichtenothGenusExists_of_hasPoleDivisorPackage

omit [FiniteDimensional E F] [Algebra.IsSeparable E F] [HasPrincipalDivisors K F] in
theorem hasRegularFractionSubring_of_adjoin_x_isFractionRing
    (T : TranscendenceTower K E F)
    (hfrac : IsFractionRing (Algebra.adjoin K {T.x}) E) :
    HasRegularFractionSubring K E F T := by
  refine ⟨_, hfrac, fun v hv a => ?_⟩
  apply v.mem_toValuationSubring_of_isIntegral_adjoin
    (v.mem_toValuationSubring_of_ord_nonneg (T.hxreg v hv))
  exact isIntegral_algebraMap (A := E) (x := a)

omit [HasPrincipalDivisors K F] in
theorem hasIntegralBasisRegularOutside_of_adjoin_x_isFractionRing
    (T : TranscendenceTower K E F)
    (hfrac : IsFractionRing (Algebra.adjoin K {T.x}) E) :
    HasIntegralBasisRegularOutside K E F T :=
  (hasRegularFractionSubring_of_adjoin_x_isFractionRing T hfrac) |>
    hasIntegralBasisRegularOutside_of_hasRegularFractionSubring T

omit [HasPrincipalDivisors K F] in
theorem stichtenothGenusExists_of_adjoin_x_isFractionRing [IsCurveOver K F]
    [Nonempty (Place K F)] [FiniteDimensional K (LSpace (0 : Divisor K F))]
    (T : TranscendenceTower K E F)
    (hfrac : IsFractionRing (Algebra.adjoin K {T.x}) E) :
    StichtenothGenusExists K F :=
  stichtenothGenusExists_of_hasPoleDivisorPackage
    (hasPoleDivisorPackage_of_hasIntegralBasisRegularOutside T
      (hasIntegralBasisRegularOutside_of_adjoin_x_isFractionRing T hfrac))

end Headline

end AlgebraicCurve

end

noncomputable section

open Module Polynomial

namespace AlgebraicCurve
open _root_.AlgebraicCurve

namespace RationalFunctionField
open _root_.AlgebraicCurve.RationalFunctionField

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]

variable (F : Type*) [Field F] [Algebra K F] [Algebra (RatFunc K) F]
  [IsScalarTower K (RatFunc K) F]

/-- The rational-function-field tower with the standard variable and the place at infinity. -/
def transcendenceTower : TranscendenceTower K (RatFunc K) F :=
  ⟨⟨placeInfty K, deg_placeInfty K⟩, ⟨RatFunc.X, by
    refine mem_lSpace_iff_ord.mpr (.inr fun v => ?_)
    by_cases h : placeInfty K = v
    · subst v
      rw [Finsupp.single_eq_same, ord_placeInfty_X]
    · erw [Finsupp.single_eq_of_ne (Ne.symm h), neg_zero]
      exact ord_X_nonneg_of_ne_placeInfty K (Ne.symm h)⟩, ord_placeInfty_X K⟩

omit [DecidableEq (RatFunc K)] in
theorem algebraMap_polynomial_mem_adjoin_X (q : K[X]) :
    algebraMap K[X] (RatFunc K) q ∈ Algebra.adjoin K {(RatFunc.X : RatFunc K)} := by
  apply (Algebra.adjoin_singleton_eq_range_aeval K (RatFunc.X : RatFunc K)).ge
  exact ⟨q, RatFunc.aeval_X_left_eq_algebraMap q⟩

omit [DecidableEq (RatFunc K)] in
theorem isFractionRing_adjoin_X :
    IsFractionRing (Algebra.adjoin K {(RatFunc.X : RatFunc K)}) (RatFunc K) := by
  let incl (p : K[X]) : Algebra.adjoin K {(RatFunc.X : RatFunc K)} :=
    ⟨_, algebraMap_polynomial_mem_adjoin_X K p⟩
  apply IsFractionRing.of_field
  intro z
  obtain ⟨p, q, _, eq⟩ := IsFractionRing.div_surjective (A := K[X]) z
  exact ⟨incl p, incl q, eq.symm⟩

theorem hasRegularFractionSubring :
    HasRegularFractionSubring K (RatFunc K) F (transcendenceTower K F) :=
  (isFractionRing_adjoin_X K) |>
    hasRegularFractionSubring_of_adjoin_x_isFractionRing (transcendenceTower K F)

variable [FiniteDimensional (RatFunc K) F] [Algebra.IsSeparable (RatFunc K) F]

theorem hasIntegralBasisRegularOutside :
    HasIntegralBasisRegularOutside K (RatFunc K) F (transcendenceTower K F) := by
  let : Algebra K[X] F := ((algebraMap (RatFunc K) F).comp
    (algebraMap K[X] (RatFunc K))).toAlgebra
  have : IsScalarTower K[X] (RatFunc K) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply hasIntegralBasisRegularOutside_of_isFractionRing (A := K[X])
  exact fun _ away => algebraMap_polynomial_mem_of_ne_placeInfty K away

variable [HasPrincipalDivisors K F]

omit [DecidableEq (RatFunc K)] in
theorem hasPoleDivisorPackage_of_ratFunc_tower :
    HasPoleDivisorPackage K F := open scoped Classical in
  hasPoleDivisorPackage_of_hasIntegralBasisRegularOutside
    (transcendenceTower K F) (hasIntegralBasisRegularOutside K F)

variable [IsCurveOver K F] [Nonempty (Place K F)]
  [FiniteDimensional K (LSpace (0 : Divisor K F))]

omit [HasPrincipalDivisors K F] in
omit [DecidableEq (RatFunc K)] in
theorem stichtenothGenusExists_of_finite_separable_ratFunc :
    StichtenothGenusExists K F := open scoped Classical in
  stichtenothGenusExists_of_hasPoleDivisorPackage (hasPoleDivisorPackage_of_ratFunc_tower K F)

end RationalFunctionField
end AlgebraicCurve

end

open _root_.AlgebraicCurve

theorem _root_.AlgebraicCurve.RationalFunctionField.stichtenothGenusExists_of_ratFunc_tower (K :
  Type*) [Field K] (F : Type*) [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K
  (RatFunc K) F] [FiniteDimensional (RatFunc K) F] [Algebra.IsSeparable (RatFunc K) F]
  [IsCurveOver K F] [Nonempty (Place K F)] [FiniteDimensional K (LSpace (0 : Divisor K F))] :
    StichtenothGenusExists K F := by
  exact AlgebraicCurve.stichtenothGenusExists_of_hasPoleDivisorPackage
    (AlgebraicCurve.RationalFunctionField.hasPoleDivisorPackage_of_ratFunc_tower K F)

end AlgebraicCurves.Places.Rational.Proofs.RationalFieldStichtenothRatFunc
