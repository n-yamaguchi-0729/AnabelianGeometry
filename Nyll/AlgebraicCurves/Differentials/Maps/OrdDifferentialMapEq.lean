/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Local.Uniformizer
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardDegree
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDeg
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
import Mathlib.Tactic.LinearCombination

/-! # Tame pullback and the relative canonical divisor

Multiply the derivative of a base parameter by the parameter upstairs.
The result is a power of the latter times a unit. After computing the
local order, take the difference of the two actual canonical divisors.
Its support and degree give the two global assertions.
-/

public section

namespace AlgebraicCurve

open KaehlerDifferential

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

/-- A coefficient of order zero remains a unit after a perturbation
divisible by the local parameter. -/
private theorem perturb (v : Place K F) {a b : F} (na : a ≠ 0) (ha : v.ord a = 0)
    (hb : 0 ≤ v.ord b) :
    a + v.uniformizer * b ≠ 0 ∧ v.ord (a + v.uniformizer * b) = 0 := by
  rcases eq_or_ne b 0 with rfl | nb
  · rw [mul_zero, add_zero]
    exact ⟨na, ha⟩
  have ne := mul_ne_zero v.uniformizer_ne_zero nb
  have lt : v.ord a < v.ord (v.uniformizer * b) := by
    rw [ha, v.ord_mul v.uniformizer_ne_zero nb, v.ord_uniformizer]
    omega
  refine ⟨fun h => lt.ne ?_, (v.ord_add_eq_of_lt na ne lt).trans ha⟩
  rw [eq_neg_of_add_eq_zero_left h, v.ord_neg]

/-- The formula needs regularity only for the unit part of the given
function. It applies in arbitrary characteristic when n is invertible. -/
theorem Place.tame_derivative (v : Place K F) [v.DCoordGenerates] [Nontrivial Ω[F⁄K]]
    (regular : ∀ u : F, u ≠ 0 → v.ord u = 0 →
      v.differentialCoeff (D K F u) = 0 ∨ 0 ≤ v.ord (v.differentialCoeff (D K F u)))
    {f : F} {n : ℕ} (nf : f ≠ 0) (degree : v.ord f = n) (tame : (n : F) ≠ 0) :
    v.differentialCoeff (D K F f) ≠ 0 ∧ v.ordDifferential (D K F f) = (n : ℤ) - 1 := by
  let t := v.uniformizer
  let u := f / t ^ n
  let δ := v.parameterEquiv.symm.toLinearMap.compDer (D K F)
  have dt : δ t = 1 := v.differentialCoeff_dCoord
  have nt : t ≠ 0 := v.uniformizer_ne_zero
  have nu : u ≠ 0 := div_ne_zero nf (pow_ne_zero n nt)
  have factor : u * t ^ n = f := div_mul_cancel₀ _ (pow_ne_zero n nt)
  have order : v.ord (t ^ n) = n := by
    rw [← zpow_natCast, v.ord_zpow, show v.ord t = 1 from v.ord_uniformizer, mul_one]
  have unit : v.ord u = 0 := by
    have eq := congrArg v.ord factor
    rw [v.ord_mul nu (pow_ne_zero n nt), order, degree] at eq
    omega
  have integral : 0 ≤ v.ord (δ u) := by
    rcases regular u nu unit with zero | bound
    · change δ u = 0 at zero
      rw [zero, v.ord_zero]
    · exact bound
  obtain ⟨nz, hz⟩ := perturb v (mul_ne_zero nu tame)
    (by rw [v.ord_mul nu tame, unit, v.ord_natCast, add_zero]) integral
  have identity : t * δ f = t ^ n * (u * n + t * δ u) := by
    have pos : 0 < n := Nat.pos_of_ne_zero fun h => tame (by rw [h, Nat.cast_zero])
    have lower : t * t ^ (n - 1) = t ^ n := by rw [← pow_succ', Nat.sub_add_cancel pos]
    rw [← factor, δ.leibniz, δ.leibniz_pow, dt]
    simp only [smul_eq_mul, mul_one, nsmul_eq_mul]
    linear_combination u * (n : F) * lower
  have product : t * δ f ≠ 0 :=
    (identity.symm ▸ mul_ne_zero (pow_ne_zero n nt) nz)
  have nd := right_ne_zero_of_mul product
  refine ⟨nd, ?_⟩
  change v.ord (δ f) = _
  have eq := congrArg v.ord identity
  rw [v.ord_mul nt nd, v.ord_mul (pow_ne_zero n nt) nz, order, hz,
    show v.ord t = 1 from v.ord_uniformizer] at eq
  omega

theorem canonicalDivisorOf_smul_sub_isPrincipal
    [HasCanonicalDivisor (K := K) (F := F)]
    [∀ v : Place K F, v.DCoordGenerates] [Nontrivial Ω[F⁄K]]
    {c : F} (hc : c ≠ 0) {ω : Ω[F⁄K]} (hω : ω ≠ 0) :
    (canonicalDivisorOf (K := K) (show c • ω ≠ 0 from smul_ne_zero hc hω)
      - canonicalDivisorOf (K := K) hω).IsPrincipal := by
  refine ⟨c, hc, fun v => ?_⟩
  rw [sub_apply, canonicalDivisorOf_apply, canonicalDivisorOf_apply,
    v.ordDifferential_smul hc (v.differentialCoeff_ne_zero hω), add_sub_cancel_right]

theorem canonical_variation [IsCurveOver K F] [∀ v : Place K F, v.DCoordGenerates]
    [HasCanonicalDivisor (K := K) (F := F)]
    {ω η : Ω[F⁄K]} (hω : ω ≠ 0) (hη : η ≠ 0) :
    (canonicalDivisorOf hη - canonicalDivisorOf hω).IsPrincipal := by
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one IsCurveOver.finrank_kaehler hω η
  have nc : c ≠ 0 := fun h => hη (hc.symm.trans (by rw [h, zero_smul]))
  subst η
  exact canonicalDivisorOf_smul_sub_isPrincipal nc hω

variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F']

/-- The order contribution of the local Jacobian also works for a
wild branch provided the pullback of the parameter differential is nonzero. -/
theorem map_with_jacobian (w : Place K F') [(w.restrict F).DCoordGenerates] [w.DCoordGenerates]
    [Nontrivial Ω[F'⁄K]] (nd : w.differentialCoeff (w.restrictDCoord F) ≠ 0)
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) :
    KaehlerDifferential.map K K F F' ω ≠ 0 ∧
      w.ordDifferential (KaehlerDifferential.map K K F F' ω) =
        w.ramificationIndex F * (w.restrict F).ordDifferential ω +
          w.ordDifferential (w.restrictDCoord F) := by
  let v := w.restrict F
  have image : KaehlerDifferential.map K K F F' ω =
      algebraMap F F' (v.differentialCoeff ω) • w.restrictDCoord F := by
    have eq := congrArg (KaehlerDifferential.map K K F F') (v.differentialCoeff_smul_dCoord ω)
    rw [LinearMap.map_smul, algebra_compatible_smul F' (v.differentialCoeff ω)] at eq
    rw [← w.map_dCoord_restrict F]
    exact eq.symm
  have scalar := (map_ne_zero_iff (algebraMap F F') (algebraMap F F').injective).mpr
    (v.differentialCoeff_ne_zero hω)
  rw [image, w.ordDifferential_smul scalar nd, w.ord_restrict (F := F)]
  exact ⟨smul_ne_zero scalar (fun h => nd (by rw [h, w.differentialCoeff_zero])), rfl⟩

/-- One branch suffices to detect nonvanishing. -/
theorem tame_map_data (w : Place K F') [(w.restrict F).DCoordGenerates] [w.DCoordGenerates]
    [Nontrivial Ω[F'⁄K]]
    (regular : ∀ u : F', u ≠ 0 → w.ord u = 0 →
      w.differentialCoeff (D K F' u) = 0 ∨ 0 ≤ w.ord (w.differentialCoeff (D K F' u)))
    (tame : (w.ramificationIndex F : F') ≠ 0)
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) :
    KaehlerDifferential.map K K F F' ω ≠ 0 ∧
      w.ordDifferential (KaehlerDifferential.map K K F F' ω) =
        w.ramificationIndex F * (w.restrict F).ordDifferential ω +
          ((w.ramificationIndex F : ℤ) - 1) := by
  let v := w.restrict F
  let f := algebraMap F F' v.uniformizer
  have order : w.ord f = w.ramificationIndex F := by
    rw [show f = algebraMap F F' v.uniformizer from rfl, w.ord_restrict, v.ord_uniformizer, mul_one]
  have nf : f ≠ 0 := (map_ne_zero_iff (algebraMap F F') (algebraMap F F').injective).mpr
    v.uniformizer_ne_zero
  obtain ⟨nd, value⟩ := w.tame_derivative regular nf order tame
  have result := map_with_jacobian (F := F) w nd hω
  refine ⟨result.1, result.2.trans ?_⟩
  exact congrArg (fun z => (w.ramificationIndex F : ℤ) * v.ordDifferential ω + z) value

theorem ordDifferential_map_eq {K : Type*} {F : Type*} {F' : Type*} [Field K]
  [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [Algebra.IsIntegral F F']
    [IsCurveOver K F] [∀ v : Place K F, v.DCoordGenerates] [IsCurveOver K F'] [∀ w : Place K F',
      w.DCoordGenerates]
    (hreg : ∀ (w : Place K F') (u : F'), u ≠ 0 → w.ord u = 0 →
      w.differentialCoeff (KaehlerDifferential.D K F' u) = 0
        ∨ 0 ≤ w.ord (w.differentialCoeff (KaehlerDifferential.D K F' u)))
    (htame : ∀ w : Place K F', ((w.ramificationIndex F : ℕ) : F') ≠ 0)
    {ω₀ : Ω[F⁄K]} (hω₀ : ω₀ ≠ 0) (w : Place K F') :
    w.ordDifferential (KaehlerDifferential.map K K F F' ω₀)
      = (w.ramificationIndex F : ℤ) * (w.restrict F).ordDifferential ω₀
          + ((w.ramificationIndex F : ℤ) - 1) :=
  (tame_map_data w (hreg w) (htame w) hω₀).2

/-- Principal changes on both curves induce a principal change of
the relative divisor, independently of the origin of the divisors. -/
theorem relative_change_principal [HasPrincipalDivisors K F']
    {A B : Divisor K F} {A' B' : Divisor K F'}
    (base : (A - B).IsPrincipal) (cover : (A' - B').IsPrincipal) :
    (A' - Divisor.pullback F' A - (B' - Divisor.pullback F' B)).IsPrincipal := by
  have h : (A' - B' - Divisor.pullback F' (A - B)).IsPrincipal :=
    Divisor.principal.sub_mem cover (Divisor.isPrincipal_pullback base)
  rw [map_sub] at h
  convert h using 1
  abel

/-- The degree relation requires only a decomposition up to linear equivalence.
The correction divisor can be arbitrary, including in the wild case. -/
theorem degree_of_relative_correction [HasPrincipalDivisors K F'] [FundamentalIdentity K F F']
    {A : Divisor K F} {B R : Divisor K F'}
    (principal : (B - Divisor.pullback F' A - R).IsPrincipal) :
    Divisor.degree B = (Module.finrank F F' : ℤ) * Divisor.degree A + Divisor.degree R := by
  have eq := Divisor.degree_eq_zero_of_isPrincipal principal
  rw [map_sub, map_sub, Divisor.degree_pullback, sub_eq_zero] at eq
  exact (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)

omit [Algebra K F] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] in
/-- Restricting the degree calculation to any finite set containing every
ramified place gives the same value. -/
theorem degree_of_tame_orders {R : Divisor K F'}
    (coeff : ∀ w : Place K F', R w = (w.ramificationIndex F : ℤ) - 1)
    {S : Finset (Place K F')} (outside : ∀ w : Place K F', w ∉ S → w.ramificationIndex F = 1) :
    Divisor.degree R = ∑ w ∈ S, ((w.ramificationIndex F : ℤ) - 1) * (w.deg : ℤ) := by
  have sub : R.support ⊆ S := by
    intro w hw
    by_contra absent
    exact Finsupp.mem_support_iff.mp hw (by rw [coeff, outside w absent, Nat.cast_one, sub_self])
  simp only [← coeff]
  rw [Divisor.degree_sum]
  exact Finset.sum_subset sub (fun w _ hw => by rw [Finsupp.notMem_support_iff.mp hw, zero_mul])

section Global

variable [IsCurveOver K F] [∀ v : Place K F, v.DCoordGenerates]
  [IsCurveOver K F'] [∀ w : Place K F', w.DCoordGenerates]
  [HasCanonicalDivisor (K := K) (F := F)] [HasCanonicalDivisor (K := K) (F := F')]

/-- Changing either rational trivialization changes the relative divisor
by a principal divisor. -/
theorem relative_canonical_variation {ω η : Ω[F⁄K]} {ω' η' : Ω[F'⁄K]}
    (hω : ω ≠ 0) (hη : η ≠ 0) (hω' : ω' ≠ 0) (hη' : η' ≠ 0) :
    (canonicalDivisorOf hη' - Divisor.pullback F' (canonicalDivisorOf hη) -
      (canonicalDivisorOf hω' - Divisor.pullback F' (canonicalDivisorOf hω))).IsPrincipal := by
  exact relative_change_principal (canonical_variation hω hη) (canonical_variation hω' hη')

theorem relative_canonical_order
    (hreg : ∀ (w : Place K F') (u : F'), u ≠ 0 → w.ord u = 0 →
      w.differentialCoeff (D K F' u) = 0 ∨ 0 ≤ w.ord (w.differentialCoeff (D K F' u)))
    (htame : ∀ w : Place K F', (w.ramificationIndex F : F') ≠ 0)
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) (hω' : KaehlerDifferential.map K K F F' ω ≠ 0)
    (w : Place K F') :
    (canonicalDivisorOf hω' - Divisor.pullback F' (canonicalDivisorOf hω)) w =
      (w.ramificationIndex F : ℤ) - 1 := by
  rw [sub_apply, Divisor.pullback_apply, canonicalDivisorOf_apply,
    canonicalDivisorOf_apply, ordDifferential_map_eq hreg htame hω, add_sub_cancel_left]

theorem degree_canonicalDivisorOf_map
    [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (hreg : ∀ (w : Place K F') (u : F'), u ≠ 0 → w.ord u = 0 →
      w.differentialCoeff (KaehlerDifferential.D K F' u) = 0
        ∨ 0 ≤ w.ord (w.differentialCoeff (KaehlerDifferential.D K F' u)))
    (htame : ∀ w : Place K F', ((w.ramificationIndex F : ℕ) : F') ≠ 0)
    {ω₀ : Ω[F⁄K]} (hω₀ : ω₀ ≠ 0) (hω₀' : KaehlerDifferential.map K K F F' ω₀ ≠ 0) :
    Divisor.degree (canonicalDivisorOf (K := K) hω₀')
      = (Module.finrank F F' : ℤ) * Divisor.degree (canonicalDivisorOf (K := K) hω₀)
        + ∑ᶠ w : Place K F', ((w.ramificationIndex F : ℤ) - 1) * (w.deg : ℤ) := by
  let R := canonicalDivisorOf hω₀' - Divisor.pullback F' (canonicalDivisorOf hω₀)
  have coeff (w : Place K F') : R w = (w.ramificationIndex F : ℤ) - 1 :=
    relative_canonical_order hreg htame hω₀ hω₀' w
  have total : Divisor.degree R = ∑ᶠ w : Place K F', R w * (w.deg : ℤ) := by
    rw [Divisor.degree_sum]
    symm
    apply finsum_eq_sum_of_support_subset
    intro w hw
    exact Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hw)
  simp only [coeff] at total
  rw [← total]
  have : SumRamificationInertia K F F' := ⟨fun v => v.sum_ramificationIndex_mul_inertiaDeg⟩
  apply degree_of_relative_correction
  change (R - R).IsPrincipal
  rw [sub_self]
  exact Divisor.mem_principal.mp Divisor.principal.zero_mem

end Global

theorem exists_finset_forall_not_mem_ramificationIndex_eq_one
    {K : Type*} {F : Type*} {F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F']
    [IsCurveOver K F] [∀ v : Place K F, v.DCoordGenerates] [IsCurveOver K F'] [∀ w : Place K F',
      w.DCoordGenerates]
    [HasCanonicalDivisor (K := K) (F := F)] [HasCanonicalDivisor (K := K) (F := F')]
    [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (hreg : ∀ (w : Place K F') (u : F'), u ≠ 0 → w.ord u = 0 →
      w.differentialCoeff (KaehlerDifferential.D K F' u) = 0
        ∨ 0 ≤ w.ord (w.differentialCoeff (KaehlerDifferential.D K F' u)))
    (htame : ∀ w : Place K F', ((w.ramificationIndex F : ℕ) : F') ≠ 0)
    {ω₀ : Ω[F⁄K]} (hω₀ : ω₀ ≠ 0) (hω₀' : KaehlerDifferential.map K K F F' ω₀ ≠ 0) :
    ∃ S : Finset (Place K F'), ∀ w : Place K F', w ∉ S → w.ramificationIndex F = 1 := by
  let R := canonicalDivisorOf hω₀' - Divisor.pullback F' (canonicalDivisorOf hω₀)
  refine ⟨R.support, fun w outside => ?_⟩
  have zero : (w.ramificationIndex F : ℤ) - 1 = 0 :=
    (relative_canonical_order hreg htame hω₀ hω₀' w).symm.trans
      (Finsupp.notMem_support_iff.mp outside)
  exact_mod_cast sub_eq_zero.mp zero

end AlgebraicCurve
