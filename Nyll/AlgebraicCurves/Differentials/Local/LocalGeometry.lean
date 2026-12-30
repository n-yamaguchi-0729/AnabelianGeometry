/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.EqValuationSubringAtPrime

public import Mathlib.RingTheory.DedekindDomain.Different
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerRankOneTranscendental

import StacksFrontier.RingTheory.Kaehler.UniformizerSpan
import Nyll.AlgebraicCurves.Places.Orders.IsIntegralAdjoinOrdEqOneOrdEqZero
import Nyll.AlgebraicCurves.Places.Taylor.DerivationCoefficients
import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
import Nyll.AlgebraicCurves.Divisors.Degree.FiniteTypePoleBound

/-! # Differentials on the normalization of an affine line

At a place choose its own parameter as separating coordinate. The affine
normalization supplies generators and unit denominators, so Stacks' local
differential theorem applies. For finite support fix a single separating
coordinate instead. Outside the poles of the generators and their derivatives
the normalized derivation preserves every local ring on the chart.
-/

public section

namespace AlgebraicCurve

open KaehlerDifferential IsLocalRing
open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

section Chart

open AlgebraicCurves.Places.Proofs
open Place_exists_isIntegral_adjoin_and_ord_eq_one_and_forall_ord_eq_zero
open AlgebraicCurve.Place.MovingLemma

private theorem affineNormalization (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L]
    (x : L) [FiniteDimensional K⟮x⟯ L] [Algebra.IsSeparable K⟮x⟯ L] :
    ∃ A : Subalgebra K L, Algebra.FiniteType K A ∧ IsDedekindDomain A ∧ IsFractionRing A L ∧
      ∀ v : Place K L, x ∈ v.toValuationSubring → ∀ a : A, (a : L) ∈ v.toValuationSubring := by
  let B := Algebra.adjoin K ({x} : Set L)
  let R := holRing K x
  have : Module.Finite B R := IsIntegralClosure.finite B K⟮x⟯ L R
  have : IsScalarTower K B R := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have ft : Algebra.FiniteType K R :=
    (Algebra.FiniteType.adjoin_of_finite (R := K) (Set.finite_singleton x)).trans
      (inferInstanceAs (Algebra.FiniteType B R))
  exact ⟨R.restrictScalars K, ft, instIsDedekindDomainHolRing x, instIsFractionRingHolRing x,
    fun v hx => forall_mem_of_mem x v hx⟩

variable (A : Subalgebra K F) [IsDedekindDomain A] [IsFractionRing A F]
  (v : Place K F) (regular : ∀ a : A, (a : F) ∈ v.toValuationSubring)

include regular in
/-- Denominators outside the centre are units in the actual valuation ring. -/
private theorem fractionAt (z : v.toValuationSubring) :
    ∃ a b : A, IsUnit (⟨(b : F), regular b⟩ : v.toValuationSubring) ∧
      (z : F) * (b : F) = (a : F) := by
  let p := Place.centerHeightOneSpectrum A v regular
  have mem : (z : F) ∈ p.valuationSubringAtPrime F := by
    rw [← v.toValuationSubring_eq_of_forall_mem (R := A) regular]
    exact z.property
  obtain ⟨a, b, hb, eq⟩ := (p.mem_valuationSubringAtPrime_iff (z : F)).mp mem
  refine ⟨a, b, ?_, eq⟩
  by_contra notUnit
  exact hb ((mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr notUnit))

include regular in
private theorem finiteTypeAt [Algebra.FiniteType K A] :
    Algebra.EssFiniteType K v.toValuationSubring := by
  classical
  let i : A →ₐ[K] v.toValuationSubring :=
    { toRingHom := v.chartHom (R := A) regular
      commutes' := fun _ => Subtype.ext rfl }
  obtain ⟨s, gen⟩ := Algebra.FiniteType.out (R := K) (A := A)
  have mem (a : A) : i a ∈ Algebra.adjoin K
    ((s.image i : Finset v.toValuationSubring) : Set _) := by
    rw [Finset.coe_image, Algebra.adjoin_image, gen]
    exact ⟨a, by trivial, rfl⟩
  apply (Algebra.essFiniteType_iff K v.toValuationSubring).mpr
  refine ⟨s.image i, fun z => ?_⟩
  obtain ⟨a, b, hb, eq⟩ := fractionAt A v regular z
  have e : z * i b = i a := Subtype.ext eq
  exact ⟨i b, mem b, hb, e.symm ▸ mem a⟩

include regular in
/-- An integral derivative on affine generators extends through the centre. -/
private theorem stableAt (s : Finset A) (gen : Algebra.adjoin K (s : Set A) = ⊤)
    (δ : Derivation K F F) (hs : ∀ a ∈ s, δ (a : F) ∈ v.toValuationSubring)
    (z : v.toValuationSubring) : δ (z : F) ∈ v.toValuationSubring := by
  have preserves (a : A) : δ (a : F) ∈ v.toValuationSubring := by
    have ha : a ∈ Algebra.adjoin K (s : Set A) := by rw [gen]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem a h => exact hs a h
    | algebraMap c =>
      change δ (algebraMap K F c) ∈ _
      rw [Derivation.map_algebraMap]
      exact zero_mem _
    | add a b _ _ ha hb =>
      change δ ((a : F) + (b : F)) ∈ _
      rw [map_add]
      exact add_mem ha hb
    | mul a b _ _ ha hb =>
      change δ ((a : F) * (b : F)) ∈ _
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem (regular a) hb) (mul_mem (regular b) ha)
  obtain ⟨a, b, unit, eq⟩ := fractionAt A v regular z
  have nz : (b : F) ≠ 0 := (unit.map v.toValuationSubring.subtype).ne_zero
  have numerator : (b : F) * δ (z : F) ∈ v.toValuationSubring := by
    have h := preserves a
    rw [← eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
    have diff := sub_mem h (mul_mem z.property (preserves b))
    rwa [add_sub_cancel_left] at diff
  have inverse : (b : F)⁻¹ ∈ v.toValuationSubring :=
    Submonoid.inv_mem_of_isUnit (S := v.toValuationSubring) unit
  have result := mul_mem inverse numerator
  rwa [inv_mul_cancel_left₀ nz] at result

end Chart

variable [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F]

theorem Place.essFiniteType_of_isCurveOver (v : Place K F) :
    Algebra.EssFiniteType K v.toValuationSubring := by
  obtain ⟨t, _, finite, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  have : Algebra.IsAlgebraic K⟮t⟯ F := Algebra.IsAlgebraic.of_finite _ _
  have : FiniteDimensional K⟮v.uniformizer⟯ F :=
    finiteDimensional_adjoin_of_transcendental t
      (v.transcendental_of_ord_ne_zero (v.ord_uniformizer.trans_ne one_ne_zero))
  have : Algebra.IsSeparable K⟮v.uniformizer⟯ F :=
    v.isSeparable_adjoin_of_ord_eq_one t v.ord_uniformizer
  obtain ⟨A, ft, ded, frac, reg⟩ := affineNormalization K v.uniformizer
  exact finiteTypeAt A v (reg v v.uniformizerSubring.property)

omit [Algebra.EssFiniteType K F] in
private theorem residueUnramified (v : Place K F) :
    Algebra.FormallyUnramified K v.ResidueField := by
  have : FiniteDimensional K v.ResidueField := IsCurveOver.finite_residueField v
  have : Algebra.IsSeparable K v.ResidueField := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact Algebra.FormallyUnramified.of_isSeparable _ _

omit [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F] in
private theorem parameterIdeal (v : Place K F) (u : v.toValuationSubring)
    (order : v.ord (u : F) = 1) : maximalIdeal v.toValuationSubring = Ideal.span {u} := by
  have nz : (u : F) ≠ 0 := fun e => zero_ne_one (v.ord_zero.symm.trans
    ((congrArg v.ord e).symm.trans order))
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr
    ((v.mem_maximalIdeal_iff_ord_pos nz u.property).mpr (zero_lt_one.trans_eq order.symm)))
  intro x hx
  by_cases zero : (x : F) = 0
  · rw [show x = 0 from Subtype.ext zero]
    exact zero_mem _
  have pos := (v.mem_maximalIdeal_iff_ord_pos zero x.property).mp hx
  have regular : (u : F)⁻¹ * (x : F) ∈ v.toValuationSubring := by
    rw [v.integral_iff_order, v.ord_mul (inv_ne_zero nz) zero, v.ord_inv, order]
    omega
  exact Ideal.mem_span_singleton.mpr ⟨⟨_, regular⟩,
    Subtype.ext (mul_inv_cancel_left₀ nz (x : F)).symm⟩

theorem exists_mem_D_eq_smul_D_of_isCurveOver (v : Place K F) {π : F} (hπ : v.ord π = 1)
    {x : F} (hx : x ∈ v.toValuationSubring) :
    ∃ c ∈ v.toValuationSubring, D K F x = c • D K F π := by
  have : Algebra.EssFiniteType K v.toValuationSubring := v.essFiniteType_of_isCurveOver
  have : Module.Finite v.toValuationSubring Ω[v.toValuationSubring⁄K] :=
    KaehlerDifferential.finite _ _
  have : Algebra.FormallyUnramified K v.ResidueField := residueUnramified v
  let u : v.toValuationSubring := ⟨π, v.integral_iff_order.mpr (zero_le_one.trans_eq hπ.symm)⟩
  obtain ⟨a, eq⟩ := exists_D_eq_smul_D_of_maximalIdeal_eq_span K v.toValuationSubring F
    v.toValuationSubring.subtype v.coe_algebraMap u (parameterIdeal v u hπ) ⟨x, hx⟩
  exact ⟨a, a.property, eq⟩

theorem Place.map_eq_smul_dCoord_of_isCurveOver (v : Place K F)
    (ω : Ω[v.toValuationSubring⁄K]) :
    ∃ c ∈ v.toValuationSubring, KaehlerDifferential.map K K v.toValuationSubring F ω =
      c • v.dCoord := by
  have : Algebra.EssFiniteType K v.toValuationSubring := v.essFiniteType_of_isCurveOver
  have : Module.Finite v.toValuationSubring Ω[v.toValuationSubring⁄K] :=
    KaehlerDifferential.finite _ _
  have : Algebra.FormallyUnramified K v.ResidueField := residueUnramified v
  have mem : ω ∈ Submodule.span v.toValuationSubring
      {D K v.toValuationSubring v.uniformizerSubring} := by
    rw [span_D_eq_top_of_maximalIdeal_eq_span _ _ _
      v.irreducible_uniformizerSubring.maximalIdeal_eq]
    exact Submodule.mem_top
  obtain ⟨a, eq⟩ := Submodule.mem_span_singleton.mp mem
  refine ⟨a, a.property, ?_⟩
  rw [← eq, map_smul, KaehlerDifferential.map_D]
  exact (algebraMap_smul F a v.dCoord).symm

theorem dCoordGenerates_of_isCurveOver : ∀ v : Place K F, v.DCoordGenerates := by
  intro v
  constructor
  apply eq_top_of_forall_D_mem v.toValuationSubring.subtype
  · intro x
    obtain ⟨a, b, hb, eq⟩ := IsFractionRing.div_surjective (A := v.toValuationSubring) x
    have nz : (b : F) ≠ 0 := fun h => nonZeroDivisors.ne_zero hb (Subtype.ext h)
    change (a : F) / (b : F) = x at eq
    exact ⟨a, b, nz, ((div_eq_iff nz).mp eq).symm⟩
  · intro a
    obtain ⟨c, _, eq⟩ := exists_mem_D_eq_smul_D_of_isCurveOver v v.ord_uniformizer a.property
    exact Submodule.mem_span_singleton.mpr ⟨c, eq.symm⟩

omit [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F] in
private theorem orderOfInverseCoefficients (v : Place K F) {a b : F}
    (ha : a ∈ v.toValuationSubring) (hb : b ∈ v.toValuationSubring)
    {ω η : Ω[F⁄K]} (nz : ω ≠ 0) (e : ω = a • η) (d : η = b • ω) :
    v.ord a = 0 := by
  have one : a * b = 1 := smul_left_injective F nz
    (by dsimp only; rw [mul_smul, ← d, ← e, one_smul])
  have sum := v.ord_mul (left_ne_zero_of_mul_eq_one one) (right_ne_zero_of_mul_eq_one one)
  rw [one, v.ord_one] at sum
  have := v.ord_nonneg_of_mem ha
  have := v.ord_nonneg_of_mem hb
  omega

theorem exists_ord_eq_zero_D_eq_smul_D_of_isCurveOver (v : Place K F) (π π' : F)
    (hπ : v.ord π = 1) (hπ' : v.ord π' = 1) :
    ∃ u : F, v.ord u = 0 ∧ D K F π' = u • D K F π := by
  obtain ⟨t, _, finite, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  have : Algebra.IsAlgebraic K⟮t⟯ F := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨a, ha, e⟩ := exists_mem_D_eq_smul_D_of_isCurveOver v hπ
    (v.integral_iff_order.mpr (zero_le_one.trans_eq hπ'.symm))
  obtain ⟨b, hb, d⟩ := exists_mem_D_eq_smul_D_of_isCurveOver v hπ'
    (v.integral_iff_order.mpr (zero_le_one.trans_eq hπ.symm))
  exact ⟨a, orderOfInverseCoefficients v ha hb (v.D_ne_zero_of_ord_eq_one t hπ') e d, e⟩

/-- Almost every valuation ring is stable under the derivation dual to dt. -/
private theorem finiteExceptionalOrders {t : F} (ht : Transcendental K t)
    [FiniteDimensional K⟮t⟯ F] [Algebra.IsSeparable K⟮t⟯ F] :
    {v : Place K F | v.ordDifferential (D K F t) ≠ 0}.Finite := by
  classical
  have : HasPrincipalDivisors K F := IsCurveOver.hasPrincipalDivisors
  obtain ⟨A, ft, ded, frac, inside⟩ := affineNormalization K t
  obtain ⟨s, gen⟩ := Algebra.FiniteType.out (R := K) (A := A)
  obtain ⟨b, frame⟩ := exists_basis_eq_D_of_separating_transcendental K ht
  let δ := (b.coord 0).compDer (D K F)
  obtain ⟨B, _, bound⟩ := exists_finset_pole_bound (K := K) s (fun a : A => δ (a : F))
  apply ((HasPrincipalDivisors.finite_setOf_ord_ne_zero (K := K) t).union
    B.support.finite_toSet).subset
  intro v hv
  by_contra outside
  have ht0 : v.ord t = 0 := not_ne_iff.mp fun h => outside (Or.inl h)
  have bt : B v = 0 := not_ne_iff.mp fun h => outside (Or.inr (Finsupp.mem_support_iff.mpr h))
  have regular := v.integral_iff_order.mpr ht0.ge
  have closed := stableAt A v (inside v regular) s gen δ
    (fun a ha => v.integral_iff_order.mpr ((bound v).mp bt a ha)) v.uniformizerSubring
  have reverse : v.dCoord = δ v.uniformizer • D K F t := by
    rw [← frame]
    change D K F v.uniformizer = b.repr (D K F v.uniformizer) 0 • b 0
    simpa only [Fin.sum_univ_one] using (b.sum_repr (D K F v.uniformizer)).symm
  obtain ⟨a, ha, forward⟩ := exists_mem_D_eq_smul_D_of_isCurveOver v v.ord_uniformizer regular
  have : v.DCoordGenerates := dCoordGenerates_of_isCurveOver v
  have coeff : v.differentialCoeff (D K F t) = a := v.differentialCoeff_unique forward
  apply hv
  rw [Place.ordDifferential, coeff]
  exact orderOfInverseCoefficients v ha closed (D_ne_zero_of_transcendental K t ht) forward reverse

theorem hasCanonicalDivisor_of_isCurveOver : HasCanonicalDivisor (K := K) (F := F) := by
  classical
  have : HasPrincipalDivisors K F := IsCurveOver.hasPrincipalDivisors
  obtain ⟨t, ht, finite, sep⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  have bad := finiteExceptionalOrders ht
  constructor
  intro ω nz
  obtain ⟨a, eq⟩ := (exists_unique_smul_D_of_transcendental K t ht ω).exists
  have an : a ≠ 0 := fun h => nz (eq.trans (by rw [h, zero_smul]))
  refine ⟨Finsupp.ofSupportFinite (fun v : Place K F => v.ordDifferential ω) ?_, fun _ => rfl⟩
  apply (bad.union (HasPrincipalDivisors.finite_setOf_ord_ne_zero (K := K) a)).subset
  intro v hv
  have : v.DCoordGenerates := dCoordGenerates_of_isCurveOver v
  by_contra outside
  have regular : v.ordDifferential (D K F t) = 0 :=
    not_ne_iff.mp fun h => outside (Or.inl h)
  have unit : v.ord a = 0 := not_ne_iff.mp fun h => outside (Or.inr h)
  apply hv
  rw [eq]
  dsimp only
  rw [v.ordDifferential_smul an (v.differentialCoeff_ne_zero
    (D_ne_zero_of_transcendental K t ht)), regular, unit, add_zero]

end AlgebraicCurve
