/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Completion
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dimension.Free
public import Nyll.ValuedFieldTheory.Valuation.Completion.AdicCompletion

/-!
# Finite jets at a place

A linear section of each of two quotient maps gives representatives modulo
the product of their generators. Iterating this construction controls all
pole windows once the first quotient has been identified with the residue field.
-/

@[expose] public section

noncomputable section

namespace AlgebraicCurve.Place.CompletionQuotients

section FiniteDimensionality

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

/-- Restrict the principal ideal to the field of constants. -/
def piPowKSubmodule (πh : u.adicCompletionIntegers) (M : ℕ) :
    Submodule K u.adicCompletionIntegers :=
  (Ideal.span {πh ^ M} : Ideal u.adicCompletionIntegers).restrictScalars K

variable (K L) in
/-- Finiteness of jets of arbitrary order over the constants. -/
def QuotientPowersFinite : Prop :=
  ∀ (u : Place K L) [u.FiniteResidue] (πh : u.adicCompletionIntegers) (_ : Irreducible πh)
    (M : ℕ),
    FiniteDimensional K (u.adicCompletionIntegers ⧸ piPowKSubmodule u πh M)

theorem piPowKSubmodule_eq_restrictScalars (πh : u.adicCompletionIntegers) (M : ℕ) :
    piPowKSubmodule u πh M
      = (Ideal.span {πh^M} : Ideal u.adicCompletionIntegers).restrictScalars K := rfl

/-- Identify the quotient by a uniformizer power with the corresponding ideal quotient. -/
def quotientPiPowLinearEquivIdealQuotient (πh : u.adicCompletionIntegers) (M : ℕ) :
    (u.adicCompletionIntegers ⧸ piPowKSubmodule u πh M)
      ≃ₗ[K] (u.adicCompletionIntegers ⧸ (Ideal.span {πh^M} : Ideal u.adicCompletionIntegers)) :=
  Submodule.Quotient.restrictScalarsEquiv K (Ideal.span {πh ^ M})

variable (K L) in
/-- The order-one case of jet finiteness. -/
def CotangentQuotientFinite : Prop :=
  ∀ (u : Place K L) [u.FiniteResidue] (πh : u.adicCompletionIntegers) (_ : Irreducible πh),
    FiniteDimensional K
      (u.adicCompletionIntegers ⧸ (Ideal.span {πh} : Ideal u.adicCompletionIntegers))

theorem range_mulLeft_eq_restrictScalars_span (a : u.adicCompletionIntegers) :
    LinearMap.range (LinearMap.mulLeft K a)
      = (Ideal.span {a} : Ideal u.adicCompletionIntegers).restrictScalars K := by
  ext z
  rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton, LinearMap.mem_range]
  exact exists_congr fun x => eq_comm

private theorem finiteProduct (k : Type*) {A : Type*} [Field k] [CommRing A] [Algebra k A]
    (a b : A) [Module.Finite k (A ⧸ Ideal.span {a})] [Module.Finite k (A ⧸ Ideal.span {b})] :
    Module.Finite k (A ⧸ Ideal.span {a * b}) := by
  let q (c : A) := (Ideal.Quotient.mkₐ k (Ideal.span {c})).toLinearMap
  have split (c : A) : ∃ s : (A ⧸ Ideal.span {c}) →ₗ[k] A, ∀ z, c ∣ z - s (q c z) := by
    obtain ⟨s, hs⟩ := (q c).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective k _))
    refine ⟨s, fun z => Ideal.mem_span_singleton.mp ?_⟩
    rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact (LinearMap.congr_fun hs (q c z)).symm
  obtain ⟨s, hs⟩ := split a
  obtain ⟨t, ht⟩ := split b
  apply Module.Finite.of_surjective ((q (a * b)).comp (s.coprod ((LinearMap.mulLeft k a).comp t)))
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨y, hy⟩ := hs x
  obtain ⟨w, hw⟩ := ht y
  refine ⟨(q a x, q b y), ?_⟩
  change Ideal.Quotient.mk (Ideal.span {a * b}) (s (q a x) + a * t (q b y)) = _
  symm
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
  exact ⟨w, by rw [← sub_sub, hy, ← mul_sub, hw, mul_assoc]⟩

theorem finiteDimensional_idealQuot_pow [u.FiniteResidue]
    (hCot : CotangentQuotientFinite K L)
    (πh : u.adicCompletionIntegers) (hπh : Irreducible πh) (M : ℕ) :
    FiniteDimensional K
      (u.adicCompletionIntegers ⧸ (Ideal.span {πh^M} : Ideal u.adicCompletionIntegers)) := by
  have : Module.Finite K (u.adicCompletionIntegers ⧸ Ideal.span {πh}) := hCot u πh hπh
  induction M with
  | zero =>
    rw [pow_zero, Ideal.span_singleton_one]
    exact Module.Finite.of_surjective (Algebra.linearMap K _)
      (fun _ => ⟨0, Subsingleton.elim _ _⟩)
  | succ m ih =>
    rw [pow_succ]
    exact finiteProduct K (πh ^ m) πh

theorem finiteDimensional_restrictScalarsQuot_pow [u.FiniteResidue]
    (hCot : CotangentQuotientFinite K L)
    (πh : u.adicCompletionIntegers) (hπh : Irreducible πh) (M : ℕ) :
    FiniteDimensional K (u.adicCompletionIntegers ⧸
      (Ideal.span {πh^M} : Ideal u.adicCompletionIntegers).restrictScalars K) := by
  have := finiteDimensional_idealQuot_pow u hCot πh hπh M
  exact Module.Finite.equiv (quotientPiPowLinearEquivIdealQuotient u πh M).symm

theorem quotientPowersFinite_of_cotangent
    (hCot : CotangentQuotientFinite K L) :
    QuotientPowersFinite K L := by
  intro u _
  exact finiteDimensional_restrictScalarsQuot_pow u hCot

/-- The integral elements of the completion as a submodule over the ground field. -/
def adicIntegersKSubmod : Submodule K u.adicCompletion :=
  let B : Subalgebra K u.adicCompletion :=
    { u.adicCompletionIntegers.toSubring.toSubsemiring with
      algebraMap_mem' := ModularCurve.KwF4gRRTate.algebraMap_K_mem_adicCompletionIntegers u }
  B.toSubmodule

theorem mem_adicIntegersKSubmod_iff (x : u.adicCompletion) :
    x ∈ adicIntegersKSubmod u ↔ x ∈ u.adicCompletionIntegers := Iff.rfl

/-- The inverse image of the integral lattice under multiplication by πⁿ. -/
def poleWindowKSubmod (πh : u.adicCompletionIntegers) (M : ℕ) :
    Submodule K u.adicCompletion :=
  (adicIntegersKSubmod u).comap (LinearMap.mulLeft K ((πh : u.adicCompletion) ^ M))

theorem mem_poleWindowKSubmod_iff (πh : u.adicCompletionIntegers) (M : ℕ)
    (x : u.adicCompletion) :
    x ∈ poleWindowKSubmod u πh M ↔ (πh : u.adicCompletion)^M * x ∈ u.adicCompletionIntegers :=
  Iff.rfl

theorem adicIntegersKSubmod_le_poleWindowKSubmod (πh : u.adicCompletionIntegers) (M : ℕ) :
    adicIntegersKSubmod u ≤ poleWindowKSubmod u πh M :=
  fun _ hx => mul_mem (pow_mem πh.property M) hx

variable (K L) in
/-- Finiteness of the space of principal parts of bounded order. -/
def PoleWindowFinite : Prop :=
  ∀ (u : Place K L) [u.FiniteResidue] (πh : u.adicCompletionIntegers) (_ : Irreducible πh)
    (M : ℕ),
    FiniteDimensional K
      (poleWindowKSubmod u πh M ⧸
        (adicIntegersKSubmod u).comap (poleWindowKSubmod u πh M).subtype)

theorem coe_smul_K (c : K) (x : u.adicCompletionIntegers) :
    ((c • x : u.adicCompletionIntegers) : u.adicCompletion) = c • (x : u.adicCompletion) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  rfl

/-- Multiply a bounded principal part by the specified uniformizer power. -/
def poleWindowShift (πh : u.adicCompletionIntegers) (M : ℕ) :
    poleWindowKSubmod u πh M →ₗ[K] u.adicCompletionIntegers where
  toFun x := ⟨(πh : u.adicCompletion) ^ M * x.val, x.property⟩
  map_add' x y := Subtype.ext (mul_add ((πh : u.adicCompletion) ^ M) x.val y.val)
  map_smul' c x := by
    apply Subtype.ext
    exact (mul_smul_comm c ((πh : u.adicCompletion) ^ M) x.val).trans
      (coe_smul_K u c ⟨_, x.property⟩).symm

private theorem shiftFactor_ne_zero {πh : u.adicCompletionIntegers} (h : Irreducible πh)
    (M : ℕ) : (πh : u.adicCompletion) ^ M ≠ 0 :=
  pow_ne_zero M fun e => h.ne_zero (Subtype.ext e)

theorem poleWindowShift_injective (πh : u.adicCompletionIntegers) (hπh : Irreducible πh)
    (M : ℕ) : Function.Injective (poleWindowShift u πh M) := by
  intro x y h
  exact Subtype.ext (mul_left_cancel₀ (shiftFactor_ne_zero u hπh M) (congrArg Subtype.val h))

theorem poleWindowShift_surjective (πh : u.adicCompletionIntegers) (hπh : Irreducible πh)
    (M : ℕ) : Function.Surjective (poleWindowShift u πh M) := by
  intro y
  let p := (πh : u.adicCompletion) ^ M
  have h : p * (p⁻¹ * y.val) = y.val := mul_inv_cancel_left₀ (shiftFactor_ne_zero u hπh M) _
  refine ⟨⟨p⁻¹ * y.val, ?_⟩, Subtype.ext h⟩
  change p * (p⁻¹ * y.val) ∈ u.adicCompletionIntegers
  rw [h]
  exact y.property

/-- Identify the pole window with the integral elements by shifting valuations. -/
def poleWindowShiftEquiv (πh : u.adicCompletionIntegers) (hπh : Irreducible πh) (M : ℕ) :
    poleWindowKSubmod u πh M ≃ₗ[K] u.adicCompletionIntegers :=
  LinearEquiv.ofBijective (poleWindowShift u πh M)
    ⟨poleWindowShift_injective u πh hπh M, poleWindowShift_surjective u πh hπh M⟩

theorem poleWindowShift_image_integers (πh : u.adicCompletionIntegers) (M : ℕ) :
    Submodule.map (poleWindowShift u πh M)
        ((adicIntegersKSubmod u).comap (poleWindowKSubmod u πh M).subtype)
      = piPowKSubmodule u πh M := by
  rw [piPowKSubmodule_eq_restrictScalars, ← range_mulLeft_eq_restrictScalars_span]
  have he (z : u.adicCompletionIntegers) :
      poleWindowShift u πh M
          ⟨z.val, adicIntegersKSubmod_le_poleWindowKSubmod u πh M z.property⟩ =
        LinearMap.mulLeft K (πh ^ M) z := by
    apply Subtype.ext
    exact congrArg (fun r => r * z.val)
      (map_pow (algebraMap u.adicCompletionIntegers u.adicCompletion) πh M).symm
  ext z
  rw [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x.val, hx⟩, (he ⟨x.val, hx⟩).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨_, adicIntegersKSubmod_le_poleWindowKSubmod u πh M x.property⟩, x.property, he x⟩

theorem poleWindowFinite_of_quotientPowersFinite
    (hDVR : QuotientPowersFinite K L) :
    PoleWindowFinite K L := by
  intro u _ πh hπh M
  have := hDVR u πh hπh M
  exact Module.Finite.equiv (Submodule.Quotient.equiv _ _ (poleWindowShiftEquiv u πh hπh M)
    (poleWindowShift_image_integers u πh M)).symm

end FiniteDimensionality

section ValuationRingQuotients

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open scoped WithZero Multiplicative Topology

theorem bijectiveInduced {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (I : Ideal R) (J : Ideal S)
    (pull : ∀ a, f a ∈ J ↔ a ∈ I) (dense : ∀ b, ∃ a, b - f a ∈ J) :
    Function.Bijective (Ideal.quotientMap J f
      (show I ≤ J.comap f from fun a ha => (pull a).mpr ha)) := by
  constructor
  · intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk J (f a) = Ideal.Quotient.mk J (f b) → _
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← map_sub, pull,
      Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact id
  · intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := dense b
    refine ⟨Ideal.Quotient.mk I a, ?_⟩
    change Ideal.Quotient.mk J (f a) = Ideal.Quotient.mk J b
    exact ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr ha).symm

section CompletionQuotient

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (w : Place K F)

local notation "O_w" => w.toValuationSubring
local notation "𝔪_w" => IsLocalRing.maximalIdeal w.toValuationSubring
local notation "O_W" => w.adicCompletionIntegers
local notation "𝔪_W" => w.heightOneSpectrum.completionIdeal F

theorem algebraMap_mem_completionIdeal_pow_iff (n : ℕ) (x : O_w) :
    algebraMap (O_w) (O_W) x ∈ (𝔪_W) ^ n ↔ x ∈ (𝔪_w) ^ n := by
  rw [adicCompletion.mem_completionIdeal_pow, ← WithZero.exp_eq_coe_ofAdd,
    ← w.heightOneSpectrum_asIdeal, ← intValuation_le_pow_iff_mem]
  change Valued.v ((algebraMap (O_w) F x : F) : w.adicCompletion) ≤ _ ↔ _
  rw [valuedAdicCompletion_eq_valuation' (K := F) w.heightOneSpectrum, valuation_of_algebraMap]

theorem exists_sub_mem_completionIdeal_pow (n : ℕ) (y : O_W) :
    ∃ x : O_w, y - algebraMap (O_w) (O_W) x ∈ (𝔪_W) ^ n := by
  obtain ⟨a, ha⟩ := exists_adicValued_sub_lt_of_adicCompletionInteger F w.heightOneSpectrum y
    (Units.mk0 (WithZero.exp (-(n : ℤ))) WithZero.exp_ne_zero)
  refine ⟨a, ?_⟩
  rw [adicCompletion.mem_completionIdeal_pow, ← WithZero.exp_eq_coe_ofAdd]
  change Valued.v (y.val - ((algebraMap (O_w) F a : F) : w.adicCompletion)) ≤ _
  rw [Valuation.map_sub_swap]
  exact ha.le

/-- Completion preserves quotients by powers of the maximal ideal. -/
def completionQuotientRingEquiv (n : ℕ) :
    (O_w) ⧸ (𝔪_w) ^ n ≃+* (O_W) ⧸ (𝔪_W) ^ n :=
  RingEquiv.ofBijective _ (bijectiveInduced (algebraMap (O_w) (O_W)) _ _
    (algebraMap_mem_completionIdeal_pow_iff w n) (exists_sub_mem_completionIdeal_pow w n))

theorem completionQuotientRingEquiv_mk (n : ℕ) (x : O_w) :
    completionQuotientRingEquiv w n (Ideal.Quotient.mk _ x)
      = Ideal.Quotient.mk _ (algebraMap (O_w) (O_W) x) := rfl

end CompletionQuotient

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

theorem span_irreducible_eq_completionIdeal_pow_one
    (πh : u.adicCompletionIntegers) (hπh : Irreducible πh) :
    (Ideal.span {πh} : Ideal u.adicCompletionIntegers)
      = (u.heightOneSpectrum.completionIdeal L) ^ 1 := by
  exact hπh.maximalIdeal_eq.symm.trans (pow_one _).symm

/-- The completion quotient equivalence over the ground field. -/
def completionQuotientAlgEquiv (n : ℕ) :
    (u.toValuationSubring ⧸ (IsLocalRing.maximalIdeal u.toValuationSubring) ^ n)
      ≃ₐ[K] (u.adicCompletionIntegers ⧸ (u.heightOneSpectrum.completionIdeal L) ^ n) :=
  AlgEquiv.ofCommutes (e := completionQuotientRingEquiv u n) fun k => by
    change Ideal.Quotient.mk ((u.heightOneSpectrum.completionIdeal L) ^ n)
        (algebraMap u.toValuationSubring u.adicCompletionIntegers (algebraMap K _ k)) =
      Ideal.Quotient.mk _ (algebraMap K u.adicCompletionIntegers k)
    apply congrArg (Ideal.Quotient.mk ((u.heightOneSpectrum.completionIdeal L) ^ n))
    apply Subtype.ext
    exact (IsScalarTower.algebraMap_apply K L u.adicCompletion k).symm

/-- Reduction modulo a uniformizer identifies the quotient with the residue field. -/
def quotientByUniformizerEquivResidueField (πh : u.adicCompletionIntegers) (hπh : Irreducible πh) :
    (u.adicCompletionIntegers ⧸ (Ideal.span {πh} : Ideal u.adicCompletionIntegers))
      ≃ₗ[K] u.ResidueField :=
  let e := Ideal.quotientEquivAlgOfEq K (span_irreducible_eq_completionIdeal_pow_one u πh hπh)
  let r := Ideal.quotientEquivAlgOfEq K (pow_one (IsLocalRing.maximalIdeal u.toValuationSubring))
  ((e.trans (completionQuotientAlgEquiv u 1).symm).trans r).toLinearEquiv

theorem cotangentQuotientFinite : CotangentQuotientFinite K L := by
  intro u _ πh hπh
  have : Module.Finite K u.ResidueField := FiniteResidue.finite
  let e := quotientByUniformizerEquivResidueField u πh hπh
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

theorem poleWindowFinite : PoleWindowFinite K L :=
  poleWindowFinite_of_quotientPowersFinite
    (quotientPowersFinite_of_cotangent cotangentQuotientFinite)

end ValuationRingQuotients

end AlgebraicCurve.Place.CompletionQuotients
