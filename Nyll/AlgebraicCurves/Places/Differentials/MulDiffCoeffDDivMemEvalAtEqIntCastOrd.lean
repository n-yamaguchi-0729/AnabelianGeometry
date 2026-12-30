module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AlgebraicCurves.Places.Taylor.DerivationCoefficients
public import Nyll.AlgebraicCurves.Places.Differentials.OrdDiffCoeffDNonnegPerfectField
public import Nyll.AlgebraicCurves.Places.Basic

/-!
# Place mul diff Coeff D div mem and eval At eq int Cast ord
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_mul_diffCoeff_D_div_mem_and_evalAt_eq_intCast_ord

open _root_.AlgebraicCurve
open _root_.KaehlerDifferential

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace Place
open _root_.AlgebraicCurve.Place

section LogDeriv

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem mul_derivation_mul_div_mul (δ : Derivation K F F) (t : F) {f g : F} (hf : f ≠ 0) (hg : g ≠
  0) :
    t * δ (f * g) / (f * g) = t * δ f / f + t * δ g / g := by
  apply (div_eq_iff (mul_ne_zero hf hg)).mpr
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_mul,
    ← mul_assoc (t * δ f / f) f g, div_mul_cancel₀ _ hf,
    mul_comm f g, ← mul_assoc (t * δ g / g) g f, div_mul_cancel₀ _ hg]
  ring

theorem mul_derivation_inv_div_inv (δ : Derivation K F F) (t : F) {f : F} (hf : f ≠ 0) :
    t * δ f⁻¹ / f⁻¹ = -(t * δ f / f) := by
  rw [Derivation.leibniz_inv]
  simp only [smul_eq_mul]
  field_simp

theorem mul_derivation_zpow_div_zpow (δ : Derivation K F F) (t : F) {a : F} (ha : a ≠ 0) (n : ℤ) :
    t * δ (a ^ n) / a ^ n = (n : F) * (t * δ a / a) := by
  have powers (k : ℕ) : t * δ (a ^ k) / a ^ k = (k : F) * (t * δ a / a) := by
    induction k with
    | zero =>
      rw [pow_zero, Derivation.map_one_eq_zero, mul_zero, zero_div, Nat.cast_zero, zero_mul]
    | succ k ih =>
      rw [pow_succ, mul_derivation_mul_div_mul δ t (pow_ne_zero k ha) ha,
        ih, Nat.cast_succ, add_mul, one_mul]
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    exact powers k
  | negSucc k =>
    rw [zpow_negSucc, mul_derivation_inv_div_inv δ t (pow_ne_zero _ ha),
      powers, Int.negSucc_eq]
    push_cast
    ring

end LogDeriv

section DerivOfUniformizer

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]

theorem diffCoeff_eq_of_eq_smul_D_of_ord_eq_one (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : Place K F) {t : F} (ht : v.ord t = 1) {ω : Ω[F⁄K]} {g : F}
    (h : ω = g • KaehlerDifferential.D K F t) :
    diffCoeff t ω = g := by
  apply smul_left_injective F (D_ne_zero_of_ord_eq_one x v ht)
  exact (diffCoeff_smul_D_of_ord_eq_one x v ht ω).trans h

/-- Coordinates for the basis given by the differential of a parameter of order one. -/
noncomputable def coordinateLinearMap (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : Place K F) {t : F} (ht : v.ord t = 1) : Ω[F⁄K] →ₗ[F] F where
  toFun := diffCoeff t
  map_add' ω η := by
    apply diffCoeff_eq_of_eq_smul_D_of_ord_eq_one x v ht
    rw [add_smul, diffCoeff_smul_D_of_ord_eq_one x v ht,
      diffCoeff_smul_D_of_ord_eq_one x v ht]
  map_smul' a ω := by
    apply diffCoeff_eq_of_eq_smul_D_of_ord_eq_one x v ht
    rw [RingHom.id_apply, smul_eq_mul, mul_smul, diffCoeff_smul_D_of_ord_eq_one x v ht]

/-- The derivation obtained by taking the differential coefficient with respect to a
uniformizer. -/
noncomputable def derivationOfOrdEqOne (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : Place K F) {t : F} (ht : v.ord t = 1) : Derivation K F F where
  toLinearMap := ((coordinateLinearMap x v ht).restrictScalars K).comp
    (KaehlerDifferential.D K F).toLinearMap
  map_one_eq_zero' := by
    change coordinateLinearMap x v ht (KaehlerDifferential.D K F 1) = 0
    rw [Derivation.map_one_eq_zero, map_zero]
  leibniz' f g := by
    let L := coordinateLinearMap x v ht
    change L (KaehlerDifferential.D K F (f * g)) =
      f • L (KaehlerDifferential.D K F g) + g • L (KaehlerDifferential.D K F f)
    rw [Derivation.leibniz, map_add, map_smul, map_smul]

theorem derivationOfOrdEqOne_apply (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : Place K F) {t : F} (ht : v.ord t = 1) (f : F) :
    derivationOfOrdEqOne x v ht f = diffCoeff t (KaehlerDifferential.D K F f) := rfl

theorem derivationOfOrdEqOne_self (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : Place K F) {t : F} (ht : v.ord t = 1) :
    derivationOfOrdEqOne x v ht t = 1 :=
  diffCoeff_eq_of_eq_smul_D_of_ord_eq_one x v ht (one_smul F _).symm

theorem derivationOfOrdEqOne_mem (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : Place K F) {t : F} (ht : v.ord t = 1) {f : F} (hf : f ∈ v.toValuationSubring) :
    derivationOfOrdEqOne x v ht f ∈ v.toValuationSubring := by
  exact v.mem_toValuationSubring_of_ord_nonneg
    (ord_diffCoeff_D_nonneg_of_perfectField x v ht (v.ord_nonneg_of_mem hf))

end DerivOfUniformizer

end AlgebraicCurve.Place

open Place_mul_diffCoeff_D_div_mem_and_evalAt_eq_intCast_ord.AlgebraicCurve.Place in
theorem _root_.AlgebraicCurve.Place.mul_diffCoeff_D_div_hasValue_intCast_ord
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : Place K F) {t : F} (ht : v.ord t = 1) {f : F} (hf : f ≠ 0) :
    v.HasValue (t * Place.diffCoeff t (KaehlerDifferential.D K F f) / f) (v.ord f : K) := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  let δ := derivationOfOrdEqOne x v ht
  have dt : δ t = 1 := derivationOfOrdEqOne_self x v ht
  have nt : t ≠ 0 := by
    intro hz
    rw [hz, v.ord_zero] at ht
    exact zero_ne_one ht
  let m := v.ord f
  let u := f / t ^ m
  have nu : u ≠ 0 := div_ne_zero hf (zpow_ne_zero m nt)
  have order : v.ord u = 0 := by
    unfold u
    rw [div_eq_mul_inv, v.ord_mul hf (inv_ne_zero (zpow_ne_zero m nt)),
      v.ord_inv, v.ord_zpow, ht, mul_one]
    exact add_neg_cancel _
  have du : δ u ∈ v.toValuationSubring :=
    derivationOfOrdEqOne_mem x v ht (v.mem_toValuationSubring_of_ord_nonneg order.ge)
  have invMem : u⁻¹ ∈ v.toValuationSubring :=
    v.mem_toValuationSubring_of_ord_nonneg (by rw [v.ord_inv, order, neg_zero])
  let r := δ u * u⁻¹
  have hr : r ∈ v.toValuationSubring := mul_mem du invMem
  have formula : t * δ f / f = t * r + algebraMap K F (m : K) := by
    have factor : u * t ^ m = f := div_mul_cancel₀ f (zpow_ne_zero m nt)
    have h := mul_derivation_mul_div_mul δ t nu (zpow_ne_zero m nt)
    rw [factor, mul_derivation_zpow_div_zpow δ t nt, dt, mul_one, div_self nt, mul_one] at h
    simpa only [r, map_intCast, div_eq_mul_inv, mul_assoc] using h
  change v.HasValue (t * δ f / f) (m : K)
  rw [formula, v.hasValue_iff_vanishesAt_sub, add_sub_cancel_right, v.vanishesAt_iff]
  rcases eq_or_ne r 0 with hz | nz
  · exact Or.inl (by rw [hz, mul_zero])
  · right
    rw [v.ord_mul nt nz, ht]
    exact add_pos_of_pos_of_nonneg one_pos (v.ord_nonneg_of_mem hr)

theorem _root_.AlgebraicCurve.Place.mul_diffCoeff_D_div_mem_and_evalAt_eq_intCast_ord
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : Place K F) {t : F} (ht : v.ord t = 1) {f : F} (hf : f ≠ 0) :
    t * Place.diffCoeff t (KaehlerDifferential.D K F f) / f ∈ v.toValuationSubring ∧
      v.evalAt (t * Place.diffCoeff t (KaehlerDifferential.D K F f) / f) = ((v.ord f : ℤ) : K) := by
  have value := Place.mul_diffCoeff_D_div_hasValue_intCast_ord x v ht hf
  refine ⟨value.mem, ?_⟩
  have vanish := (v.hasValue_iff_vanishesAt_sub _ _).mp value
  exact (v.evalAt_congr value.mem (v.algebraMap_mem' _) (v.vanishesAt_iff.mp vanish)).trans
    (v.evalAt_algebraMap _)

end AlgebraicCurves.Places.Proofs.Place_mul_diffCoeff_D_div_mem_and_evalAt_eq_intCast_ord
end ProofImplementation
