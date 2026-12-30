/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.Tactic.Abel
public import Nyll.AlgebraicCurves.Differentials.Residues.CoefficientField
public import Mathlib.FieldTheory.RatFunc.Basic
public import Nyll.AlgebraicCurves.Differentials.Residues.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Completion
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Differentials.Kaehler.Weil

/-! # Local residues obtained by clearing denominators

The filtration is the inverse image of the valuation ring under multiplication
by powers of the parameter. At each level a completed coefficient computes
the residue. Cross multiplication compares any two presentations of the same
function and allows the use of a common denominator for linear combinations.
-/

@[expose] public section

open IsLocalRing

noncomputable section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

instance HasSeparableResidue.of_perfectField [PerfectField K]
    [∀ v : Place K F, v.FiniteResidue] : HasSeparableResidue K F := by
  constructor
  intro v
  have : FiniteDimensional K v.ResidueField := Place.FiniteResidue.finite
  exact Algebra.trace_ne_zero _ _

instance HasSeparableResidue.of_perfectField_of_isCurveOver [PerfectField K]
    [IsCurveOver K F] : HasSeparableResidue K F :=
  HasSeparableResidue.of_perfectField

namespace Place

section Restriction

variable {F' : Type*} [Field F'] [Algebra K F'] [Algebra F F']
  [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (w : Place K F')

/-- Inclusion of valuation rings under restriction. -/
abbrev restrictSubringHom := restrictInclusion F w

instance instIsLocalHom_restrictSubringHom : IsLocalHom (w.restrictSubringHom (F := F)) :=
  instIsLocalHomRestrictInclusion w

/-- Induced map of residue fields under restriction. -/
abbrev residueFieldMapRestrict := restrictResidueMap F w

theorem algebraMap_residueField_residue (x : (w.restrict F).toValuationSubring) :
    algebraMap (w.restrict F).ResidueField w.ResidueField (residue _ x) =
      residue _ (w.restrictSubringHom (F := F) x) :=
  w.restrictResidueMap_residue x

end Restriction

variable (v : Place K F)

theorem finiteResidue_of_deg_pos (h : 0 < v.deg) : v.FiniteResidue :=
  ⟨Module.finite_of_finrank_pos h⟩

theorem uniformizerSubring_mem_maximalIdeal :
    v.uniformizerSubring ∈ maximalIdeal v.toValuationSubring :=
  (v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos v.uniformizerSubring.property).mpr
    (Or.inr (zero_lt_one.trans_eq v.ord_uniformizer.symm))

theorem uniformizer_mem : v.uniformizer ∈ v.toValuationSubring := v.uniformizerSubring.property

theorem uniformizer_pow_ne_zero (n : ℕ) : v.uniformizer ^ n ≠ 0 :=
  pow_ne_zero _ v.uniformizer_ne_zero

theorem ord_uniformizer_pow (n : ℕ) : v.ord (v.uniformizer ^ n) = (n : ℤ) := by
  rw [← zpow_natCast, v.ord_zpow, v.ord_uniformizer, mul_one]

/-- Bound the pole by pulling back the space of integral elements. -/
def poleSubmodule (n : ℕ) : Submodule K F :=
  (LinearMap.range (IsScalarTower.toAlgHom K v.toValuationSubring F).toLinearMap).comap
    (LinearMap.mulLeft K (v.uniformizer ^ n))

@[simp]
theorem mem_poleSubmodule {n : ℕ} {f : F} :
    f ∈ v.poleSubmodule n ↔ v.uniformizer ^ n * f ∈ v.toValuationSubring := by
  change (∃ z : v.toValuationSubring, (z : F) = v.uniformizer ^ n * f) ↔ _
  exact ⟨fun ⟨z, hz⟩ => hz ▸ z.property, fun h => ⟨⟨_, h⟩, rfl⟩⟩

/-- Functions with at most a simple pole. -/
def simplePoleSubmodule : Submodule K F := v.poleSubmodule 1

@[simp]
theorem poleSubmodule_one : v.poleSubmodule 1 = v.simplePoleSubmodule := rfl

@[simp]
theorem mem_simplePoleSubmodule {f : F} :
    f ∈ v.simplePoleSubmodule ↔ v.uniformizer * f ∈ v.toValuationSubring := by
  rw [simplePoleSubmodule, mem_poleSubmodule, pow_one]

theorem mem_poleSubmodule_iff_ord {n : ℕ} {f : F} (hf : f ≠ 0) :
    f ∈ v.poleSubmodule n ↔ -(n : ℤ) ≤ v.ord f := by
  rw [v.mem_poleSubmodule, v.integral_iff_order,
    v.ord_mul (v.uniformizer_pow_ne_zero n) hf, v.ord_uniformizer_pow]
  omega

private theorem poleBound (n : ℕ) (f : F) :
    f ∈ v.poleSubmodule n ↔ (-v.ord f).toNat ≤ n := by
  by_cases h : f = 0
  · rw [h, v.ord_zero, neg_zero, Int.toNat_zero]
    exact iff_of_true (zero_mem _) (Nat.zero_le _)
  rw [v.mem_poleSubmodule_iff_ord h]
  omega

theorem exists_mem_poleSubmodule (f : F) : ∃ n, f ∈ v.poleSubmodule n :=
  ⟨_, (v.poleBound _ f).mpr le_rfl⟩

theorem poleSubmodule_mono : Monotone v.poleSubmodule :=
  fun _ _ le _ h => (v.poleBound _ _).mpr (((v.poleBound _ _).mp h).trans le)

theorem iSup_poleSubmodule_eq_top : ⨆ n, v.poleSubmodule n = ⊤ := by
  apply top_unique
  intro f _
  obtain ⟨n, h⟩ := v.exists_mem_poleSubmodule f
  exact (le_iSup v.poleSubmodule n) h

theorem gate_poleSubmodule_strictMono (n : ℕ) :
    (v.uniformizer ^ (n + 1))⁻¹ ∈ v.poleSubmodule (n + 1) ∧
      (v.uniformizer ^ (n + 1))⁻¹ ∉ v.poleSubmodule n := by
  rw [v.poleBound, v.poleBound, v.ord_inv, v.ord_uniformizer_pow, neg_neg, Int.toNat_natCast]
  exact ⟨le_rfl, Nat.not_succ_le_self n⟩

theorem gate_hasLocalResidue_uniformizer_inv [HasCanonicalLocalResidueKStar K F] :
    v.localResidue v.uniformizer⁻¹ = 1 :=
  v.gate_localResidue_uniformizer_inv

theorem uniformizer_inv_mem_simplePoleSubmodule : v.uniformizer⁻¹ ∈ v.simplePoleSubmodule := by
  rw [v.mem_simplePoleSubmodule, mul_inv_cancel₀ v.uniformizer_ne_zero]
  exact one_mem _

/-- A section of the residue homomorphism preserving field operations. -/
structure CoefficientFieldSection where
  /-- Lift of residue classes. -/
  lift : v.ResidueField →ₐ[K] v.toValuationSubring
  /-- Reduction recovers the lifted class. -/
  residue_lift : Function.RightInverse lift (residue v.toValuationSubring)

/-- The normalization can be imposed on a whole coefficient field. -/
structure CanonicalLocalResidueDataS (σ : v.CoefficientFieldSection)
    extends LocalResidueData v where
  /-- Higher pole monomials have zero residue. -/
  res_higherPoleSectionMonomial : ∀ n : ℕ, 0 < n → ∀ a : v.ResidueField,
    res ((σ.lift a : F) * (v.uniformizer ^ (n + 1))⁻¹) = 0

/-- The coefficient field obtained by inverting the residue algebra map. -/
def coefficientFieldSectionOfBijective (bij : Function.Bijective (algebraMap K v.ResidueField)) :
    v.CoefficientFieldSection := by
  let e := AlgEquiv.ofBijective (Algebra.ofId K v.ResidueField) bij
  refine ⟨(Algebra.ofId K v.toValuationSubring).comp e.symm.toAlgHom, ?_⟩
  intro a
  change residue _ (algebraMap K v.toValuationSubring (e.symm a)) = a
  rw [← IsLocalRing.ResidueField.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply K v.toValuationSubring v.ResidueField]
  exact e.apply_symm_apply a

/-- Divide an integral numerator by the parameter after taking its constant term. -/
private theorem splitNumerator (σ : v.CoefficientFieldSection) (z : v.toValuationSubring) :
    ∃ w : v.toValuationSubring, z = σ.lift (residue _ z) + v.uniformizerSubring * w := by
  have h : z - σ.lift (residue _ z) ∈ maximalIdeal v.toValuationSubring := by
    rw [← residue_eq_zero_iff, map_sub, σ.residue_lift _, sub_self]
  rw [v.irreducible_uniformizerSubring.maximalIdeal_eq, Ideal.mem_span_singleton] at h
  obtain ⟨w, hw⟩ := h
  exact ⟨w, by rw [← hw, add_comm, sub_add_cancel]⟩

theorem canonicalLocalResidueDataS_agree_on_poleSubmodule (σ : v.CoefficientFieldSection)
    (R T : v.CanonicalLocalResidueDataS σ) (n : ℕ) {f : F} (hf : f ∈ v.poleSubmodule n) :
    R.res f = T.res f := by
  suffices equal : ∀ m : ℕ, ∀ z : v.toValuationSubring,
      R.res ((z : F) * (v.uniformizer ^ m)⁻¹) = T.res ((z : F) * (v.uniformizer ^ m)⁻¹) by
    have eq := equal n ⟨_, v.mem_poleSubmodule.mp hf⟩
    change R.res (v.uniformizer ^ n * f * (v.uniformizer ^ n)⁻¹) =
      T.res (v.uniformizer ^ n * f * (v.uniformizer ^ n)⁻¹) at eq
    rw [mul_right_comm (v.uniformizer ^ n) f, mul_inv_cancel₀ (v.uniformizer_pow_ne_zero n),
      one_mul] at eq
    exact eq
  intro m
  induction m with
  | zero =>
    intro z
    rw [pow_zero, inv_one, mul_one, R.toLocalResidueData.res_of_mem _ z.property,
      T.toLocalResidueData.res_of_mem _ z.property]
  | succ m ih =>
    intro z
    by_cases zero : m = 0
    · subst m
      have mem : v.uniformizer * ((z : F) * (v.uniformizer ^ 1)⁻¹) ∈ v.toValuationSubring := by
        rw [pow_one, mul_left_comm, mul_inv_cancel₀ v.uniformizer_ne_zero, mul_one]
        exact z.property
      exact (R.res_simplePole _ mem).trans (T.res_simplePole _ mem).symm
    obtain ⟨w, hw⟩ := v.splitNumerator σ z
    have eq : (z : F) * (v.uniformizer ^ (m + 1))⁻¹ =
        (σ.lift (residue _ z) : F) * (v.uniformizer ^ (m + 1))⁻¹ +
        (w : F) * (v.uniformizer ^ m)⁻¹ := by
      have e : (z : F) = (σ.lift (residue _ z) : F) + v.uniformizer * (w : F) :=
        congrArg Subtype.val hw
      rw [e, add_mul, pow_succ, mul_inv, mul_comm v.uniformizer (w : F),
        mul_assoc (w : F), mul_left_comm v.uniformizer, mul_inv_cancel₀ v.uniformizer_ne_zero,
          mul_one]
    rw [eq, map_add, map_add, R.res_higherPoleSectionMonomial m (Nat.pos_of_ne_zero zero),
      T.res_higherPoleSectionMonomial m (Nat.pos_of_ne_zero zero), ih]

theorem canonicalLocalResidueDataK_agree_on_poleSubmodule_of_surj
    (onto : Function.Surjective (algebraMap K v.ResidueField))
    (R T : v.CanonicalLocalResidueDataK) (n : ℕ) {f : F} (hf : f ∈ v.poleSubmodule n) :
    R.res f = T.res f := by
  let σ := v.coefficientFieldSectionOfBijective ⟨(algebraMap K v.ResidueField).injective, onto⟩
  let extend (U : v.CanonicalLocalResidueDataK) : v.CanonicalLocalResidueDataS σ :=
    { toLocalResidueData := U.toLocalResidueData
      res_higherPoleSectionMonomial := by
        intro m hm a
        obtain ⟨c, rfl⟩ := onto a
        rw [σ.lift.commutes, v.coe_algebraMap, ← Algebra.smul_def, map_smul,
          U.res_higherPoleMonomial m hm, smul_zero] }
  exact v.canonicalLocalResidueDataS_agree_on_poleSubmodule σ (extend R) (extend T) n hf

end Place
end AlgebraicCurve
end

open IsLocalRing AlgebraicCurve ModularCurve.Lg37

namespace ModularCurve.KwNo6Pin

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Normalizing the image of one suffices to kill all pure higher poles. -/
structure LinearSection (v : Place K F) where
  /-- Linear lift to the completion. -/
  lift : v.ResidueField →ₗ[K] lg37_completion v
  /-- Reduction recovers each residue class. -/
  residueHat_lift : ∀ c, lg37_residueHat v (lift c) = c
  /-- The lift preserves one. -/
  lift_one : lift 1 = 1

/-- The underlying linear section of the completed residue map. -/
noncomputable def linearPart (v : Place K F) (S : Lg37CompletionSection v) :
    LinearSection v :=
  ⟨S.lift.toLinearMap, S.residueHat_lift, map_one S.lift⟩

/-- Correct an arbitrary vector space splitting on the constant line. -/
theorem linearSection_nonempty (v : Place K F) : Nonempty (LinearSection v) := by
  let q : lg37_completion v →ₗ[K] v.ResidueField :=
    ((AdicCompletion.evalOneₐ (maximalIdeal v.toValuationSubring)).restrictScalars K).toLinearMap
  have onto : Function.Surjective q := AdicCompletion.evalOneₐ_surjective _
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  obtain ⟨p, hp⟩ := (Algebra.linearMap K v.ResidueField).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K v.ResidueField).injective)
  have atOne : p 1 = 1 := by
    have e : p (algebraMap K v.ResidueField 1) = 1 := LinearMap.congr_fun hp 1
    rwa [map_one] at e
  have split (x : v.ResidueField) : q (s x) = x := LinearMap.congr_fun hs x
  have unit : q 1 = 1 := map_one (lg37_residueHat v)
  refine ⟨⟨s + p.smulRight (1 - s 1), ?_, ?_⟩⟩
  · intro c
    change q (s c + p c • (1 - s 1)) = c
    rw [map_add, map_smul, map_sub, unit, split, split, sub_self, smul_zero, add_zero]
  · change s 1 + p 1 • (1 - s 1) = 1
    rw [atOne, one_smul]
    abel

/-! ## Coefficients by successive division

The quotient after removing the constant term is unique since the
completion embeds in the valued field. Iterate that division, keeping
equivariance for the whole coefficient field.
-/

section

variable (v : Place K F) (S : LinearSection v)

local notation "t" => algebraMap v.toValuationSubring (lg37_completion v) v.uniformizerSubring

theorem split_constant (z : lg37_completion v) :
    ∃ y, z = S.lift (lg37_residueHat v z) + t * y := by
  have h : z - S.lift (lg37_residueHat v z) ∈ RingHom.ker (lg37_residueHat v) := by
    rw [RingHom.mem_ker, map_sub, S.residueHat_lift, sub_self]
  rw [ker_residueHat] at h
  rw [congrArg (Ideal.map (algebraMap v.toValuationSubring (lg37_completion v)))
    v.irreducible_uniformizerSubring.maximalIdeal_eq,
    Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at h
  obtain ⟨y, hy⟩ := h
  exact ⟨y, sub_eq_iff_eq_add'.mp hy⟩

/-- Remove the constant term and divide by the parameter. -/
noncomputable def dropConstant (z : lg37_completion v) : lg37_completion v :=
  (split_constant v S z).choose

theorem mul_drop (z : lg37_completion v) :
    t * dropConstant v S z = z - S.lift (lg37_residueHat v z) :=
  (sub_eq_iff_eq_add'.mpr (split_constant v S z).choose_spec).symm

private theorem cancel_parameter {x y : lg37_completion v} (h : t * x = t * y) : x = y := by
  have nz : v.cohenCompletion t ≠ 0 := by
    rw [Place.cohenCompletion_of]
    intro he
    exact v.uniformizer_ne_zero
      ((map_eq_zero_iff _ (algebraMap F v.adicCompletion).injective).mp
        (congrArg Subtype.val he))
  apply v.cohenCompletion.injective
  apply mul_left_cancel₀ nz
  rw [← map_mul, ← map_mul, h]

private theorem drop_parameter (x : lg37_completion v) :
    dropConstant v S (t * x) = x := by
  apply cancel_parameter v
  rw [mul_drop, map_mul, lg37_residueHat_algebraMap,
    (IsLocalRing.residue_eq_zero_iff _).mpr v.uniformizerSubring_mem_maximalIdeal,
    zero_mul, map_zero, sub_zero]

/-- Coefficient of the given degree in the local expansion. -/
noncomputable def aCoeff : ℕ → lg37_completion v → v.ResidueField
  | 0, x => lg37_residueHat v x
  | n + 1, x => aCoeff n (dropConstant v S x)

theorem aCoeff_zero (x : lg37_completion v) :
    aCoeff v S 0 x = lg37_residueHat v x := rfl

theorem aCoeff_add (n : ℕ) (x y : lg37_completion v) :
    aCoeff v S n (x + y) = aCoeff v S n x + aCoeff v S n y := by
  induction n generalizing x y with
  | zero => exact map_add (lg37_residueHat v) x y
  | succ n ih =>
    have add : dropConstant v S (x + y) = dropConstant v S x + dropConstant v S y := by
      apply cancel_parameter v
      rw [mul_add, mul_drop, mul_drop, mul_drop, map_add, map_add]
      abel
    simp only [aCoeff, add, ih]

theorem aCoeff_smul (m : ℕ) (c : K) (x : lg37_completion v) :
    aCoeff v S m (algebraMap K (lg37_completion v) c * x) =
      algebraMap K v.ResidueField c * aCoeff v S m x := by
  have scalar : lg37_residueHat v (algebraMap K (lg37_completion v) c) =
      algebraMap K v.ResidueField c := rfl
  induction m generalizing x with
  | zero => rw [aCoeff_zero, aCoeff_zero, map_mul, scalar]
  | succ m ih =>
    have e : dropConstant v S (algebraMap K (lg37_completion v) c * x) =
        algebraMap K (lg37_completion v) c * dropConstant v S x := by
      apply cancel_parameter v
      rw [mul_left_comm t, mul_drop, mul_drop, map_mul, scalar,
        ← Algebra.smul_def c (lg37_residueHat v x), map_smul, Algebra.smul_def, mul_sub]
    rw [aCoeff, e, ih, aCoeff]

theorem coeff_mul_constant (U : Lg37CompletionSection v) (n : ℕ)
    (x : lg37_completion v) (c : v.ResidueField) :
    aCoeff v (linearPart v U) n (x * U.lift c) =
      aCoeff v (linearPart v U) n x * c := by
  induction n generalizing x with
  | zero => rw [aCoeff_zero, aCoeff_zero, map_mul, U.residueHat_lift]
  | succ n ih =>
    have e : dropConstant v (linearPart v U) (x * U.lift c) =
        dropConstant v (linearPart v U) x * U.lift c := by
      apply cancel_parameter v
      rw [← mul_assoc, mul_drop, mul_drop, map_mul, U.residueHat_lift]
      change x * U.lift c - U.lift (lg37_residueHat v x * c) =
        (x - U.lift (lg37_residueHat v x)) * U.lift c
      rw [map_mul, sub_mul]
    rw [aCoeff, e, ih, aCoeff]

theorem aCoeff_shift (n : ℕ) (x : lg37_completion v) :
    aCoeff v S (n + 1) (t * x) = aCoeff v S n x := by
  rw [aCoeff, drop_parameter]

theorem aCoeff_shift_pow (n k : ℕ) (x : lg37_completion v) :
    aCoeff v S (n + k) (t ^ k * x) = aCoeff v S n x := by
  induction k with
  | zero => rw [pow_zero, one_mul, add_zero]
  | succ k ih => rw [pow_succ', mul_assoc, Nat.add_succ, aCoeff_shift, ih]

theorem aCoeff_one_eq_zero {n : ℕ} (hn : 1 ≤ n) : aCoeff v S n 1 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have one : dropConstant v S 1 = 0 := by
    apply cancel_parameter v
    rw [mul_drop, map_one, S.lift_one, sub_self, mul_zero]
  have zero := aCoeff_add v S k 0 0
  rw [zero_add] at zero
  rw [aCoeff, one]
  exact add_left_cancel (zero.symm.trans (add_zero _).symm)

end

section

variable (v : Place K F) (S : LinearSection v)
local notation "ι" => algebraMap v.toValuationSubring (lg37_completion v)

/-- Coefficients are independent of the chosen denominator. -/
theorem aCoeff_eq_of_cross {m n : ℕ} {y z : lg37_completion v}
    (cross : ι v.uniformizerSubring ^ (n + 1) * y = ι v.uniformizerSubring ^ (m + 1) * z) :
    aCoeff v S m y = aCoeff v S n z := by
  rw [← aCoeff_shift_pow v S m (n + 1), cross, Nat.add_left_comm m n 1, aCoeff_shift_pow]

theorem numerator_exists (f : F) :
    ∃ n : ℕ, v.uniformizer ^ (n + 1) * f ∈ v.toValuationSubring := by
  obtain ⟨m, h⟩ := v.exists_mem_poleSubmodule f
  exact ⟨m, v.mem_poleSubmodule.mp (v.poleSubmodule_mono (Nat.le_succ m) h)⟩

/-- Residue computed from the local expansion. -/
noncomputable def resStar (f : F) : v.ResidueField :=
  let h := numerator_exists v f
  aCoeff v S h.choose (ι ⟨_, h.choose_spec⟩)

theorem resStar_of_numerator (f : F) (n : ℕ) (z : v.toValuationSubring)
    (hz : (z : F) = v.uniformizer ^ (n + 1) * f) :
    resStar v S f = aCoeff v S n (ι z) := by
  unfold resStar
  apply aCoeff_eq_of_cross
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
  apply congrArg ι
  apply Subtype.ext
  push_cast [v.coe_uniformizerSubring]
  rw [hz, mul_left_comm]

theorem resStar_add (f g : F) : resStar v S (f + g) = resStar v S f + resStar v S g := by
  obtain ⟨m, hm⟩ := v.exists_mem_poleSubmodule f
  obtain ⟨n, hn⟩ := v.exists_mem_poleSubmodule g
  let k := max m n
  let y : v.toValuationSubring := ⟨v.uniformizer ^ (k + 1) * f,
    v.mem_poleSubmodule.mp (v.poleSubmodule_mono ((le_max_left m n).trans (Nat.le_succ k)) hm)⟩
  let z : v.toValuationSubring := ⟨v.uniformizer ^ (k + 1) * g,
    v.mem_poleSubmodule.mp (v.poleSubmodule_mono ((le_max_right m n).trans (Nat.le_succ k)) hn)⟩
  rw [resStar_of_numerator v S (f + g) k (y + z) (mul_add _ f g).symm,
    resStar_of_numerator v S f k y rfl, resStar_of_numerator v S g k z rfl, map_add, aCoeff_add]

theorem resStar_smul (c : K) (f : F) : resStar v S (c • f) = c • resStar v S f := by
  obtain ⟨m, hm⟩ := numerator_exists v f
  let y : v.toValuationSubring := ⟨_, hm⟩
  have eq : ((algebraMap K v.toValuationSubring c * y : v.toValuationSubring) : F) =
      v.uniformizer ^ (m + 1) * (c • f) := by
    change (algebraMap K v.toValuationSubring c : F) * (v.uniformizer ^ (m + 1) * f) = _
    rw [v.coe_algebraMap, Algebra.smul_def, mul_left_comm]
  rw [resStar_of_numerator v S _ m _ eq, resStar_of_numerator v S f m y rfl,
    map_mul, ← IsScalarTower.algebraMap_apply K v.toValuationSubring (lg37_completion v),
    aCoeff_smul, Algebra.smul_def]

/-- The residue as a linear map. -/
noncomputable def resStarₗ : F →ₗ[K] v.ResidueField :=
  { toFun := resStar v S
    map_add' := resStar_add v S
    map_smul' c f := resStar_smul v S c f }

theorem resStar_simplePole (f : F) (hf : v.uniformizer * f ∈ v.toValuationSubring) :
    resStar v S f = residue _ ⟨v.uniformizer * f, hf⟩ := by
  rw [resStar_of_numerator v S f 0 ⟨_, hf⟩ (by rw [pow_one]),
    aCoeff_zero, lg37_residueHat_algebraMap]

theorem resStar_higherPoleMonomial {n : ℕ} (hn : 1 ≤ n) :
    resStar v S (v.uniformizer ^ (n + 1))⁻¹ = 0 := by
  rw [resStar_of_numerator v S _ n 1 (mul_inv_cancel₀ (v.uniformizer_pow_ne_zero _)).symm,
    map_one, aCoeff_one_eq_zero v S hn]

/-- Local residue data from a normalized section. -/
noncomputable def canonicalLocalResidueDataKStar : v.CanonicalLocalResidueDataK :=
  ⟨⟨resStarₗ v S, resStar_simplePole v S⟩, fun _ h => resStar_higherPoleMonomial v S h⟩

theorem resStar_of_mem {f : F} (hf : f ∈ v.toValuationSubring) : resStar v S f = 0 :=
  (canonicalLocalResidueDataKStar v S).res_of_mem _ hf

end

end ModularCurve.KwNo6Pin

open ModularCurve.KwNo6Pin

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- A normalized linear splitting gives residue data without any separability hypothesis. -/
noncomputable def Place.canonicalLocalResidueDataKOfExtend (v : Place K F) :
    v.CanonicalLocalResidueDataK :=
  canonicalLocalResidueDataKStar v (Classical.choice (linearSection_nonempty v))

theorem hasCanonicalLocalResidueK (K F : Type*) [Field K] [Field F] [Algebra K F] :
    HasCanonicalLocalResidueK K F :=
  ⟨fun v => ⟨v.canonicalLocalResidueDataKOfExtend⟩⟩

instance instHasCanonicalLocalResidueK : HasCanonicalLocalResidueK K F :=
  hasCanonicalLocalResidueK K F

instance instHasLocalResidue : HasLocalResidue K F :=
  ⟨fun v => ⟨v.canonicalLocalResidueDataKOfExtend.toLocalResidueData⟩⟩

/-- A choice of normalized section for a curve over a perfect field. -/
noncomputable def chosenSection [IsCurveOver K F] [PerfectField K] (v : Place K F) :
    Lg37CompletionSection v :=
  have : FiniteDimensional K v.ResidueField := Place.FiniteResidue.finite
  have : Algebra.IsSeparable K v.ResidueField := Algebra.IsAlgebraic.isSeparable_of_perfectField
  Classical.choice (completionSection_nonempty_generic v)

noncomputable instance instHasCanonicalLocalResidueKStar [IsCurveOver K F] [PerfectField K] :
    HasCanonicalLocalResidueKStar K F :=
  ⟨fun v => canonicalLocalResidueDataKStar v (linearPart v (chosenSection v))⟩

theorem localResidue_eq_resStar [IsCurveOver K F] [PerfectField K] (v : Place K F)
    (S : Lg37CompletionSection v) (f : F) :
    v.localResidue f = resStar v (linearPart v S) f := by
  have : FiniteDimensional K v.ResidueField := Place.FiniteResidue.finite
  have : Algebra.IsSeparable K v.ResidueField := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have equal : chosenSection v = S := by
    generalize chosenSection v = U
    have e := section_unique v U S
    cases U
    cases S
    dsimp only at e
    cases e
    rfl
  exact congrArg (fun U => resStar v (linearPart v U) f) equal

theorem localResidue_eq_resStarₗ [IsCurveOver K F] [PerfectField K] (v : Place K F)
    (S : Lg37CompletionSection v) :
    v.localResidue = resStarₗ v (linearPart v S) :=
  LinearMap.ext (localResidue_eq_resStar v S)

end AlgebraicCurve
