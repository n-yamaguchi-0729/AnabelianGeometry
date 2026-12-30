/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.RingTheory.Algebraic.Integral
public import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening

/-!
# Algebra, divisors, and base change

Restriction of places and residue fields, ramification indices, and divisor pullback and
pushforward over field extensions.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain WithZero IsLocalRing

namespace AlgebraicCurve

namespace Place

theorem comap_algebraMap_ne_top {K F F' : Type*} [Field K] [Field F]
  [Field F'] [Algebra K F'] [Algebra F F'] (w : Place K F') [Algebra.IsIntegral F F'] :
    w.toValuationSubring.comap (algebraMap F F') ≠ ⊤ := by
  have : Algebra.IsAlgebraic F F' := Algebra.IsIntegral.isAlgebraic
  intro eq
  apply w.ne_top'
  exact ValuationSubring.eq_top_of_comap_eq_top _ eq

section Restrict
variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F'] [Algebra F F']
variable (w : Place K F')

/-- Only the order of the image is needed to detect a unit of the inverse image ring. -/
private theorem unit_criterion (a : w.toValuationSubring.comap (algebraMap F F'))
    (ha : (a : F) ≠ 0) :
    IsUnit a ↔ w.ord (algebraMap F F' (a : F)) = 0 := by
  let i := w.toValuationSubring.comapHom (algebraMap F F')
  have : IsLocalHom i := w.toValuationSubring.isLocalHom_comapHom (algebraMap F F')
  have nz := (map_ne_zero (algebraMap F F')).mpr ha
  rw [← isUnit_map_iff i, ← w.adicValuation_coe_eq_one_iff]
  change w.adicValuation (algebraMap F F' (a : F)) = 1 ↔ _
  rw [w.adicValuation_eq_exp_neg_ord nz, exp_eq_one, neg_eq_zero]

/-- Positive orders attained by nonzero base field elements. -/
def positiveOrders (F : Type*) [Field F] [Algebra F F'] : Set ℕ :=
  {n | 0 < n ∧ ∃ x : F, x ≠ 0 ∧ w.ord (algebraMap F F' x) = (n : ℤ)}

/-- Least positive order on the base field. -/
def ramificationIndex (F : Type*) [Field F] [Algebra F F'] : ℕ :=
  sInf (w.positiveOrders F)

private theorem positive_order_member {x : F} (hx : x ≠ 0)
    (pos : 0 < w.ord (algebraMap F F' x)) :
    (w.ord (algebraMap F F' x)).toNat ∈ w.positiveOrders F :=
  ⟨(by omega), x, hx, (Int.toNat_of_nonneg pos.le).symm⟩

theorem ramificationIndex_le_ord {f : F} (hf : f ≠ 0)
    (hpos : 0 < w.ord (algebraMap F F' f)) :
    (ramificationIndex (F := F) w : ℤ) ≤ w.ord (algebraMap F F' f) := by
  have bound : w.ramificationIndex F ≤ (w.ord (algebraMap F F' f)).toNat :=
    Nat.sInf_le (w.positive_order_member hf hpos)
  exact (Int.ofNat_le.mpr bound).trans (Int.toNat_of_nonneg hpos.le).le

variable [Algebra.IsIntegral F F']

private theorem least_order_mem : w.ramificationIndex F ∈ w.positiveOrders F := by
  unfold ramificationIndex
  apply Nat.sInf_mem
  by_contra empty
  apply w.comap_algebraMap_ne_top (F := F)
  apply top_unique
  intro x _
  change algebraMap F F' x ∈ w.toValuationSubring
  apply w.integral_iff_order.mpr
  by_contra! neg
  have nz : x ≠ 0 := by
    intro hz
    rw [hz, map_zero, w.ord_zero] at neg
    exact lt_irrefl _ neg
  have pos : 0 < w.ord (algebraMap F F' x⁻¹) := by
    rw [map_inv₀, w.ord_inv]
    exact neg_pos.mpr neg
  exact empty ⟨_, w.positive_order_member (inv_ne_zero nz) pos⟩

theorem ramificationIndex_pos : 0 < ramificationIndex (F := F) w :=
  (w.least_order_mem (F := F)).1

theorem exists_ord_eq_ramificationIndex :
    ∃ f : F, f ≠ 0 ∧ w.ord (algebraMap F F' f) = ramificationIndex (F := F) w :=
  (w.least_order_mem (F := F)).2

theorem ramificationIndex_eq_one_of_ord_algebraMap_eq_one {t : F}
    (ht : w.ord (algebraMap F F' t) = 1) : w.ramificationIndex F = 1 := by
  have nz : t ≠ 0 := by
    intro e
    exact zero_ne_one (by simpa only [e, map_zero, w.ord_zero] using ht)
  refine le_antisymm ?_ (w.ramificationIndex_pos (F := F))
  have b := w.ramificationIndex_le_ord nz (by rw [ht]; exact one_pos)
  exact_mod_cast (b.trans ht.le)

omit [Algebra.IsIntegral F F'] in
private theorem order_lower_bound (a : w.toValuationSubring.comap (algebraMap F F'))
    (na : (a : F) ≠ 0) (bad : ¬ IsUnit a) :
    (w.ramificationIndex F : ℤ) ≤ w.ord (algebraMap F F' (a : F)) := by
  apply w.ramificationIndex_le_ord na
  exact lt_of_le_of_ne (w.ord_nonneg_of_mem (f := algebraMap F F' (a : F)) a.property)
    (fun e => bad ((w.unit_criterion a na).mpr e.symm))

theorem irreducible_mk_comap {g : F} (hg0 : g ≠ 0)
    (hmem : g ∈ w.toValuationSubring.comap (algebraMap F F'))
    (hge : w.ord (algebraMap F F' g) = ramificationIndex (F := F) w) :
    Irreducible (⟨g, hmem⟩ : w.toValuationSubring.comap (algebraMap F F')) := by
  let t : w.toValuationSubring.comap (algebraMap F F') := ⟨g, hmem⟩
  have pos : (0 : ℤ) < w.ramificationIndex F := by exact_mod_cast w.ramificationIndex_pos
  refine ⟨fun h => pos.ne' (hge.symm.trans ((w.unit_criterion t hg0).mp h)), ?_⟩
  intro a b eq
  have factor : g = (a : F) * (b : F) := congrArg Subtype.val eq
  have na : (a : F) ≠ 0 := fun h => hg0 (by rw [factor, h, zero_mul])
  have nb : (b : F) ≠ 0 := fun h => hg0 (by rw [factor, h, mul_zero])
  by_cases ua : IsUnit a
  · exact Or.inl ua
  right
  by_contra ub
  have left := w.order_lower_bound a na ua
  have right := w.order_lower_bound b nb ub
  rw [factor, map_mul, w.ord_mul ((map_ne_zero (algebraMap F F')).mpr na)
    ((map_ne_zero (algebraMap F F')).mpr nb)] at hge
  omega

/-- A generator of the least positive order generates the maximal ideal.
Factoring in the inverse image DVR then gives divisibility for all orders. -/
theorem ramificationIndex_dvd_ord {f : F} (hf : f ≠ 0) :
    (ramificationIndex (F := F) w : ℤ) ∣ w.ord (algebraMap F F' f) := by
  let V := w.toValuationSubring.comap (algebraMap F F')
  have : IsPrincipalIdealRing V := w.isPrincipalIdealRing_comap_of_ne_top
    (algebraMap F F') (w.comap_algebraMap_ne_top (F := F))
  have : IsDiscreteValuationRing V := by
    refine { not_a_field' := ?_ }
    rw [ne_eq, ← IsLocalRing.isField_iff_maximalIdeal_eq]
    exact ValuationSubring.not_isField_of_ne_top F w.comap_algebraMap_ne_top
  obtain ⟨g, ng, eg⟩ := w.exists_ord_eq_ramificationIndex (F := F)
  have mg : g ∈ V := (mem_comap_iff_ord_nonneg (w := w) ng).mpr
    (by rw [eg]; exact Int.natCast_nonneg _)
  let t : V := ⟨g, mg⟩
  have prime : Irreducible t := w.irreducible_mk_comap ng mg eg
  obtain ⟨n, u, fac⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (K := F) prime hf
  rw [Units.smul_def, Algebra.smul_def] at fac
  change f = ((u : V) : F) * g ^ n at fac
  have nu : ((u : V) : F) ≠ 0 := fun h => u.ne_zero (Subtype.ext h)
  have eu := (w.unit_criterion (u : V) nu).mp u.isUnit
  refine ⟨n, ?_⟩
  rw [fac, map_mul, map_zpow₀, w.ord_mul ((map_ne_zero (algebraMap F F')).mpr nu)
    (zpow_ne_zero n ((map_ne_zero (algebraMap F F')).mpr ng)), eu, zero_add, w.ord_zpow, eg,
      mul_comm]

end Restrict

/-- The two order functions on the smaller field have the same nonnegative cone.
They therefore agree on units and are proportional by the value of one parameter. -/
theorem exists_ord_algebraMap_eq_mul_ord {K F F' : Type*} [Field K]
    [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
    (w : Place K F') (v : Place K F)
    (hv : v.toValuationSubring = w.toValuationSubring.comap (algebraMap F F')) :
    ∃ e : ℕ, 0 < e ∧ ∀ f : F, w.ord (algebraMap F F' f) = e * v.ord f := by
  have cone (x : F) : 0 ≤ w.ord (algebraMap F F' x) ↔ 0 ≤ v.ord x := by
    rw [← w.integral_iff_order, ← v.integral_iff_order, hv, ValuationSubring.mem_comap]
  have zero (x : F) : w.ord (algebraMap F F' x) = 0 ↔ v.ord x = 0 := by
    have inv := cone x⁻¹
    rw [map_inv₀, w.ord_inv, v.ord_inv] at inv
    have nonneg := cone x
    omega
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  have nt : t ≠ 0 := by
    intro h
    rw [h, v.ord_zero] at ht
    exact zero_ne_one ht
  have pos : 0 < w.ord (algebraMap F F' t) :=
    lt_of_le_of_ne ((cone t).mpr (by rw [ht]; exact zero_le_one))
      (fun e => one_ne_zero (ht.symm.trans ((zero t).mp e.symm)))
  refine ⟨(w.ord (algebraMap F F' t)).toNat, (by omega), fun f => ?_⟩
  rw [Int.toNat_of_nonneg pos.le]
  rcases eq_or_ne f 0 with rfl | nf
  · rw [map_zero, w.ord_zero, v.ord_zero, mul_zero]
  have unit : v.ord (f * t ^ (-v.ord f)) = 0 := by
    rw [v.ord_mul nf (zpow_ne_zero _ nt), v.ord_zpow, ht, mul_one, add_neg_cancel]
  have relation := (zero _).mpr unit
  rw [map_mul, map_zpow₀, w.ord_mul ((map_ne_zero (algebraMap F F')).mpr nf)
    (zpow_ne_zero _ ((map_ne_zero (algebraMap F F')).mpr nt)),
    w.ord_zpow, neg_mul, ← sub_eq_add_neg] at relation
  exact (sub_eq_zero.mp relation).trans (mul_comm _ _)

section RestrictDef
variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F'] [Algebra F F'] (w : Place K F')
  [Algebra.IsIntegral F F'] [Algebra K F] [IsScalarTower K F F']

variable (F) in
/-- Restriction of a place to the subfield. -/
def restrict : Place K F :=
  let proper := w.comap_algebraMap_ne_top (F := F)
  ⟨w.toValuationSubring.comap (algebraMap F F'),
    fun a => by
      change algebraMap F F' (algebraMap K F a) ∈ w.toValuationSubring
      rw [← IsScalarTower.algebraMap_apply]
      exact w.algebraMap_mem' a,
    proper, w.isPrincipalIdealRing_comap_of_ne_top _ proper⟩

@[simp]
theorem restrict_toValuationSubring :
    (w.restrict F).toValuationSubring = w.toValuationSubring.comap (algebraMap F F') := rfl

theorem mem_restrict_iff {f : F} :
    f ∈ (w.restrict F).toValuationSubring ↔ algebraMap F F' f ∈ w.toValuationSubring :=
  Iff.rfl

theorem ord_restrict (f : F) :
    w.ord (algebraMap F F' f) = ramificationIndex (F := F) w * (w.restrict F).ord f := by
  let v := w.restrict F
  obtain ⟨e, pos, scale⟩ := w.exists_ord_algebraMap_eq_mul_ord v rfl
  suffices eq : (w.ramificationIndex F : ℤ) = e by
    rw [eq]
    exact scale f
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  have et := scale t
  rw [ht, mul_one] at et
  have ep : (0 : ℤ) < e := by exact_mod_cast pos
  have nt : t ≠ 0 := by
    intro h
    exact zero_ne_one (by simpa only [h, v.ord_zero] using ht)
  refine le_antisymm ((w.ramificationIndex_le_ord nt (by rw [et]; exact ep)).trans et.le) ?_
  have rp : (0 : ℤ) < w.ramificationIndex F := by exact_mod_cast w.ramificationIndex_pos
  obtain ⟨g, _, hg⟩ := w.exists_ord_eq_ramificationIndex (F := F)
  have dvd : (e : ℤ) ∣ (w.ramificationIndex F : ℤ) := ⟨v.ord g, hg.symm.trans (scale g)⟩
  exact Int.le_of_dvd rp dvd

theorem ord_algebraMap_ne_zero_of_restrict_eq {v : Place K F} {f : F}
    (hford : v.ord f ≠ 0) (hw : w.restrict F = v) :
    w.ord (algebraMap F F' f) ≠ 0 := by
  subst v
  rw [w.ord_restrict]
  exact mul_ne_zero (Int.natCast_ne_zero.mpr w.ramificationIndex_pos.ne') hford

theorem restrict_fiber_finite [HasPrincipalDivisors K F'] (v : Place K F) :
    {w : Place K F' | w.restrict F = v}.Finite := by
  obtain ⟨x, hx⟩ := v.exists_ord_eq_one
  apply (HasPrincipalDivisors.finite_setOf_ord_ne_zero (K := K) (algebraMap F F' x)).subset
  intro u hu
  exact u.ord_algebraMap_ne_zero_of_restrict_eq (v := v) (f := x) (by rw [hx]; exact one_ne_zero) hu

end RestrictDef

end Place

end AlgebraicCurve

noncomputable section

open IsDedekindDomain WithZero IsLocalRing

namespace AlgebraicCurve

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [Algebra.IsIntegral F F']

namespace Place

variable (w : Place K F')

variable (F) in
/-- The inclusion of the restricted valuation ring. -/
def restrictInclusion : (w.restrict F).toValuationSubring →+* w.toValuationSubring :=
  w.toValuationSubring.comapHom (algebraMap F F')

@[simp]
theorem coe_restrictInclusion (a : (w.restrict F).toValuationSubring) :
    ((restrictInclusion F w a : w.toValuationSubring) : F') = algebraMap F F' (a : F) := rfl

instance instIsLocalHomRestrictInclusion : IsLocalHom (restrictInclusion F w) :=
  w.toValuationSubring.isLocalHom_comapHom (algebraMap F F')

variable (F) in
/-- The induced map of residue fields. -/
def restrictResidueMap : (w.restrict F).ResidueField →+* w.ResidueField :=
  IsLocalRing.ResidueField.map (restrictInclusion F w)

@[simp]
theorem restrictResidueMap_residue (a : (w.restrict F).toValuationSubring) :
    restrictResidueMap F w (IsLocalRing.residue _ a) =
      IsLocalRing.residue _ (restrictInclusion F w a) :=
  IsLocalRing.ResidueField.map_residue (restrictInclusion F w) a

instance instAlgebraResidueFieldRestrictPushforward :
    Algebra (w.restrict F).ResidueField w.ResidueField :=
  (restrictResidueMap F w).toAlgebra

theorem algebraMap_residueField_eq :
    algebraMap (w.restrict F).ResidueField w.ResidueField = restrictResidueMap F w := rfl

theorem restrictInclusion_constants (c : K) :
    restrictInclusion F w (algebraMap K (w.restrict F).toValuationSubring c) =
      algebraMap K w.toValuationSubring c :=
  Subtype.ext (IsScalarTower.algebraMap_apply K F F' c).symm

instance instIsScalarTowerResidueFieldRestrictPushforward :
    IsScalarTower K (w.restrict F).ResidueField w.ResidueField := by
  apply IsScalarTower.of_algebraMap_eq
  intro a
  exact ((w.restrictResidueMap_residue (F := F)
    (algebraMap K (w.restrict F).toValuationSubring a)).trans
      (congrArg (IsLocalRing.residue _) (w.restrictInclusion_constants (F := F) a))).symm

variable (F) in
/-- Degree of the extension of residue fields. -/
def inertiaDeg : ℕ :=
  Module.finrank (w.restrict F).ResidueField w.ResidueField

theorem deg_restrict_mul_inertiaDeg : (w.restrict F).deg * w.inertiaDeg F = w.deg :=
  Module.finrank_mul_finrank K (w.restrict F).ResidueField w.ResidueField

private theorem degree_one_factors (hw : w.deg = 1) :
    (w.restrict F).deg = 1 ∧ w.inertiaDeg F = 1 :=
  by
    have prod := (w.deg_restrict_mul_inertiaDeg (F := F)).trans hw
    exact ⟨Nat.eq_one_of_mul_eq_one_right prod, Nat.eq_one_of_mul_eq_one_left prod⟩

theorem deg_restrict_eq_one_of_deg_eq_one (hw : w.deg = 1) : (w.restrict F).deg = 1 :=
  (w.degree_one_factors (F := F) hw).1

theorem inertiaDeg_eq_one_of_deg_eq_one (hw : w.deg = 1) : w.inertiaDeg F = 1 :=
  (w.degree_one_factors (F := F) hw).2

end Place


namespace Divisor

/-- Send each generator to a weighted image. Multiple generators can land at one point. -/
def collectPoints {X Y : Type*} (p : X → Y) (a : X → ℤ) :
    (X →₀ ℤ) →+ (Y →₀ ℤ) :=
  Finsupp.liftAddHom fun x =>
    (Finsupp.singleAddHom (p x)).comp (AddMonoidHom.mulLeft (a x))

private theorem collect_generator {X Y : Type*} (p : X → Y) (a : X → ℤ) (x : X) (n : ℤ) :
    collectPoints p a (Finsupp.single x n) = Finsupp.single (p x) (n * a x) := by
  rw [collectPoints, Finsupp.liftAddHom_apply_single, mul_comm n]
  rfl

private theorem collect_at {X Y : Type*} [DecidableEq Y] (p : X → Y) (a : X → ℤ)
    (d : X →₀ ℤ) (y : Y) :
    collectPoints p a d y = ∑ x ∈ d.support, if p x = y then d x * a x else 0 := by
  rw [collectPoints, Finsupp.liftAddHom_apply, Finsupp.sum_apply, Finsupp.sum]
  apply Finset.sum_congr rfl
  intro x _
  change Finsupp.single (p x) (a x * d x) y = _
  rw [Finsupp.single_apply, mul_comm]
  simp only [eq_comm (a := y)]

private theorem agreeOnPoints {X : Type*} (g h : (X →₀ ℤ) →+ ℤ)
    (test : ∀ x n, g (Finsupp.single x n) = h (Finsupp.single x n)) : g = h := by
  apply AddMonoidHom.ext
  intro d
  induction d using Finsupp.induction with
  | zero => exact (map_zero g).trans (map_zero h).symm
  | single_add x n d _ _ ih => rw [map_add, test, ih, map_add]

variable (F) in
/-- Collect divisor coefficients over each restricted place. -/
def mapRestrict : Divisor K F' →+ Divisor K F :=
  collectPoints (fun w : Place K F' => w.restrict F) (fun _ => 1)

@[simp]
theorem mapRestrict_single (w : Place K F') (n : ℤ) :
    mapRestrict F (Finsupp.single w n) = Finsupp.single (w.restrict F) n := by
  rw [mapRestrict, collect_generator, mul_one]

variable (F) in
/-- Pushforward weighted by residue field degrees. -/
def pushforward : Divisor K F' →+ Divisor K F :=
  collectPoints (fun w : Place K F' => w.restrict F) (fun w => w.inertiaDeg F)

@[simp]
theorem pushforward_single (w : Place K F') (n : ℤ) :
    pushforward F (Finsupp.single w n) =
      Finsupp.single (w.restrict F) (n * w.inertiaDeg F) :=
  collect_generator (fun u : Place K F' => u.restrict F) (fun u => u.inertiaDeg F) w n

@[simp]
theorem degree_pushforward (D : Divisor K F') :
    degree (pushforward F D) = degree D := by
  refine DFunLike.congr_fun (agreeOnPoints (degree.comp (pushforward F (K := K)
    (F' := F'))) degree ?_) D
  intro w n
  rw [AddMonoidHom.comp_apply, pushforward_single, degree_single, degree_single,
    mul_assoc, mul_comm (w.inertiaDeg F : ℤ), ← Nat.cast_mul, Place.deg_restrict_mul_inertiaDeg]

theorem pushforward_mem_degZero {D : Divisor K F'} (hD : D ∈ degZero (K := K) (F := F')) :
    pushforward F D ∈ degZero (K := K) (F := F) :=
  mem_degZero.mpr ((degree_pushforward D).trans (mem_degZero.mp hD))

theorem pushforward_apply [DecidableEq (Place K F)] (D : Divisor K F') (v : Place K F) :
    pushforward F D v =
      ∑ w ∈ D.support, if w.restrict F = v then D w * (w.inertiaDeg F : ℤ) else 0 :=
  collect_at (fun w : Place K F' => w.restrict F) (fun w => w.inertiaDeg F) D v

variable (K F F') in
/-- Pointwise compatibility of the norm and pushforward on principal divisors. -/
def PushforwardNormFormula [Module.Finite F F'] : Prop :=
  ∀ x : F', x ≠ 0 → ∀ d : Divisor K F', (∀ u, d u = u.ord x) →
    ∀ u : Place K F, pushforward F d u = u.ord (Algebra.norm F x)

theorem pushforward_eq_of_normFormula [Module.Finite F F']
    (H : PushforwardNormFormula K F F') {f : F'} (hf : f ≠ 0)
    {D : Divisor K F'} (hD : ∀ w, D w = w.ord f)
    {E : Divisor K F} (hE : ∀ v, E v = v.ord (Algebra.norm F f)) :
    pushforward F D = E := by
  ext v
  rw [hE, H f hf D hD]

theorem isPrincipal_pushforward_of_normFormula [Module.Finite F F']
    (H : PushforwardNormFormula K F F') {D : Divisor K F'} (hD : IsPrincipal D) :
    IsPrincipal (pushforward F D) := by
  rcases hD with ⟨x, nx, dx⟩
  refine ⟨Algebra.norm F x, ?_, H x nx D dx⟩
  rwa [Algebra.norm_ne_zero_iff]

end Divisor

variable [HasPrincipalDivisors K F']

namespace Place

variable (F') in
/-- The finite set of places above a given place. -/
def fiber (v : Place K F) : Finset (Place K F') :=
  (restrict_fiber_finite (F' := F') v).toFinset

@[simp]
theorem mem_fiber {v : Place K F} {w : Place K F'} :
    w ∈ v.fiber F' ↔ w.restrict F = v :=
  by simp only [fiber, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

theorem restrict_mem_fiber (w : Place K F') : w ∈ (w.restrict F).fiber F' :=
  mem_fiber.mpr rfl

end Place

namespace Divisor

section Weighted

variable {X Y : Type*} (r : Y → X) (weight : Y → ℕ) (fibres : X → Finset Y)
    (spec : ∀ y x, y ∈ fibres x ↔ r y = x)

include spec in
theorem finite_preimage_support (D : X →₀ ℤ) [DecidableEq Y] (y : Y)
    (ne : (weight y : ℤ) * D (r y) ≠ 0) : y ∈ D.support.biUnion fibres :=
  Finset.mem_biUnion.mpr ⟨r y, Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul ne),
    (spec y _).mpr rfl⟩

/-- Pull back integer coefficients along a finite-fibre map, with a weight at each point. -/
def weightedPull (proof : ∀ y x, y ∈ fibres x ↔ r y = x) : (X →₀ ℤ) →+ (Y →₀ ℤ) := by
  classical
  let image (D : X →₀ ℤ) : Y →₀ ℤ := Finsupp.onFinset (D.support.biUnion fibres)
    (fun y => (weight y : ℤ) * D (r y)) (finite_preimage_support r weight fibres proof D)
  refine { toFun := image
           map_zero' := Finsupp.ext fun y => ?_
           map_add' := fun D B => Finsupp.ext fun y => ?_ }
  · exact mul_zero (weight y : ℤ)
  · exact mul_add (weight y : ℤ) (D (r y)) (B (r y))

theorem weightedPull_single (proof : ∀ y x, y ∈ fibres x ↔ r y = x) (x : X) (n : ℤ) :
    weightedPull r weight fibres proof (Finsupp.single x n) =
      ∑ y ∈ fibres x, Finsupp.single y (n * weight y) := by
  classical
  ext y
  rw [sum_apply]
  change (weight y : ℤ) * Finsupp.single x n (r y) = _
  by_cases h : r y = x
  · rw [h, Finsupp.single_eq_same, mul_comm, Finset.sum_eq_single_of_mem y ((proof y x).mpr h),
      Finsupp.single_eq_same]
    exact fun z _ hz => Finsupp.single_eq_of_ne' hz
  · rw [Finsupp.single_eq_of_ne h, mul_zero]
    exact (Finset.sum_eq_zero fun z hz => Finsupp.single_eq_of_ne' (by
      intro eq
      subst z
      exact h ((proof y x).mp hz))).symm

end Weighted

variable (F') in
/-- Pullback of divisors weighted by ramification indices. -/
def pullback : Divisor K F →+ Divisor K F' :=
  weightedPull (fun w : Place K F' => w.restrict F) (fun w => w.ramificationIndex F)
    (fun v => v.fiber F') (fun _ _ => Place.mem_fiber)

/-- Expansion of a divisor over the extension field. -/
def expandAt (D : Divisor K F) : Divisor K F' := pullback F' D

theorem pullback_apply (D : Divisor K F) (w : Place K F') :
    pullback F' D w = w.ramificationIndex F * D (w.restrict F) := rfl

theorem pullback_single_apply_of_restrict_eq {v : Place K F} {w : Place K F'}
    (hw : w.restrict F = v) (n : ℤ) :
    pullback F' (Finsupp.single v n) w = n * w.ramificationIndex F := by
  rw [pullback_apply, hw, Finsupp.single_eq_same, mul_comm]

theorem pullback_single_apply_of_restrict_ne {v : Place K F} {w : Place K F'}
    (hw : w.restrict F ≠ v) (n : ℤ) :
    pullback F' (Finsupp.single v n) w = 0 := by
  rw [pullback_apply, Finsupp.single_eq_of_ne hw, mul_zero]

variable (F') in
/-- Pullback on coefficients supported at one place. -/
def pullbackSingleHom (v : Place K F) : ℤ →+ Divisor K F' :=
  (pullback F').comp (Finsupp.singleAddHom v)

theorem pullback_single (v : Place K F) (n : ℤ) :
    pullback F' (Finsupp.single v n)
      = ∑ w ∈ v.fiber F', Finsupp.single w (n * w.ramificationIndex F) :=
  weightedPull_single (fun w : Place K F' => w.restrict F) (fun w => w.ramificationIndex F)
    (fun p => p.fiber F') (fun _ _ => Place.mem_fiber) v n

theorem pullbackSingleHom_apply (v : Place K F) (n : ℤ) :
    pullbackSingleHom F' v n
      = ∑ w ∈ v.fiber F', Finsupp.single w (n * w.ramificationIndex F) :=
  pullback_single (F' := F') v n

theorem restrict_mem_support_of_mem_support_pullback {D : Divisor K F} {w : Place K F'}
    (hw : w ∈ (pullback F' D).support) : w.restrict F ∈ D.support := by
  have nz := Finsupp.mem_support_iff.mp hw
  rw [pullback_apply] at nz
  exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul nz)

theorem pullback_apply_eq_ord {f : F} {D : Divisor K F}
    (hD : ∀ v : Place K F, D v = v.ord f) (w : Place K F') :
    pullback F' D w = w.ord (algebraMap F F' f) := by
  rw [pullback_apply, hD]
  exact (w.ord_restrict f).symm

theorem isPrincipal_pullback {D : Divisor K F} (hD : D.IsPrincipal) :
    (pullback F' D).IsPrincipal := by
  rcases hD with ⟨x, nx, dx⟩
  refine ⟨_, (map_ne_zero (algebraMap F F')).mpr nx, pullback_apply_eq_ord dx⟩

theorem pullback_mem_principal {D : Divisor K F} (hD : D ∈ principal (K := K) (F := F)) :
    pullback F' D ∈ principal (K := K) (F := F') :=
  isPrincipal_pullback hD

end Divisor

variable (K F F') in
/-- Degree of the divisor above a single place with coefficient one. -/
class FundamentalIdentity : Prop where
  /-- The ramification-weighted degree identity over a place. -/
  sum_ramificationIndex_mul_deg : ∀ v : Place K F,
    ∑ w ∈ v.fiber F', (w.ramificationIndex F : ℤ) * (w.deg : ℤ)
      = (Module.finrank F F' : ℤ) * (v.deg : ℤ)

namespace Divisor

theorem degree_pullback_single [FundamentalIdentity K F F'] (v : Place K F) (n : ℤ) :
    degree (pullback F' (Finsupp.single v n))
      = (Module.finrank F F' : ℤ) * degree (Finsupp.single v n) := by
  rw [pullback_single, map_sum, degree_single, mul_left_comm,
    ← FundamentalIdentity.sum_ramificationIndex_mul_deg (F' := F') v, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [degree_single, mul_assoc]

theorem degree_pullback [FundamentalIdentity K F F'] (D : Divisor K F) :
    degree (pullback F' D) = (Module.finrank F F' : ℤ) * degree D := by
  let scale := AddMonoidHom.mulLeft (Module.finrank F F' : ℤ)
  have eq : degree.comp (pullback F' (K := K) (F := F)) = scale.comp degree :=
    agreeOnPoints _ _ fun v n => degree_pullback_single (F' := F') v n
  exact DFunLike.congr_fun eq D

theorem pullback_mem_degZero [FundamentalIdentity K F F'] {D : Divisor K F}
    (hD : D ∈ degZero (K := K) (F := F)) :
    pullback F' D ∈ degZero (K := K) (F := F') := by
  apply mem_degZero.mpr
  exact (degree_pullback D).trans (by rw [mem_degZero.mp hD, mul_zero])

end Divisor

variable (K F F') in
/-- Local multiplicities accounting for the full rank. -/
class SumRamificationInertia : Prop where
  /-- The sum of ramification indices times inertia degrees. -/
  sum_ramificationIndex_mul_inertiaDeg : ∀ v : Place K F,
    ∑ w ∈ v.fiber F', (w.ramificationIndex F : ℤ) * (w.inertiaDeg F : ℤ)
      = (Module.finrank F F' : ℤ)

instance (priority := 100) instFundamentalIdentityOfSumRamificationInertia
    [SumRamificationInertia K F F'] : FundamentalIdentity K F F' where
  sum_ramificationIndex_mul_deg v := by
    rw [← SumRamificationInertia.sum_ramificationIndex_mul_inertiaDeg (F' := F') v,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w hw
    rw [mul_assoc, mul_comm (w.inertiaDeg F : ℤ), ← Nat.cast_mul v.deg (w.inertiaDeg F),
      ← Place.mem_fiber.mp hw, Place.deg_restrict_mul_inertiaDeg]

namespace Pic0

section Transport
variable {L M : Type*} [Field L] [Field M] [Algebra K L] [Algebra K M]

/-- Restriction to kernels of the two degree maps. -/
def onDegreeKernels (g : Divisor K L →+ Divisor K M)
    (hg : ∀ {d}, d ∈ Divisor.degZero → g d ∈ Divisor.degZero) :
    Divisor.degZero (K := K) (F := L) →+ Divisor.degZero (K := K) (F := M) where
  toFun d := ⟨g d.val, hg d.property⟩
  map_zero' := Subtype.ext (map_zero g)
  map_add' d e := Subtype.ext (map_add g d.val e.val)

/-- The relation check for both directions of transport only involves principal divisors. -/
def descendDegreeMap
    (g : Divisor.degZero (K := K) (F := L) →+ Divisor.degZero (K := K) (F := M))
    (hg : ∀ d : Divisor.degZero (K := K) (F := L),
      Divisor.IsPrincipal d.val → Divisor.IsPrincipal (g d).val) :
    Pic0 K L →+ Pic0 K M :=
  QuotientAddGroup.map (degreeRelations K L) (degreeRelations K M) g
    (fun {d} hd => hg d hd)

end Transport

variable (F') in
/-- Pullback restricted to degree-zero divisors. -/
def pullbackDegZeroHom [FundamentalIdentity K F F'] :
    Divisor.degZero (K := K) (F := F) →+ Divisor.degZero (K := K) (F := F') :=
  onDegreeKernels (Divisor.pullback F') (fun h => Divisor.pullback_mem_degZero h)

@[simp]
theorem coe_pullbackDegZeroHom [FundamentalIdentity K F F']
    (D : Divisor.degZero (K := K) (F := F)) :
    (pullbackDegZeroHom F' D : Divisor K F') = Divisor.pullback F' (D : Divisor K F) := rfl

variable (F') in
/-- Pullback on degree-zero divisor classes. -/
def pullbackHom [FundamentalIdentity K F F'] : Pic0 K F →+ Pic0 K F' :=
  descendDegreeMap (pullbackDegZeroHom F') fun _ h => Divisor.isPrincipal_pullback h

variable (F) in
/-- Pushforward restricted to degree-zero divisors. -/
def pushforwardDegZeroHom :
    Divisor.degZero (K := K) (F := F') →+ Divisor.degZero (K := K) (F := F) :=
  onDegreeKernels (Divisor.pushforward F) (fun h => Divisor.pushforward_mem_degZero h)

omit [HasPrincipalDivisors K F'] in
@[simp]
theorem coe_pushforwardDegZeroHom (D : Divisor.degZero (K := K) (F := F')) :
    (pushforwardDegZeroHom F D : Divisor K F) = Divisor.pushforward F (D : Divisor K F') := rfl

variable (K F F') in
/-- Pushforward on degree-zero divisor classes. -/
def pushforwardHom [Module.Finite F F'] (H : Divisor.PushforwardNormFormula K F F') :
    Pic0 K F' →+ Pic0 K F :=
  descendDegreeMap (pushforwardDegZeroHom F) fun _ h =>
    Divisor.isPrincipal_pushforward_of_normFormula H h

omit [HasPrincipalDivisors K F'] in
theorem pushforwardHom_mk [Module.Finite F F'] (H : Divisor.PushforwardNormFormula K F F')
    (D : Divisor.degZero (K := K) (F := F')) :
    pushforwardHom K F F' H (mk D) = mk (pushforwardDegZeroHom F D) := rfl

end Pic0

end AlgebraicCurve
