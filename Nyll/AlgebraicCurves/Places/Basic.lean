/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Ring.Subring.Pointwise
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Places and their normalized valuations

A place, its residue field and normalized order, the action of field automorphisms, and
the place associated with a height-one prime. Divisor and Picard constructions build on this API.
-/

@[expose] public section

section

noncomputable section

open IsDedekindDomain WithZero IsLocalRing

namespace AlgebraicCurve

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

/-- A place is specified by a proper principal valuation ring over the constants. -/
structure Place where
  /-- The valuation ring inside the function field. -/
  toValuationSubring : ValuationSubring F
  /-- Constants lie in the valuation ring. -/
  algebraMap_mem' : ∀ a : K, algebraMap K F a ∈ toValuationSubring
  /-- The valuation ring is proper. -/
  ne_top' : toValuationSubring ≠ ⊤
  /-- Every ideal of the valuation ring is principal. -/
  isPrincipalIdealRing' : IsPrincipalIdealRing toValuationSubring

theorem _root_.ValuationSubring.not_isField_of_ne_top {A : ValuationSubring F} (hA : A ≠ ⊤) :
    ¬IsField A := by
  intro field
  have invert (a : A) : (a : F)⁻¹ ∈ A := by
    rcases eq_or_ne a 0 with rfl | ha
    · change (0 : F)⁻¹ ∈ A
      rw [inv_zero]
      exact A.zero_mem
    obtain ⟨b, e⟩ := field.mul_inv_cancel ha
    have na : (a : F) ≠ 0 := fun h => ha (Subtype.ext h)
    have ab : (a : F) * (b : F) = 1 := congrArg Subtype.val e
    have eq : (a : F)⁻¹ = (b : F) := by
      calc
        _ = (a : F)⁻¹ * ((a : F) * b) := by rw [ab, mul_one]
        _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ na, one_mul]
    rw [eq]
    exact b.property
  apply hA
  apply top_unique
  intro x _
  rcases A.mem_or_inv_mem x with mem | mem
  · exact mem
  · simpa only [inv_inv] using (show (x⁻¹)⁻¹ ∈ A from invert ⟨_, mem⟩)

namespace Place
variable {K F}

@[ext]
theorem ext {v w : Place K F} (h : v.toValuationSubring = w.toValuationSubring) : v = w := by
  cases v
  cases w
  cases h
  rfl

theorem toValuationSubring_injective :
    Function.Injective (toValuationSubring (K := K) (F := F)) :=
  fun _ _ => Place.ext

variable (v : Place K F)

instance : IsPrincipalIdealRing v.toValuationSubring := v.isPrincipalIdealRing'

instance : IsDiscreteValuationRing v.toValuationSubring where
  not_a_field' := by
    intro h
    apply ValuationSubring.not_isField_of_ne_top F v.ne_top'
    rw [IsLocalRing.isField_iff_maximalIdeal_eq]
    exact h

theorem eq_of_toValuationSubring_le {v w : Place K F}
    (h : v.toValuationSubring ≤ w.toValuationSubring) : v = w :=
  toValuationSubring_injective (ValuationSubring.eq_of_le_of_ne_top _ h w.ne_top')

/-- Include constants in the valuation ring. -/
def constants : K →+* v.toValuationSubring :=
  (algebraMap K F).codRestrict v.toValuationSubring.toSubring v.algebraMap_mem'

instance : Algebra K v.toValuationSubring := v.constants.toAlgebra

@[simp]
theorem coe_algebraMap (a : K) :
    (algebraMap K v.toValuationSubring a : F) = algebraMap K F a := rfl

instance : IsScalarTower K v.toValuationSubring F :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The residue field at the place. -/
abbrev ResidueField : Type _ := IsLocalRing.ResidueField v.toValuationSubring

/-- The degree of the residue extension. -/
def deg : ℕ := Module.finrank K v.ResidueField

/-- Finiteness of the residue extension. -/
class FiniteResidue : Prop where
  /-- The residue field is finite over the constants. -/
  finite : Module.Finite K v.ResidueField

/-- The height-one prime of the valuation ring. -/
def heightOneSpectrum : HeightOneSpectrum v.toValuationSubring :=
  IsDiscreteValuationRing.maximalIdeal v.toValuationSubring

@[simp]
theorem heightOneSpectrum_asIdeal :
    v.heightOneSpectrum.asIdeal = IsLocalRing.maximalIdeal v.toValuationSubring := rfl

/-- The normalized discrete valuation. -/
def adicValuation : Valuation F ℤᵐ⁰ :=
  v.heightOneSpectrum.valuation F

theorem adicValuation_ne_zero {f : F} (hf : f ≠ 0) : v.adicValuation f ≠ 0 :=
  (Valuation.ne_zero_iff v.adicValuation).2 hf

theorem mem_iff_adicValuation_le_one {f : F} :
    f ∈ v.toValuationSubring ↔ v.adicValuation f ≤ 1 := by
  constructor
  · exact fun h => v.heightOneSpectrum.valuation_le_one (⟨f, h⟩ : v.toValuationSubring)
  · intro h
    obtain ⟨a, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h
    exact a.property

theorem adicValuation_valuationSubring :
    v.adicValuation.valuationSubring = v.toValuationSubring := by
  apply SetLike.ext
  intro x
  exact (Valuation.mem_valuationSubring_iff _ _).trans v.mem_iff_adicValuation_le_one.symm

/-- A nontrivial integer-valued valuation has a principal valuation ring. -/
theorem principal_of_discrete {E : Type*} [Field E] (u : Valuation E ℤᵐ⁰)
    (h : u.valuationSubring ≠ ⊤) : IsPrincipalIdealRing u.valuationSubring := by
  have : u.IsNontrivial := by
    rw [ne_eq, Valuation.valuationSubring_eq_top_iff, not_not] at h
    exact h
  have : IsCyclic (MonoidWithZeroHom.valueGroup (.ofClass u)) :=
    Subgroup.isCyclic_of_le (show MonoidWithZeroHom.valueGroup (.ofClass u) ≤ ⊤ from le_top)
  exact u.valuationSubring_isPrincipalIdealRing

theorem isPrincipalIdealRing_comap_of_ne_top {E : Type*} [Field E] (ι : E →+* F)
    (hne : v.toValuationSubring.comap ι ≠ ⊤) :
    IsPrincipalIdealRing (v.toValuationSubring.comap ι) := by
  have ring : v.toValuationSubring.comap ι = (v.adicValuation.comap ι).valuationSubring :=
    SetLike.ext fun x => v.mem_iff_adicValuation_le_one (f := ι x)
  rw [ring] at hne ⊢
  exact principal_of_discrete _ hne

theorem exists_toValuationSubring_eq_comap_of_ne_top
    {K F K' F' : Type*} [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    (ι : F →+* F') (w : Place K' F')
    (hK : ∀ a : K, ι (algebraMap K F a) ∈ w.toValuationSubring)
    (hne : w.toValuationSubring.comap ι ≠ ⊤) :
    ∃ v : Place K F, v.toValuationSubring = w.toValuationSubring.comap ι := by
  let V := w.toValuationSubring.comap ι
  have principal : IsPrincipalIdealRing V := w.isPrincipalIdealRing_comap_of_ne_top ι hne
  exact ⟨⟨V, hK, hne, principal⟩, rfl⟩

theorem adicValuation_coe (a : v.toValuationSubring) :
    v.adicValuation (a : F) = v.heightOneSpectrum.intValuation a :=
  v.heightOneSpectrum.valuation_of_algebraMap (K := F) a

theorem adicValuation_coe_eq_one_iff (a : v.toValuationSubring) :
    v.adicValuation (a : F) = 1 ↔ IsUnit a := by
  rw [v.adicValuation_coe, HeightOneSpectrum.intValuation_eq_one_iff, v.heightOneSpectrum_asIdeal]
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem adicValuation_coe_irreducible {π : v.toValuationSubring} (hπ : Irreducible π) :
    v.adicValuation (π : F) = exp (-1 : ℤ) :=
  (v.adicValuation_coe π).trans (HeightOneSpectrum.intValuation_singleton _ hπ.ne_zero
    (by rw [v.heightOneSpectrum_asIdeal, hπ.maximalIdeal_eq]))

/-- The order of a function at the place. -/
def ord (f : F) : ℤ := -log (v.adicValuation f)

@[simp]
theorem ord_zero : v.ord (0 : F) = 0 := by simp only [ord, map_zero, log_zero, neg_zero]

@[simp]
theorem ord_one : v.ord (1 : F) = 0 := by simp only [ord, map_one, log_one, neg_zero]

theorem adicValuation_eq_exp_neg_ord {f : F} (hf : f ≠ 0) :
    v.adicValuation f = exp (-v.ord f) := by
  simpa only [ord, neg_neg] using (exp_log (v.adicValuation_ne_zero hf)).symm

theorem ord_mul {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    v.ord (f * g) = v.ord f + v.ord g := by
  unfold ord
  rw [map_mul, WithZero.log_mul (v.adicValuation_ne_zero hf) (v.adicValuation_ne_zero hg)]
  omega

theorem ord_zpow (f : F) (n : ℤ) : v.ord (f ^ n) = n * v.ord f := by
  unfold ord
  simp only [map_zpow₀, WithZero.log_zpow, smul_eq_mul, mul_neg]

theorem ord_inv (f : F) : v.ord f⁻¹ = -v.ord f := by
  simpa only [zpow_neg_one, neg_one_mul] using v.ord_zpow f (-1)

theorem ord_of_valuation {x : F} {n : ℤ} (h : v.adicValuation x = exp (-n)) :
    v.ord x = n := by
  rw [ord, h, WithZero.log_exp, neg_neg]

theorem ord_coe_unit (u : v.toValuationSubringˣ) :
    v.ord ((u : v.toValuationSubring) : F) = 0 := by
  apply v.ord_of_valuation
  rw [neg_zero, exp_zero]
  exact (v.adicValuation_coe_eq_one_iff _).mpr u.isUnit

theorem ord_coe_irreducible {π : v.toValuationSubring} (hπ : Irreducible π) :
    v.ord (π : F) = 1 :=
  v.ord_of_valuation (v.adicValuation_coe_irreducible hπ)

theorem ord_unit_smul_zpow (u : v.toValuationSubringˣ) {π : v.toValuationSubring}
    (hπ : Irreducible π) (n : ℤ) :
    v.ord (((u : v.toValuationSubring) : F) * ((π : F) ^ n)) = n := by
  have unit : ((u : v.toValuationSubring) : F) ≠ 0 := fun e => u.ne_zero (Subtype.ext e)
  have prime : (π : F) ≠ 0 := fun e => hπ.ne_zero (Subtype.ext e)
  simpa only [v.ord_coe_unit, v.ord_zpow, v.ord_coe_irreducible hπ, zero_add, mul_one]
    using v.ord_mul unit (zpow_ne_zero n prime)

theorem exists_unit_mul_zpow {f : F} (hf : f ≠ 0) {π : v.toValuationSubring}
    (hπ : Irreducible π) :
    ∃ u : v.toValuationSubringˣ,
      f = ((u : v.toValuationSubring) : F) * ((π : F) ^ (v.ord f)) := by
  let z := (π : F) ^ v.ord f
  have nz : z ≠ 0 := zpow_ne_zero _ (fun h => hπ.ne_zero (Subtype.ext h))
  have val : v.adicValuation (f / z) = 1 := by
    have same : v.ord z = v.ord f := by
      unfold z
      rw [v.ord_zpow, v.ord_coe_irreducible hπ, mul_one]
    rw [v.adicValuation_eq_exp_neg_ord (div_ne_zero hf nz), div_eq_mul_inv,
      v.ord_mul hf (inv_ne_zero nz), v.ord_inv, same, add_neg_cancel, neg_zero, exp_zero]
  let a : v.toValuationSubring := ⟨f / z, v.mem_iff_adicValuation_le_one.mpr val.le⟩
  have u := (v.adicValuation_coe_eq_one_iff a).mp val
  refine ⟨u.unit, ?_⟩
  rw [IsUnit.unit_spec]
  exact (div_mul_cancel₀ f nz).symm

section Transport
variable {L : Type*} [Field L]

/-- Restrict a field equivalence using just the membership equivalence. -/
def restrictRingIso (e : F ≃+* L) (A : ValuationSubring F) (B : ValuationSubring L)
    (mem : ∀ x : F, e x ∈ B ↔ x ∈ A) : A ≃+* B where
  toFun x := ⟨e x, (mem x).mpr x.property⟩
  invFun y := ⟨e.symm y, (mem _).mp (by rw [e.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_add' x y := Subtype.ext (e.map_add x y)
  map_mul' x y := Subtype.ext (e.map_mul x y)

variable [Algebra K L]

/-- Transport a place along a field equivalence preserving constants. -/
def transportTo (e : F ≃+* L) (scalars : ∀ a : K, e (algebraMap K F a) = algebraMap K L a)
    (B : ValuationSubring L) (mem : ∀ x : F, e x ∈ B ↔ x ∈ v.toValuationSubring) :
    Place K L where
  toValuationSubring := B
  algebraMap_mem' a := by rw [← scalars]; exact (mem _).mpr (v.algebraMap_mem' a)
  ne_top' := by
    intro h
    apply v.ne_top'
    apply top_unique
    intro x _
    exact (mem x).mp (by rw [h]; exact ValuationSubring.mem_top _)
  isPrincipalIdealRing' := by
    let iso := restrictRingIso e v.toValuationSubring B mem
    exact IsPrincipalIdealRing.of_surjective iso iso.surjective

theorem ord_transport (w : Place K L) (e : F ≃+* L)
    (r : v.toValuationSubring ≃+* w.toValuationSubring)
    (comm : ∀ a, (r a : L) = e (a : F)) (f : F) : w.ord (e f) = v.ord f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp only [map_zero, ord_zero]
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨u, fac⟩ := v.exists_unit_mul_zpow hf ht
  have unit : IsUnit (r (u : v.toValuationSubring)) := u.isUnit.map r
  have regular : w.ord (r (u : v.toValuationSubring) : L) = 0 := by
    rw [ord, (w.adicValuation_coe_eq_one_iff _).mpr unit, log_one, neg_zero]
  have prime := (MulEquiv.irreducible_iff r).mpr ht
  have nt : (r t : L) ≠ 0 := fun h => prime.ne_zero (Subtype.ext h)
  have nu : (r (u : v.toValuationSubring) : L) ≠ 0 := fun h => unit.ne_zero (Subtype.ext h)
  calc
    w.ord (e f) = w.ord ((r (u : v.toValuationSubring) : L) * (r t : L) ^ v.ord f) := by
      rw [comm, comm, ← map_zpow₀, ← map_mul, ← fac]
    _ = v.ord f := by
      rw [w.ord_mul nu (zpow_ne_zero _ nt), regular, zero_add, w.ord_zpow,
        w.ord_coe_irreducible prime, mul_one]

/-- The induced residue field equivalence. -/
def liftResidueIso (w : Place K L) (r : v.toValuationSubring ≃+* w.toValuationSubring)
    (base : ∀ a : K, r (algebraMap K v.toValuationSubring a) =
      algebraMap K w.toValuationSubring a) : v.ResidueField ≃ₐ[K] w.ResidueField :=
  AlgEquiv.ofCommutes (e := IsLocalRing.ResidueField.mapEquiv r) fun a => by
    change IsLocalRing.ResidueField.mapEquiv r (residue _ (algebraMap K v.toValuationSubring a)) =
      residue _ (algebraMap K w.toValuationSubring a)
    erw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue, base]

end Transport

end Place

namespace Place

open scoped Pointwise

variable {K F}
variable (σ : F ≃ₐ[K] F)

/-- Restrict a field automorphism to the corresponding transported valuation subring. -/
theorem mem_aut_image (A : ValuationSubring F) (x : F) :
    σ.toRingEquiv x ∈ (σ • A : ValuationSubring F) ↔ x ∈ A := by
  change σ • x ∈ (σ • A : ValuationSubring F) ↔ _
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]

/-- The action on valuation rings. -/
def smulRingEquiv (A : ValuationSubring F) : A ≃+* (σ • A : ValuationSubring F) :=
  restrictRingIso σ.toRingEquiv A _ (mem_aut_image σ A)

@[simp]
theorem coe_smulRingEquiv_apply (A : ValuationSubring F) (x : A) :
    ((smulRingEquiv σ A x : (σ • A : ValuationSubring F)) : F) = σ x := rfl

theorem _root_.ValuationSubring.pointwise_smul_top :
    σ • (⊤ : ValuationSubring F) = ⊤ := by
  apply top_unique
  intro x _
  exact ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.mpr
    (ValuationSubring.mem_top _)

instance : SMul (F ≃ₐ[K] F) (Place K F) where
  smul σ v := v.transportTo σ.toRingEquiv σ.commutes
    (σ • v.toValuationSubring) (mem_aut_image σ v.toValuationSubring)

variable (v : Place K F)

@[simp]
theorem smul_toValuationSubring : (σ • v).toValuationSubring = σ • v.toValuationSubring := rfl

instance : MulAction (F ≃ₐ[K] F) (Place K F) where
  one_smul v := Place.ext (one_smul (F ≃ₐ[K] F) v.toValuationSubring)
  mul_smul σ τ v := Place.ext (mul_smul σ τ v.toValuationSubring)

theorem ord_smul (f : F) : (σ • v).ord (σ f) = v.ord f :=
  v.ord_transport (σ • v) σ.toRingEquiv (smulRingEquiv σ v.toValuationSubring)
    (fun _ => rfl) f

/-- The induced action on residue fields over the constants. -/
def smulResidueAlgEquiv : v.ResidueField ≃ₐ[K] (σ • v).ResidueField :=
  v.liftResidueIso (σ • v) (smulRingEquiv σ v.toValuationSubring)
    (fun a => Subtype.ext (σ.commutes a))

@[simp]
theorem deg_smul : (σ • v).deg = v.deg :=
  ((smulResidueAlgEquiv σ v).toLinearEquiv.finrank_eq).symm

end Place

namespace Place

variable {K F}
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]

theorem primeValuation_proper (w : HeightOneSpectrum R) :
    (w.valuation F).valuationSubring ≠ ⊤ := by
  simp only [ne_eq, Valuation.valuationSubring_eq_top_iff, not_not]
  infer_instance

theorem isPrincipalIdealRing_valuationSubring (w : HeightOneSpectrum R) :
    IsPrincipalIdealRing ((w.valuation F).valuationSubring) :=
  principal_of_discrete _ (primeValuation_proper (F := F) w)

/-- The place corresponding to a height-one prime. -/
def ofHeightOneSpectrum [Algebra K R] [IsScalarTower K R F] (w : HeightOneSpectrum R) :
    Place K F := by
  refine ⟨_, ?_, primeValuation_proper (F := F) w, isPrincipalIdealRing_valuationSubring w⟩
  intro a
  change w.valuation F (algebraMap K F a) ≤ 1
  rw [IsScalarTower.algebraMap_apply K R F]
  exact w.valuation_le_one (algebraMap K R a)

@[simp]
theorem ofHeightOneSpectrum_toValuationSubring [Algebra K R] [IsScalarTower K R F]
    (w : HeightOneSpectrum R) :
    (ofHeightOneSpectrum (K := K) w).toValuationSubring = (w.valuation F).valuationSubring :=
  rfl

end Place

end AlgebraicCurve

end

end

namespace AlgebraicCurve.Place

open IsDedekindDomain WithZero IsLocalRing

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

theorem adicValuation_isRankOneDiscrete : v.adicValuation.IsRankOneDiscrete :=
  IsDiscreteValuationRing.isRankOneDiscrete v.toValuationSubring F

theorem trivial_of_valuation_ring (u : Valuation F ℤᵐ⁰)
    (ring : u.valuationSubring = v.toValuationSubring) : u.IsTrivialOn K := by
  apply Valuation.IsTrivialOn.of_le_one
  intro a
  rw [← Valuation.mem_valuationSubring_iff, ring]
  exact v.algebraMap_mem' a

theorem adicValuation_isTrivialOn : v.adicValuation.IsTrivialOn K :=
  v.trivial_of_valuation_ring _ v.adicValuation_valuationSubring

theorem valuation_algebraMap_eq_one {a : K} (ha : a ≠ 0) :
    v.toValuationSubring.valuation (algebraMap K F a) = 1 := by
  have : v.toValuationSubring.valuation.IsTrivialOn K := by
    apply Valuation.IsTrivialOn.of_le_one
    intro b
    exact (v.toValuationSubring.valuation_le_one_iff _).mpr (v.algebraMap_mem' b)
  exact Valuation.IsTrivialOn.eq_one _ ha

theorem exists_ord_eq_one : ∃ t : F, v.ord t = 1 := by
  obtain ⟨p, prime⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  exact ⟨(p : F), v.ord_of_valuation (v.adicValuation_coe_irreducible prime)⟩

theorem exists_ord_pos : ∃ f : F, f ≠ 0 ∧ 0 < v.ord f := by
  obtain ⟨x, hx⟩ := v.exists_ord_eq_one
  have pos : 0 < v.ord x := by rw [hx]; exact zero_lt_one
  exact ⟨x, fun e => (pos.ne (by rw [e, v.ord_zero])), pos⟩

/-- The valuation bound equivalent to an order cutoff, including the zero function.
The disjunction is necessary because the integer order of zero is set to zero. -/
theorem valuation_bound_iff (f : F) (n : ℤ) :
    v.adicValuation f ≤ exp (-n) ↔ f = 0 ∨ n ≤ v.ord f := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [map_zero]
    exact iff_of_true zero_le (.inl rfl)
  · rw [v.adicValuation_eq_exp_neg_ord hf, exp_le_exp, neg_le_neg_iff, or_iff_right hf]

theorem add_order_bound {f g : F} {n : ℤ}
    (hf : f = 0 ∨ n ≤ v.ord f) (hg : g = 0 ∨ n ≤ v.ord g) :
    f + g = 0 ∨ n ≤ v.ord (f + g) :=
  (v.valuation_bound_iff _ n).mp ((Valuation.map_add v.adicValuation f g).trans
    (max_le ((v.valuation_bound_iff _ n).mpr hf) ((v.valuation_bound_iff _ n).mpr hg)))

theorem min_ord_le_ord_add {f g : F} (_hf : f ≠ 0) (_hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (v.ord f) (v.ord g) ≤ v.ord (f + g) := by
  exact (v.add_order_bound (f := f) (g := g) (n := min (v.ord f) (v.ord g))
    (.inr (min_le_left _ _)) (.inr (min_le_right _ _))).resolve_left hfg

theorem ord_add_eq_of_lt {f g : F} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : v.ord f < v.ord g) : v.ord (f + g) = v.ord f := by
  have strict : v.adicValuation g < v.adicValuation f := by
    rw [v.adicValuation_eq_exp_neg_ord hg, v.adicValuation_eq_exp_neg_ord hf]
    exact lt_of_not_ge (fun e => h.not_ge (neg_le_neg_iff.mp (exp_le_exp.mp e)))
  exact congrArg (fun z => -WithZero.log z) (Valuation.map_add_eq_of_lt_left _ strict)

/-- Nonzero terms with distinct orders have sum order equal to the smaller order. -/
theorem ord_add_eq_min_of_ne {f g : F} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : v.ord f ≠ v.ord g) : v.ord (f + g) = min (v.ord f) (v.ord g) := by
  rcases lt_or_gt_of_ne h with hfg | hgf
  · rw [v.ord_add_eq_of_lt hf hg hfg, min_eq_left hfg.le]
  · rw [add_comm f g, v.ord_add_eq_of_lt hg hf hgf, min_eq_right hgf.le]

theorem ord_algebraMap (c : K) : v.ord (algebraMap K F c) = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [map_zero, ord_zero]
  have : v.adicValuation.IsTrivialOn K := v.adicValuation_isTrivialOn
  apply v.ord_of_valuation
  rw [neg_zero, exp_zero]
  exact Valuation.IsTrivialOn.eq_one c hc

/-- The valuation ring is exactly the cutoff at zero. -/
theorem integral_iff_order {f : F} :
    f ∈ v.toValuationSubring ↔ 0 ≤ v.ord f := by
  have bound := v.valuation_bound_iff f 0
  rw [neg_zero, exp_zero, ← v.mem_iff_adicValuation_le_one] at bound
  exact bound.trans ⟨fun h => h.elim (fun hz => by rw [hz, v.ord_zero]) id, Or.inr⟩

theorem ord_nonneg_of_mem {f : F} (hf : f ∈ v.toValuationSubring) :
    0 ≤ v.ord f := by
  exact v.integral_iff_order.mp hf

theorem ord_eq_zero_of_mem_of_inv_mem {f : F} (hf : f ∈ v.toValuationSubring)
    (hfi : f⁻¹ ∈ v.toValuationSubring) : v.ord f = 0 := by
  have h := v.ord_nonneg_of_mem hfi
  rw [v.ord_inv, neg_nonneg] at h
  exact le_antisymm h (v.ord_nonneg_of_mem hf)

theorem mem_iff_ord_nonneg {f : F} (_hf : f ≠ 0) :
    f ∈ v.toValuationSubring ↔ 0 ≤ v.ord f := by
  exact v.integral_iff_order

theorem mem_of_ord_nonneg {f : F} (hf : f ≠ 0) (h : 0 ≤ v.ord f) :
    f ∈ v.toValuationSubring :=
  (v.mem_iff_ord_nonneg hf).mpr h

/-- A nonzero element belongs to the comap valuation ring precisely when its image has
nonnegative order. -/
theorem mem_comap_iff_ord_nonneg {K F F' : Type*} [Field K] [Field F]
  [Field F'] [Algebra K F'] [Algebra F F'] {w : Place K F'} {f : F} (hf : f ≠ 0) :
    f ∈ w.toValuationSubring.comap (algebraMap F F') ↔
      0 ≤ w.ord (algebraMap F F' f) := by
  rw [ValuationSubring.mem_comap]
  exact w.mem_iff_ord_nonneg ((map_ne_zero (algebraMap F F')).mpr hf)


/-- Nonnegative order implies integrality, including the zero element. -/
theorem mem_toValuationSubring_of_ord_nonneg {f : F} (h : 0 ≤ v.ord f) :
    f ∈ v.toValuationSubring := by
  exact v.integral_iff_order.mpr h

/-- A place's valuation ring contains every element of the function field integral over it. -/
theorem mem_toValuationSubring_of_isIntegral {f : F}
    (hf : IsIntegral v.toValuationSubring f) : f ∈ v.toValuationSubring := by
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hf
  exact a.property

/-- Integrality over any family of local functions implies membership in the local ring. -/
theorem integral_over_local_generators {S : Set F}
    (localS : ∀ s ∈ S, s ∈ v.toValuationSubring) {x : F}
    (hx : IsIntegral (Algebra.adjoin K S) x) : x ∈ v.toValuationSubring := by
  let A : Subalgebra K F :=
    { v.toValuationSubring.toSubring.toSubsemiring with algebraMap_mem' := v.algebraMap_mem' }
  have incl : Algebra.adjoin K S ≤ A := Algebra.adjoin_le localS
  apply v.mem_toValuationSubring_of_isIntegral
  let i : Algebra.adjoin K S →+* v.toValuationSubring := (Subalgebra.inclusion incl).toRingHom
  exact IsIntegral.map_of_comp_eq i (RingHom.id F) (by ext a; rfl) hx

theorem mem_toValuationSubring_of_isIntegral_adjoin {j x : F} (hj : j ∈ v.toValuationSubring)
    (hx : IsIntegral (Algebra.adjoin K {j}) x) : x ∈ v.toValuationSubring :=
  v.integral_over_local_generators (S := {j}) (by simpa using hj) hx

theorem ord_eq_zero_of_isIntegral_adjoin {j x : F} (hj : j ∈ v.toValuationSubring)
    (hx : IsIntegral (Algebra.adjoin K {j}) x) (hx' : IsIntegral (Algebra.adjoin K {j}) x⁻¹) :
    v.ord x = 0 := by
  apply v.ord_eq_zero_of_mem_of_inv_mem
  · exact v.mem_toValuationSubring_of_isIntegral_adjoin hj hx
  · exact v.mem_toValuationSubring_of_isIntegral_adjoin hj hx'

theorem ord_nonneg_of_isIntegral_adjoin_of_ord_nonneg {j u : F}
    (hu : IsIntegral (Algebra.adjoin K {j}) u) (hj : 0 ≤ v.ord j) : 0 ≤ v.ord u :=
  v.integral_iff_order.mp (v.mem_toValuationSubring_of_isIntegral_adjoin
    (v.integral_iff_order.mpr hj) hu)

theorem mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos {f : F} (hf : f ∈ v.toValuationSubring) :
    (⟨f, hf⟩ : v.toValuationSubring) ∈ IsLocalRing.maximalIdeal v.toValuationSubring
      ↔ f = 0 ∨ 0 < v.ord f := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    ← v.adicValuation_coe_eq_one_iff]
  change v.adicValuation f ≠ 1 ↔ _
  rcases eq_or_ne f 0 with rfl | nz
  · exact iff_of_true (by rw [map_zero]; exact zero_ne_one) (.inl rfl)
  rw [or_iff_right nz, v.adicValuation_eq_exp_neg_ord nz, ← exp_zero]
  have hn := v.ord_nonneg_of_mem hf
  constructor
  · intro ne
    exact lt_of_le_of_ne hn (fun e => ne (by rw [← e, neg_zero]))
  · intro hp he
    have e := exp_le_exp.mp he.ge
    omega

/-- Membership in the maximal ideal of the local ring. -/
def VanishesAt (f : F) : Prop :=
  ∃ h : f ∈ v.toValuationSubring, (⟨f,
    h⟩ : v.toValuationSubring) ∈ maximalIdeal v.toValuationSubring

theorem vanishesAt_iff {f : F} : v.VanishesAt f ↔ f = 0 ∨ 0 < v.ord f := by
  unfold VanishesAt
  constructor
  · rintro ⟨mem, witness⟩
    exact (v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos mem).mp witness
  · intro h
    have hn : 0 ≤ v.ord f := h.elim (fun e => by rw [e, v.ord_zero]) (fun pos => pos.le)
    have mem := v.integral_iff_order.mpr hn
    exact ⟨mem, (v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos mem).mpr h⟩

theorem VanishesAt.of_mem_maximalIdeal {v : Place K F} {a : v.toValuationSubring}
    (ha : a ∈ maximalIdeal v.toValuationSubring) : v.VanishesAt (a : F) :=
  v.vanishesAt_iff.mpr ((v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos a.property).mp ha)

theorem ord_natCast (n : ℕ) : v.ord (n : F) = 0 := by
  simpa only [map_natCast] using v.ord_algebraMap (n : K)

theorem ord_smul_of_ne_zero {c : K} (hc : c ≠ 0) (x : F) : v.ord (c • x) = v.ord x := by
  by_cases hx : x = 0
  · simp only [hx, smul_zero, ord_zero]
  have nz := (map_ne_zero (algebraMap K F)).mpr hc
  simpa only [Algebra.smul_def, v.ord_algebraMap, zero_add] using v.ord_mul nz hx

theorem vanishes_iff_cutoff {f : F} : v.VanishesAt f ↔ f = 0 ∨ 1 ≤ v.ord f := by
  rw [v.vanishesAt_iff]
  exact or_congr Iff.rfl (by omega)

theorem VanishesAt.sub {v : Place K F} {f g : F}
    (hf : v.VanishesAt f) (hg : v.VanishesAt g) : v.VanishesAt (f - g) := by
  have minus : v.ord (-g) = v.ord g := by
    simpa only [neg_one_smul] using v.ord_smul_of_ne_zero (neg_ne_zero.mpr
      (one_ne_zero : (1 : K) ≠ 0)) g
  rw [sub_eq_add_neg, v.vanishes_iff_cutoff]
  apply v.add_order_bound (v.vanishes_iff_cutoff.mp hf)
  rw [neg_eq_zero, minus]
  exact v.vanishes_iff_cutoff.mp hg

/-- A lower bound for the orders of nonzero summands also bounds the order of a nonzero sum. -/
theorem eq_zero_or_le_ord_sum {ι : Type*} (s : Finset ι) (g : ι → F) (n : ℤ)
    (h : ∀ i ∈ s, g i = 0 ∨ n ≤ v.ord (g i)) : s.sum g = 0 ∨ n ≤ v.ord (s.sum g) := by
  apply (v.valuation_bound_iff _ n).mp
  exact v.adicValuation.map_sum_le fun i hi => (v.valuation_bound_iff _ n).mpr (h i hi)

/-- A linear combination of order one has a term of order one before scaling by its
coefficient, provided every nonzero input has positive order. -/
theorem exists_ord_eq_one_of_ord_sum_eq_one
    {ι : Type*} (s : Finset ι) (c : ι → K) (f : ι → F)
    (hf : ∀ i ∈ s, f i = 0 ∨ 1 ≤ v.ord (f i))
    (h : v.ord (∑ i ∈ s, algebraMap K F (c i) * f i) = 1) :
    ∃ i ∈ s, v.ord (f i) = 1 := by
  let term := fun i => algebraMap K F (c i) * f i
  have witness : ∃ i ∈ s, term i ≠ 0 ∧ v.ord (term i) < 2 := by
    by_contra! none
    have bound (i : ι) (hi : i ∈ s) : term i = 0 ∨ 2 ≤ v.ord (term i) :=
      or_iff_not_imp_left.mpr (none i hi)
    change v.ord (s.sum term) = 1 at h
    rcases v.eq_zero_or_le_ord_sum s term 2 bound with e | ge
    · rw [e, v.ord_zero] at h
      exact zero_ne_one h
    · omega
  obtain ⟨i, hi, nonzero, lt⟩ := witness
  have nc : c i ≠ 0 := by
    intro hz
    exact nonzero (by simp only [hz, map_zero, zero_mul, term])
  have nf : f i ≠ 0 := by
    intro hz
    exact nonzero (by simp only [hz, mul_zero, term])
  have lo := (hf i hi).resolve_left nf
  change v.ord (algebraMap K F (c i) * f i) < 2 at lt
  rw [← Algebra.smul_def, v.ord_smul_of_ne_zero nc] at lt
  exact ⟨i, hi, by omega⟩

end AlgebraicCurve.Place
