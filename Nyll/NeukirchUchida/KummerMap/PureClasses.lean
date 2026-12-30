/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.UnitClasses
public import Nyll.NeukirchUchida.KummerMap.Divisibility
public import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening
public import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.Data.Int.GCD

/-! # Kummer classes across purely inseparable extensions -/

@[expose] public section

namespace Nyll.NeukirchUchida.KummerMap

variable {F : Type*} [Field F] {m n : ℕ}

private theorem mem_of_pow_mem_of_order {G : Type*} [Group G] (S : Subgroup G)
    (x : G) (h : m.Coprime n) (hx : x ^ m ∈ S) (hn : x ^ n = 1) : x ∈ S := by
  have hg : x ^ Nat.gcd m n ∈ S := by
    rw [← zpow_natCast, Nat.gcd_eq_gcd_ab, zpow_add,
      zpow_mul x (m : ℤ) (Nat.gcdA m n), zpow_mul x (n : ℤ) (Nat.gcdB m n),
      zpow_natCast, zpow_natCast, hn, one_zpow, mul_one]
    exact S.zpow_mem hx _
  rwa [h.gcd_eq_one, pow_one] at hg

/-- Raising to a power prime to the exponent preserves and reflects membership
in every subgroup of the power classes. -/
theorem pow_mem_classes_iff (S : Subgroup (Classes n F)) (x : Classes n F)
    (h : m.Coprime n) : x ^ m ∈ S ↔ x ∈ S := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ S.pow_mem hx m⟩
  have hn : x ^ n = 1 := by
    obtain ⟨a, rfl⟩ := classOf_surjective n x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
  exact mem_of_pow_mem_of_order S x h hx hn

variable (K P : Type*) [Field K] [Field P] [Algebra K P]

/-- Extension of power classes along the structure map of a field extension. -/
def scalarClasses (n : ℕ) : Classes n K →* Classes n P :=
  let f := Units.map (algebraMap K P).toMonoidHom
  QuotientGroup.map _ _ f (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_pow f x n).symm⟩)

@[simp]
theorem scalarClasses_classOf (n : ℕ) (x : Kˣ) :
    scalarClasses K P n (classOf n x) =
      classOf n (Units.map (algebraMap K P).toMonoidHom x) := rfl

variable (p : ℕ) [ExpChar K p] [IsPurelyInseparable K P]

private theorem unit_power_mem_base (x : Pˣ) :
    ∃ (r : ℕ) (a : Kˣ), Units.map (algebraMap K P).toMonoidHom a = x ^ p ^ r := by
  obtain ⟨r, a, ha⟩ := IsPurelyInseparable.pow_mem K p (x : P)
  have h₀ : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact pow_ne_zero _ x.ne_zero ha.symm
  refine ⟨r, Units.mk0 a h₀, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val]
  exact ha

theorem scalarClasses_bijective (hn : p.Coprime n) :
    Function.Bijective (scalarClasses K P n) := by
  constructor
  · refine (injective_iff_map_eq_one _).mpr ?_
    intro z hz
    obtain ⟨x, rfl⟩ := classOf_surjective n z
    rw [scalarClasses_classOf] at hz
    obtain ⟨y, hy⟩ := (QuotientGroup.eq_one_iff _).mp hz
    let f := Units.map (algebraMap K P).toMonoidHom
    change y ^ n = f x at hy
    obtain ⟨r, a, ha⟩ := unit_power_mem_base K P p y
    have he : f (a ^ n) = f (x ^ p ^ r) := by
      rw [map_pow, map_pow, show f a = y ^ p ^ r from ha, pow_right_comm, hy]
    have hi : Function.Injective f := fun _ _ h ↦
      Units.ext ((algebraMap K P).injective (congrArg Units.val h))
    apply (pow_mem_classes_iff ⊥ _ (hn.pow_left r)).mp
    rw [← map_pow, ← hi he, Subgroup.mem_bot]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
  · intro z
    obtain ⟨x, rfl⟩ := classOf_surjective n z
    obtain ⟨r, a, ha⟩ := unit_power_mem_base K P p x
    apply (pow_mem_classes_iff (scalarClasses K P n).range _ (hn.pow_left r)).mp
    exact ⟨classOf n a, by rw [scalarClasses_classOf, ha, map_pow]⟩

/-- Purely inseparable extensions do not change prime-to-characteristic power classes. -/
noncomputable def pureEquiv (hn : p.Coprime n) : Classes n K ≃* Classes n P :=
  MulEquiv.ofBijective (scalarClasses K P n) (scalarClasses_bijective K P p hn)

@[simp]
theorem pureEquiv_classOf (hn : p.Coprime n) (x : Kˣ) :
    pureEquiv K P p hn (classOf n x) =
      classOf n (Units.map (algebraMap K P).toMonoidHom x) := rfl

/-- The inverse comparison, used to descend classes to the original field,
commutes with passage to smaller exponents. -/
theorem reduce_pureEquiv_symm (hm : p.Coprime m) (hn : p.Coprime n) (d : m ∣ n)
    (x : Classes n P) :
    reduce d ((pureEquiv K P p hn).symm x) = (pureEquiv K P p hm).symm (reduce d x) := by
  obtain ⟨z, rfl⟩ := (pureEquiv K P p hn).surjective x
  rw [MulEquiv.symm_apply_apply, MulEquiv.eq_symm_apply]
  obtain ⟨a, rfl⟩ := classOf_surjective n z
  rfl

/-- Extending along a purely inseparable extension identifies the two subgroups
of valuation unit classes. No rank assumption is needed. -/
theorem pureEquiv_mem_unitClasses_iff (hn : p.Coprime n) (U : ValuationSubring P)
    (x : Classes n K) :
    pureEquiv K P p hn x ∈ unitClasses U n ↔
      x ∈ unitClasses (U.comap (algebraMap K P)) n := by
  have h (a : Kˣ) :
      Units.map (algebraMap K P).toMonoidHom a ∈ U.unitGroup ↔
        a ∈ (U.comap (algebraMap K P)).unitGroup :=
    (U.valuation_comap_isEquiv (algebraMap K P)).eq_one_iff_eq_one
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨r, a, ha⟩ := unit_power_mem_base K P p y
    have hua := (h a).mp (ha.symm ▸ U.unitGroup.pow_mem hy (p ^ r))
    apply (pow_mem_classes_iff _ _ (hn.pow_left r)).mp
    refine ⟨a, hua, (pureEquiv K P p hn).injective ?_⟩
    rw [pureEquiv_classOf, ha, map_pow, he, map_pow]
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, (h a).mpr ha, rfl⟩

end Nyll.NeukirchUchida.KummerMap
