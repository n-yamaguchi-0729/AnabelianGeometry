/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Conjugacy
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.InertiaCharacterConjugation

/-! # Conjugation of a finite tame element up to wild inertia -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open RamificationTheory.HilbertRamification.ValuationSubring

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {U : ValuationSubring A}
    [FiniteDimensional K A]

private noncomputable def atFinite (K : Type*) [Field K] [Algebra K A]
    [FiniteDimensional K A] (U : ValuationSubring A) :
    U.inertiaSubgroup K →* valueTrivialInertiaGroup K U where
  toFun τ := ⟨τ, (valueTrivialInertiaGroup_eq_top_of_finite K U).symm ▸ Subgroup.mem_top _⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

local notation "χ" => MonoidHom.comp (valueTrivialInertiaCharacterHom K U) (atFinite K U)

private theorem wild_kernel {p : ℕ} [Fact p.Prime] [CharP (ResidueField U) p] :
    IsPGroup p (χ).ker := by
  have h := ramificationGroup_isPGroup_of_residueChar K U p
  apply h.of_injective (Subgroup.inclusion (show (χ).ker ≤ ramificationGroup K U from ?_))
    (Subgroup.inclusion_injective _)
  exact fun y hy ↦ (valueTrivialInertiaCharacterHom_mem_ker_iff K U (atFinite K U y)).mp hy

private theorem tame_conjugation (g : U.decompositionSubgroup K) (t : U.inertiaSubgroup K)
    {m q : ℕ} (ht : t ^ m = 1)
    (h : ∀ z : ResidueField U, z ^ m = 1 → residueAction K U g z = z ^ q) :
    (χ) (MulAut.conjNormal g t) = (χ) (t ^ q) := by
  rw [map_pow]
  apply QuotientGroup.monoidHom_ext
  apply QuotientGroup.monoidHom_ext
  apply MonoidHom.ext
  intro x
  let y := QuotientGroup.mk' (baseUnitValueClassSubgroup K U) (QuotientGroup.mk' U.unitGroup x)
  have hy : ((χ) t y) ^ m = 1 := by
    rw [← MonoidHom.pow_apply, ← map_pow, ht, map_one, MonoidHom.one_apply]
  have hu : (valueTrivialInertiaResidueUnitHom K U (atFinite K U t) x : ResidueField U) ^ m =
      1 := by
    rw [← Units.val_pow_eq_pow_val]
    exact congrArg Units.val hy
  change (χ) (MulAut.conjNormal g t) y = ((χ) t ^ q) y
  rw [MonoidHom.pow_apply]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  have hc := valueTrivialInertiaResidueUnitHom_conj K U g t x
  have hd := valueTrivialInertiaResidueUnitHom_decomposition_arg K U (atFinite K U t) g⁻¹
    (isOfFinOrder_of_finite _) x
  exact hc.trans ((congrArg (fun v ↦ residueAction K U g (v : (ResidueField U)ˣ)) hd).trans
    (h _ hu))

/-- The residue exponent describes conjugation up to a correction
inside the image of the original inertia group. -/
theorem finite_correction {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime] [CharP (ResidueField U) p]
    (hne : ℓ ≠ p) (g : U.decompositionSubgroup K) (t : U.inertiaSubgroup K)
    (R : Subgroup (U.inertiaSubgroup K)) (hr : t ∈ R) (hc : MulAut.conjNormal g t ∈ R)
    {n q : ℕ} (ht : t ^ ℓ ^ n = 1)
    (h : ∀ z : ResidueField U, z ^ ℓ ^ n = 1 → residueAction K U g z = z ^ q) :
    ∃ c ∈ R, c * MulAut.conjNormal g t * c⁻¹ = t ^ q := by
  obtain ⟨c, hr', -, he⟩ := conjugate_in_kernel hne (χ) wild_kernel R (R.pow_mem hr q) hc
    (tame_conjugation g t ht h).symm (n := n)
    (by rw [pow_right_comm, ht, one_pow]) (by rw [← map_pow, ht, map_one])
  exact ⟨c, hr', he⟩

private theorem primary_disjoint {G : Type*} [Group G] {x : G} {p ℓ n m : ℕ}
    (hc : ℓ.Coprime p) (hx : x ^ ℓ ^ n = 1) (hy : x ^ p ^ m = 1) : x = 1 :=
  orderOf_eq_one_iff.mp (Nat.dvd_one.mp
    ((hc.pow n m).gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx)
      (orderOf_dvd_of_pow_eq_one hy)))

variable {ℓ p : ℕ} [hℓ : Fact ℓ.Prime] [hp : Fact p.Prime] [CharP (ResidueField U) p]

/-- A residue exponent determines conjugation modulo the wild kernel. -/
theorem finite_residue_commutator (g : U.decompositionSubgroup K) (t : U.inertiaSubgroup K)
    {a : ℕ} (h : ∀ z : ResidueField U, residueAction K U g z = z ^ a) :
    ∃ m : ℕ, (MulAut.conjNormal g t * (t ^ a)⁻¹) ^ p ^ m = 1 := by
  have he : MulAut.conjNormal g t * (t ^ a)⁻¹ ∈ (χ).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    exact tame_conjugation g t (pow_orderOf_eq_one _) (fun z _ ↦ h z)
  obtain ⟨m, hm⟩ := wild_kernel (p := p) (U := U) (K := K) ⟨_, he⟩
  exact ⟨m, congrArg Subtype.val hm⟩

/-- A p-primary commutator forces agreement of the two exponents
modulo the full order of the given ℓ-primary inertia element. -/
theorem finite_commutator_test (hne : ℓ ≠ p) (g : U.decompositionSubgroup K)
    (t : U.inertiaSubgroup K) {n q m b : ℕ} (ht : t ^ ℓ ^ n = 1)
    (hc : (MulAut.conjNormal g t * (t ^ b)⁻¹) ^ p ^ m = 1)
    (h : ∀ z : ResidueField U, z ^ ℓ ^ n = 1 → residueAction K U g z = z ^ q) :
    t ^ q = t ^ b := by
  have hcop := (Nat.coprime_primes hℓ.out hp.out).mpr hne
  let a := t ^ q * (t ^ b)⁻¹
  have ha : a ^ ℓ ^ n = 1 := by
    unfold a
    rw [(((Commute.refl t).pow_left q).pow_right b).inv_right.mul_pow, inv_pow,
      pow_right_comm t q, pow_right_comm t b, ht, one_pow, one_pow, inv_one, mul_one]
  have hm : (χ) a ^ p ^ m = 1 := by
    have he := congrArg (χ) hc
    rw [map_pow, map_mul, tame_conjugation g t ht h, map_one] at he
    rwa [show a = t ^ q * (t ^ b)⁻¹ from rfl, map_mul]
  have hk : a ∈ (χ).ker := MonoidHom.mem_ker.mpr
    (primary_disjoint hcop (by rw [← map_pow, ha, map_one]) hm (n := n))
  obtain ⟨r, hr⟩ := wild_kernel (p := p) (U := U) (K := K) ⟨a, hk⟩
  exact mul_inv_eq_one.mp
    (primary_disjoint hcop ha (m := r) (congrArg Subtype.val hr))

end Nyll.NeukirchUchida.Positive
