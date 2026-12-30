/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.FieldTheory.FrobeniusIndependence
public import Mathlib.Data.Finset.Lattice.Fold

/-! # Splitting monomial relations into Frobenius orbits -/

public section

universe u

open Finset

namespace GaloisCohomology

variable {Ω : Type u} {Ω' ι κ : Type*} [Field Ω] [Field Ω'] [Fintype ι] [Fintype κ]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) Ω'] [Infinite Ω']
    [Algebra.IsAlgebraic (ZMod p) Ω']

/-- A monomial relation splits into two relations when one block
belongs to a single Frobenius orbit and the other avoids it. -/
theorem prod_eq_one_of_separated_frobenius (e : Ω ≃+* Ω')
    (f : ι → Ω ≃+* Ω') (g : κ → Ω ≃+* Ω') (a : ι → ℤ) (c : κ → ℤ)
    (hf : ∀ i, SameFrobeniusOrbit p (f i) e) (hg : ∀ j, ¬SameFrobeniusOrbit p (g j) e)
    (h : ∀ x : Ω, x ≠ 0 → (∏ i, f i x ^ a i) * (∏ j, g j x ^ c j) = 1) :
    ∀ x : Ω, x ≠ 0 → (∏ i, f i x ^ a i) = 1 := by
  have hs : ∀ i, ∃ l r : ℕ, ∀ x, f i x ^ p ^ l = e x ^ p ^ r := hf
  choose l r he using hs
  let N := Finset.univ.sup l
  let R (i : ι) := r i + (N - l i)
  have hpow (i : ι) (x : Ω) : f i x ^ p ^ N = e x ^ p ^ R i := by
    have hl : l i ≤ N := Finset.le_sup (f := l) (Finset.mem_univ i)
    rw [show R i = r i + (N - l i) from rfl, pow_add, pow_mul, ← he i x,
      ← pow_mul, ← pow_add, Nat.add_sub_of_le hl]
  let b := ∑ i, a i * (p : ℤ) ^ R i
  have hprod (x : Ω) (hx : x ≠ 0) : (∏ i, f i x ^ a i) ^ p ^ N = e x ^ b := by
    dsimp only [b]
    rw [← Finset.prod_pow, zpow_sum_of_ne_zero ((map_ne_zero e).mpr hx)]
    apply Finset.prod_congr rfl
    intro i _
    rw [zpow_mul', ← Nat.cast_pow, zpow_natCast, ← hpow i x,
      ← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast]
  let G (j : κ) := e.symm.trans (g j)
  have hG (j : κ) : ¬SameFrobeniusOrbit p (G j) (RingEquiv.refl Ω') := by
    rintro ⟨u, v, huv⟩
    apply hg j
    refine ⟨u, v, fun x ↦ ?_⟩
    simpa only [G, RingEquiv.trans_apply, RingEquiv.symm_apply_apply,
      RingEquiv.refl_apply] using huv (e x)
  have hb : b = 0 := by
    apply eq_zero_of_separated_frobenius p G hG b (fun j ↦ c j * ((p ^ N : ℕ) : ℤ))
    intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx := (map_ne_zero e).mp hy
    have hw := congrArg (fun t : Ω' ↦ t ^ p ^ N) (h x hx)
    rw [mul_pow, one_pow, hprod x hx, ← Finset.prod_pow] at hw
    simpa only [G, RingEquiv.trans_apply, RingEquiv.symm_apply_apply, zpow_mul,
      zpow_natCast] using hw
  have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (ZMod p) Ω').injective p
  intro x hx
  apply iterateFrobenius_inj Ω' p N
  rw [map_one, iterateFrobenius_def, hprod x hx, hb, zpow_zero]

open scoped Classical in
/-- In a monomial relation among isomorphisms of infinite algebraic fields
over a finite field, the factors in each Frobenius orbit multiply to one. -/
theorem prod_eq_one_on_frobenius_orbit (e : Ω ≃+* Ω') (f : ι → Ω ≃+* Ω') (a : ι → ℤ)
    (h : ∀ x : Ω, x ≠ 0 → (∏ i, f i x ^ a i) = 1) :
    ∀ x : Ω, x ≠ 0 → (∏ i : {i // SameFrobeniusOrbit p (f i) e}, f i x ^ a i) = 1 := by
  let P (i : ι) := SameFrobeniusOrbit p (f i) e
  apply prod_eq_one_of_separated_frobenius p e
    (fun i : {i // P i} ↦ f i) (fun j : {i // ¬P i} ↦ f j)
    (fun i ↦ a i) (fun j ↦ a j) (fun i ↦ i.property) (fun j ↦ j.property)
  intro x hx
  exact (Fintype.prod_subtype_mul_prod_subtype P (fun i ↦ f i x ^ a i)).trans (h x hx)

/-- Every factor with nonzero exponent in a monomial relation has
another factor with nonzero exponent in its own Frobenius orbit. -/
theorem exists_other_in_frobenius_orbit (f : ι → Ω ≃+* Ω') (a : ι → ℤ)
    (h : ∀ x : Ω, x ≠ 0 → (∏ i, f i x ^ a i) = 1) (i : ι) (hi : a i ≠ 0) :
    ∃ j, j ≠ i ∧ a j ≠ 0 ∧ SameFrobeniusOrbit p (f j) (f i) := by
  classical
  by_contra! hn
  apply hi
  apply eq_zero_of_separated_frobenius (Ω := Ω') p (fun j : Empty ↦ Empty.elim j)
    (fun j ↦ Empty.elim j) (a i) (fun _ ↦ 0)
  intro y hy
  obtain ⟨x, rfl⟩ := (f i).surjective y
  rw [Fintype.prod_empty, mul_one]
  have hw := prod_eq_one_on_frobenius_orbit p (f i) f a h x ((map_ne_zero _).mp hy)
  let k : {j // SameFrobeniusOrbit p (f j) (f i)} := ⟨i, 0, 0, fun _ ↦ rfl⟩
  rw [Fintype.prod_eq_single k] at hw
  · exact hw
  intro j hj
  have hz : a j = 0 := by
    by_contra hne
    exact hn j (fun he ↦ hj (Subtype.ext he)) hne j.property
  rw [hz, zpow_zero]

end GaloisCohomology
