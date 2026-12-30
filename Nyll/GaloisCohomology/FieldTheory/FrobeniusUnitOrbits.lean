/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.FieldTheory.FrobeniusOrbits
public import Mathlib.Data.Fintype.BigOperators

/-! # Independence of a Frobenius component from the choice of a monomial -/

public section

universe u

open Finset

namespace GaloisCohomology

variable {Ω : Type u} {Ω' ι κ : Type*} [Field Ω] [Field Ω'] [Fintype ι] [Fintype κ]

open scoped Classical in
private theorem prod_subtype_sum {G : Type*} [CommMonoid G] (q : ι ⊕ κ → Prop)
    (z : ι ⊕ κ → G) :
    (∏ i : {i // q i}, z i) = (∏ i : {i // q (.inl i)}, z (.inl i)) *
      ∏ j : {j // q (.inr j)}, z (.inr j) := by
  let h : {i // q (.inl i)} ⊕ {j // q (.inr j)} ≃ {i // q i} :=
    { toFun := Sum.elim (fun i ↦ ⟨.inl i.val, i.property⟩) (fun j ↦ ⟨.inr j.val, j.property⟩)
      invFun := fun
        | ⟨.inl i, hi⟩ => .inl ⟨i, hi⟩
        | ⟨.inr j, hj⟩ => .inr ⟨j, hj⟩
      left_inv := by rintro (⟨i, hi⟩ | ⟨j, hj⟩) <;> rfl
      right_inv := by rintro ⟨i | j, hi⟩ <;> rfl }
  exact (h.prod_comp (fun i ↦ z i.val)).symm.trans
    (Fintype.prod_sum_type (fun i ↦ z (h i).val))

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) Ω'] [Infinite Ω']
    [Algebra.IsAlgebraic (ZMod p) Ω']

open scoped Classical in
/-- The unit-valued version of Frobenius-orbit independence. -/
theorem unit_prod_eq_one_on_frobenius_orbit (e : Ω ≃+* Ω') (g : ι → Ω ≃+* Ω') (a : ι → ℤ)
    (h : ∀ ζ : Ωˣ, (∏ i, Units.map (g i).toRingHom.toMonoidHom ζ ^ a i) = 1) :
    ∀ ζ : Ωˣ, (∏ i : {i // SameFrobeniusOrbit p (g i) e},
      Units.map (g i).toRingHom.toMonoidHom ζ ^ a i) = 1 := by
  have he (x : Ω) (hx : x ≠ 0) : (∏ i, g i x ^ a i) = 1 := by
    have hv := congrArg Units.val (h (Units.mk0 x hx))
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_one] at hv
    exact hv
  intro ζ
  apply Units.ext
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_one]
  exact prod_eq_one_on_frobenius_orbit p e g a he ζ.val ζ.ne_zero

open scoped Classical in
/-- Equal monomial characters have equal restrictions to the factors in
any prescribed Frobenius orbit. The two expressions can have unrelated
index sets, coefficients and repetitions. -/
theorem unit_prod_eq_on_frobenius_orbit (e : Ω ≃+* Ω')
    (g : ι → Ω ≃+* Ω') (a : ι → ℤ) (h : κ → Ω ≃+* Ω') (b : κ → ℤ)
    (he : ∀ ζ : Ωˣ, (∏ i, Units.map (g i).toRingHom.toMonoidHom ζ ^ a i) =
      ∏ j, Units.map (h j).toRingHom.toMonoidHom ζ ^ b j) (ζ : Ωˣ) :
    (∏ i : {i // SameFrobeniusOrbit p (g i) e}, Units.map (g i).toRingHom.toMonoidHom ζ ^ a i) =
      ∏ j : {j // SameFrobeniusOrbit p (h j) e},
        Units.map (h j).toRingHom.toMonoidHom ζ ^ b j := by
  let F := Sum.elim g h
  let A := Sum.elim a (fun j ↦ -b j)
  have hu (x : Ωˣ) : (∏ i, Units.map (F i).toRingHom.toMonoidHom x ^ A i) = 1 := by
    rw [Fintype.prod_sum_type]
    simp only [F, A, Sum.elim_inl, Sum.elim_inr, zpow_neg, Finset.prod_inv_distrib,
      he x, mul_inv_cancel]
  have hv := unit_prod_eq_one_on_frobenius_orbit p e F A hu ζ
  rw [prod_subtype_sum (fun i ↦ SameFrobeniusOrbit p (F i) e)
    (fun i ↦ Units.map (F i).toRingHom.toMonoidHom ζ ^ A i)] at hv
  apply mul_inv_eq_one.mp
  simp only [F, A, Sum.elim_inl, Sum.elim_inr, zpow_neg, Finset.prod_inv_distrib] at hv
  exact hv

end GaloisCohomology
