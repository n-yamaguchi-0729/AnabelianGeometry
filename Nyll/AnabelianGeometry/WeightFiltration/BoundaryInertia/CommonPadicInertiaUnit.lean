/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.BoundaryCommonCoefficient
public import Nyll.GaloisCohomology.ProfiniteIntegers.PadicInverseLimit

/-!
# One p-adic unit on every inertia parameter

An additive endomorphism of the p-adic integers is multiplication by its value at one. This
follows directly from the finite p-power residues and requires no continuity premise. The
actual diagonal boundary relation then supplies one unit for every corresponding inertia
map, rather than unrelated finite units.
-/

@[expose] public section

noncomputable section

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]

/-- Every additive endomorphism of the p-adic integers is scalar multiplication. -/
theorem addMonoidHom_apply_eq_mul_one (f : ℤ_[p] →+ ℤ_[p]) (x : ℤ_[p]) :
    f x = f 1 * x := by
  apply ext_of_toZModPow.mp
  intro n
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (appr_spec n x)
  have hx : x = (x.appr n : ℤ_[p]) + (p ^ n : ℕ) • y := by
    rw [nsmul_eq_mul, Nat.cast_pow]
    exact (sub_eq_iff_eq_add.mp hy).trans (add_comm _ _)
  have ha : f (x.appr n : ℤ_[p]) = (x.appr n : ℤ_[p]) * f 1 := by
    simpa only [nsmul_eq_mul, mul_one] using map_nsmul f (x.appr n) (1 : ℤ_[p])
  calc
    toZModPow n (f x) = toZModPow n (f (x.appr n : ℤ_[p])) := by
      conv_lhs => rw [hx]
      rw [map_add, map_nsmul, map_add, map_nsmul, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul, add_zero]
    _ = toZModPow n (f 1 * (x.appr n : ℤ_[p])) := by rw [ha, mul_comm]
    _ = toZModPow n (f 1 * x) := by
      conv_rhs => rw [hx]
      rw [map_mul, map_mul, map_add, map_nsmul, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul, add_zero]

/-- An additive p-adic automorphism determines one invertible p-adic scalar. -/
theorem exists_unit_mul_of_addEquiv (e : ℤ_[p] ≃+ ℤ_[p]) :
    ∃ u : ℤ_[p]ˣ, ∀ x : ℤ_[p], e x = (u : ℤ_[p]) * x := by
  have hinv : e 1 * e.symm 1 = 1 :=
    (addMonoidHom_apply_eq_mul_one e.toAddMonoidHom (e.symm 1)).symm.trans
      (e.apply_symm_apply 1)
  let u : ℤ_[p]ˣ :=
    { val := e 1
      inv := e.symm 1
      val_inv := hinv
      inv_val := (mul_comm _ _).trans hinv }
  exact ⟨u, addMonoidHom_apply_eq_mul_one e.toAddMonoidHom⟩

end PadicInt

namespace AnabelianGeometry.CuspidalInertia

/-- Range preservation and the actual diagonal boundary relation determine a single
p-adic unit on every inertia parameter. The parameter automorphisms and their
common scalar are conclusions, not additional inputs. -/
theorem exists_common_padic_unit_of_diagonal_relations
    {p : ℕ} [Fact p.Prime] {ι B C : Type*} [Fintype ι]
    [CommGroup B] [CommGroup C]
    (b : ι → Multiplicative ℤ_[p] →* B)
    (c : ι → Multiplicative ℤ_[p] →* C)
    (hb : ∀ i, Function.Injective (b i)) (hc : ∀ i, Function.Injective (c i))
    (α : B ≃* C)
    (hrange : ∀ i, (b i).range.map α.toMonoidHom = (c i).range)
    (hsource : ∀ t : Multiplicative ℤ_[p], (∏ i, b i t) = 1)
    (htarget : ∀ t : ι → Multiplicative ℤ_[p],
      (∏ i, c i (t i)) = 1 → ∀ i j, t i = t j)
    (i₀ : ι) :
    ∃ u : ℤ_[p]ˣ, ∀ (i : ι) (t : ℤ_[p]),
      α (b i (Multiplicative.ofAdd t)) =
        c i (Multiplicative.ofAdd ((u : ℤ_[p]) * t)) := by
  obtain ⟨β, hβ⟩ := exists_common_parameter_equiv_of_diagonal_relations
    b c hb hc α hrange hsource htarget i₀
  let e : ℤ_[p] ≃+ ℤ_[p] :=
    { toFun := fun x => (β (Multiplicative.ofAdd x)).toAdd
      invFun := fun x => (β.symm (Multiplicative.ofAdd x)).toAdd
      left_inv := β.left_inv
      right_inv := β.right_inv
      map_add' := β.map_mul }
  obtain ⟨u, hu⟩ := PadicInt.exists_unit_mul_of_addEquiv e
  refine ⟨u, ?_⟩
  intro i t
  exact (hβ i (Multiplicative.ofAdd t)).trans
    (congrArg (c i) (congrArg Multiplicative.ofAdd (hu t)))

end AnabelianGeometry.CuspidalInertia
