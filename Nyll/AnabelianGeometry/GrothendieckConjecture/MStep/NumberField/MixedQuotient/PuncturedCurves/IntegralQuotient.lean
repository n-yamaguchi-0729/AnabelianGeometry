/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.ReductionDescent
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Integral functions on a finite quotient

For the reduction argument in *Frobenius on coinvariants and cyclic towers
in metabelian geometry*, construct the integral lattice by pullback. The
divided translation difference still factors through the quotient because
multiplication by the prime is injective on integral values.
-/

public section

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- Descend a finite quotient using the integral coordinate functions on
the source. Only the pullbacks need to have bounded denominators. -/
theorem existsUnique_factor_of_integral_pullback
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {G B T : Type*} [AddCommGroup G] [AddCommGroup B] [AddCommGroup T] [Finite T]
    (red : G →+ B) (surj : Function.Surjective red) (q : G →+ T)
    (onto : Function.Surjective q) (D : Submodule ℤ_[p] (G → ℤ_[p]))
    (bounded : ∀ f : T → ℤ_[p], ∃ a : ℤ_[p], a ≠ 0 ∧ a • (f ∘ q) ∈ D)
    (congruent : ∀ x ∈ red.ker, ∀ f ∈ D, ∃ g ∈ D,
      ∀ y, f (y + x) - f y = (p : ℤ_[p]) * g y) :
    ∃! r : B →+ T, r.comp red = q := by
  classical
  let pull : (T → ℤ_[p]) →ₗ[ℤ_[p]] (G → ℤ_[p]) :=
    { toFun := fun f => f ∘ q
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L := D.comap pull
  apply existsUnique_factor_of_integral_translations hp red surj q L bounded
  have diff (x : G) (hx : x ∈ red.ker) (f : L) :
      ∃ g : L, ∀ t, f.val (t + q x) - f.val t = (p : ℤ_[p]) * g.val t := by
    obtain ⟨g, hg, he⟩ := congruent x hx (f.val ∘ q) f.property
    have eqn (y : G) : f.val (q y + q x) - f.val (q y) = (p : ℤ_[p]) * g y := by
      rw [← map_add]
      exact he y
    let h := g ∘ Function.surjInv onto
    have eh (t : T) : f.val (t + q x) - f.val t = (p : ℤ_[p]) * h t := by
      simpa only [h, Function.comp_apply, Function.surjInv_eq] using eqn (Function.surjInv onto t)
    refine ⟨⟨h, ?_⟩, eh⟩
    have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hq : pull h = g := by
      funext y
      exact mul_left_cancel₀ hp0 ((eh (q y)).symm.trans (eqn y))
    change pull h ∈ D
    exact hq.symm ▸ hg
  intro x hx
  let shift (z : G) (hz : z ∈ red.ker) (f : L) : L :=
    ⟨fun t => f.val (t + q z), by
      obtain ⟨g, hg⟩ := diff z hz f
      have e : (fun t => f.val (t + q z)) = (p : ℤ_[p]) • g.val + f.val := by
        funext t
        exact sub_eq_iff_eq_add.mp (hg t)
      rw [e]
      exact L.add_mem (L.smul_mem _ g.property) f.property⟩
  let S : L ≃ₗ[ℤ_[p]] L :=
    { toFun := shift x hx
      invFun := shift (-x) (red.ker.neg_mem hx)
      left_inv := by
        intro f
        apply Subtype.ext
        funext t
        change f.val (t + q (-x) + q x) = f.val t
        rw [map_neg, add_assoc, neg_add_cancel, add_zero]
      right_inv := by
        intro f
        apply Subtype.ext
        funext t
        change f.val (t + q x + q (-x)) = f.val t
        rw [map_neg, add_assoc, add_neg_cancel, add_zero]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨S, fun _ _ => rfl, fun f => ?_⟩
  obtain ⟨g, hg⟩ := diff x hx f
  exact ⟨g, Subtype.ext (funext hg)⟩


/-- At finite level, reduction identifies inertia coinvariants with the
special fibre when integral coordinates span the invariant functions and
translations in the reduction kernel are trivial modulo the prime. -/
theorem exists_coinvariants_equiv_of_integral_pullback
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {G B : Type*} [AddCommGroup G] [Finite G] [AddCommGroup B]
    {I : Type*} [Group I] [DistribMulAction I G]
    (red : G →+ B) (surj : Function.Surjective red)
    (invariant : ∀ (σ : I) (x : G), red (σ • x) = red x)
    (D : Submodule ℤ_[p] (G → ℤ_[p]))
    (bounded : ∀ f : G → ℤ_[p], (∀ (σ : I) (x : G), f (σ • x) = f x) →
      ∃ a : ℤ_[p], a ≠ 0 ∧ a • f ∈ D)
    (congruent : ∀ x ∈ red.ker, ∀ f ∈ D, ∃ g ∈ D,
      ∀ y, f (y + x) - f y = (p : ℤ_[p]) * g y) :
    let H := AddSubgroup.closure {z : G | ∃ (σ : I) (x : G), σ • x - x = z}
    ∃ e : G ⧸ H ≃+ B, ∀ x : G, e (QuotientAddGroup.mk' H x) = red x := by
  intro H
  let q := QuotientAddGroup.mk' H
  have hH : H ≤ red.ker := by
    apply (AddSubgroup.closure_le red.ker).mpr
    rintro _ ⟨σ, x, rfl⟩
    exact AddMonoidHom.mem_ker.mpr ((map_sub red _ _).trans (sub_eq_zero.mpr (invariant σ x)))
  have hq (σ : I) (x : G) : q (σ • x) = q x := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (QuotientAddGroup.eq_zero_iff (N := H) _).mpr
      (AddSubgroup.subset_closure ⟨σ, x, rfl⟩)
  obtain ⟨r, hr, _⟩ := existsUnique_factor_of_integral_pullback hp red surj q
    (QuotientAddGroup.mk'_surjective H) D
    (fun f => bounded (f ∘ q) (fun σ x => congrArg f (hq σ x))) congruent
  have eq : H = red.ker := by
    refine le_antisymm hH ?_
    intro x hx
    apply (QuotientAddGroup.eq_zero_iff (N := H) x).mp
    change q x = 0
    rw [← hr, AddMonoidHom.comp_apply, AddMonoidHom.mem_ker.mp hx, map_zero]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq eq).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective red surj), fun _ => rfl⟩

end AnabelianGeometry.ArithmeticIsomorphisms
