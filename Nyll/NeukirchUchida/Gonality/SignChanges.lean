/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gonality.Radicals

/-! # A single sign change at each branch point -/

public section

namespace Nyll.NeukirchUchida.Gonality

open AlgebraicCurve IntermediateField IsLocalRing Horizontal WithZero

namespace Radicals

variable {ι k F M A : Type*} [Field k] [Field F] [Field M] [Field A]
    [Algebra k F] [Algebra k M] [Algebra F M] [IsScalarTower k F M]
    [Algebra F A] [Algebra M A] [IsScalarTower F M A] [IsAlgClosure F A] [CharZero A]
    {w : Place k M} {U : ValuationSubring A} [CharZero (ResidueField U)]
    (r : Radicals k F M ι)

omit [IsAlgClosure F A] in
theorem fixes_other (he : (U.valuation.comap (algebraMap M A)).IsEquiv w.adicValuation)
    {i : ι} (ht : 0 < w.ord (r.parameter i)) (g : U.decompositionSubgroup F)
    (hg : g ∈ U.inertiaSubgroup F) (j : ι) (hne : j ≠ i) :
    g.val (r.roots A j) = r.roots A j := by
  have hu : U.valuation (r.roots A j) = 1 := by
    apply he.eq_one_iff_eq_one.mpr
    rw [w.adicValuation_eq_exp_neg_ord (r.y_ne j), r.ord_other ht hne, neg_zero, exp_zero]
  apply inertia_fixes_unit_radical F U hu (n := 2) _ g hg
  intro σ
  exact sq_eq_sq_iff_eq_or_eq_neg.mpr (r.signs σ j)

/-- Inertia contains an element moving the radical at the branch point.
It fixes all the others. -/
theorem inertia_flip (he : (U.valuation.comap (algebraMap M A)).IsEquiv w.adicValuation)
    {i : ι} (ht : 0 < w.ord (r.parameter i)) :
    ∃ g ∈ U.inertiaSubgroup F, Flips (r.roots A) i g.val := by
  by_contra! hn
  have hf (g : U.decompositionSubgroup F) (hg : g ∈ U.inertiaSubgroup F) :
      g.val (r.roots A i) = r.roots A i :=
    (r.signs g.val i).resolve_right (fun h ↦ hn g hg ⟨h, r.fixes_other he ht g hg⟩)
  have hd : w.ord (r.parameter i) ∣ w.ord (r.y i) :=
    ord_dvd_of_inertia he r.gen ht (r.y_ne i) hf
  have h := r.ord_sq w i
  have := Int.le_of_dvd (show 0 < w.ord (r.y i) by omega) hd
  omega

omit [Algebra k M] [IsScalarTower k F M] [IsAlgClosure F A] [CharZero A]
    [IsScalarTower F M A] in
private theorem flip_action {i : ι} {σ g : Gal(A/F)} (hs : Flips (r.roots A) i σ)
    (hg : Flips (r.roots A) i g)
    {x : A} (hx : ∀ g h : Gal(A/F), (∀ j, g (r.roots A j) = h (r.roots A j)) → g x = h x) :
    g x = σ x ∧ g (σ x) = x := by
  have h₁ := hg.1
  have h := hg.2
  have hu : g x = σ x := by
    apply hx
    intro j
    by_cases e : j = i
    · subst j; rw [h₁, hs.1]
    rw [h j e, hs.2 j e]
  have hv : g (σ x) = x := by
    apply hx (g * σ) 1
    intro j
    rw [AlgEquiv.mul_apply, AlgEquiv.one_apply]
    by_cases e : j = i
    · subst j; rw [hs.1, map_neg, h₁, neg_neg]
    rw [hs.2 j e, h j e]
  exact ⟨hu, hv⟩

omit [IsAlgClosure F A] in
private theorem inertia_sign (he : (U.valuation.comap (algebraMap M A)).IsEquiv w.adicValuation)
    {i : ι} (ht : 0 < w.ord (r.parameter i)) {σ : Gal(A/F)} (hs : Flips (r.roots A) i σ)
    {x : A} (hx : ∀ g h : Gal(A/F), (∀ j, g (r.roots A j) = h (r.roots A j)) → g x = h x)
    (g : U.decompositionSubgroup F) (hg : g ∈ U.inertiaSubgroup F) :
    g.val (x - σ x) = x - σ x ∨ g.val (x - σ x) = -(x - σ x) := by
  rw [map_sub]
  have h := r.fixes_other he ht g hg
  rcases r.signs g.val i with h₁ | h₁
  · have hg' (j) : g.val (r.roots A j) = r.roots A j := by
      by_cases e : j = i
      · exact e.symm ▸ h₁
      exact h j e
    have hu : g.val x = x := hx g.val 1 hg'
    have hv : g.val (σ x) = σ x := by
      apply hx (g.val * σ) σ
      intro j
      rcases r.signs σ j with hj | hj <;> rw [AlgEquiv.mul_apply, hj]
      · exact hg' j
      rw [map_neg, hg']
    exact .inl (by rw [hu, hv])
  obtain ⟨hu, hv⟩ := r.flip_action hs ⟨h₁, h⟩ hx
  exact .inr (by rw [hu, hv, neg_sub])

/-- The difference with the conjugate under a single sign change is
anti-invariant at its branch value. Its absolute order is at least half
the order of the parameter, even on a further ramified cover. -/
theorem order_difference (he : (U.valuation.comap (algebraMap M A)).IsEquiv w.adicValuation)
    {i : ι} (ht : 0 < w.ord (r.parameter i)) {σ : Gal(A/F)} (hs : Flips (r.roots A) i σ)
    {x : A} (hx : ∀ g h : Gal(A/F), (∀ j, g (r.roots A j) = h (r.roots A j)) → g x = h x)
    {f : M} (hf : f ≠ 0) (heq : algebraMap M A f = x - σ x) :
    w.ord (r.parameter i) ≤ 2 * |w.ord f| := by
  have hp (g : U.decompositionSubgroup F) (hg : g ∈ U.inertiaSubgroup F) :
      (g.val (algebraMap M A f)) ^ 2 = algebraMap M A f ^ 2 := by
    rw [heq]
    exact sq_eq_sq_iff_eq_or_eq_neg.mpr (r.inertia_sign he ht hs hx g hg)
  have hne : w.ord f ≠ 0 := by
    intro ho
    obtain ⟨g, hg, hgf⟩ := r.inertia_flip he ht
    have hu : U.valuation (algebraMap M A f) = 1 := by
      apply he.eq_one_iff_eq_one.mpr
      rw [w.adicValuation_eq_exp_neg_ord hf, ho, neg_zero, exp_zero]
    have hfix := fixed_radical_of_residue F U hu g (hp g hg) (fun a _ ↦ by
      rw [← residueAction_ker, MonoidHom.mem_ker] at hg
      exact DFunLike.congr_fun hg (residue U a))
    obtain ⟨h₁, h₂⟩ := r.flip_action hs hgf hx
    rw [heq, map_sub, h₁, h₂, ← neg_sub, CharZero.neg_eq_self_iff, ← heq] at hfix
    exact (map_ne_zero _).mpr hf hfix
  have hd := ord_dvd_of_inertia he r.gen ht (pow_ne_zero 2 hf) (fun g hg ↦ by
    rw [map_pow, map_pow, hp g hg])
  rw [_root_.sq, w.ord_mul hf hf, ← two_mul] at hd
  apply Int.le_of_dvd (mul_pos (by decide) (abs_pos.mpr hne))
  rcases le_total 0 (w.ord f) with h | h
  · rwa [abs_of_nonneg h]
  rwa [abs_of_nonpos h, mul_neg, dvd_neg]

end Radicals

end Nyll.NeukirchUchida.Gonality
