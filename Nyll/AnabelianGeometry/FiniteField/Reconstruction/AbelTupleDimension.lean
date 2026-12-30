/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThinTuple
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTupleExchange

/-! # Dimension comparison for constructible sets with finite fibres -/

public section

namespace AlgebraicCurve.Constructible.CurveParameter

open Filter

universe u

variable {K X Y : Type u} [Field K] (c : CurveParameter K X) (d : CurveParameter K Y)
  {m n : ℕ}

/-- For a general first output coordinate, a general input is excluded. -/
theorem avoid_head (ex : c.exchanges d)
    {r : (Fin m → X) → (Fin (n + 1) → Y) → Prop}
    (hr : c.relationWith d r) (hf : ∀ P, {Q | r P Q}.Finite) :
    ∀ᶠ t in cofinite, ∀ᶠ P in tupleCofinite m, ¬∃ Q : Fin n → Y, r P (Fin.cons t Q) := by
  refine (c.swapTupleWith d ex (p := fun t P => ¬∃ Q : Fin n → Y, r P (Fin.cons t Q)) ?_).mpr ?_
  · intro I A _ _ x t P ht hP
    refine Family.compl (d.projectTuple (p := fun i Q => r (P i) (Fin.cons (t i) Q)) ?_)
    intro J B _ _ y v Q hv hQ
    exact hr _ _ (c.substTuple hP hv) (d.cons (d.subst ht hv) hQ)
  · refine Eventually.of_forall fun P =>
      ((hf P).image (fun Q => Q 0)).eventually_cofinite_notMem.mono ?_
    rintro t ht ⟨Q, hQ⟩
    exact ht ⟨Fin.cons t Q, hQ, Fin.cons_zero _ _⟩

/-- If the source has fewer coordinates than the target, the image of a constructible
relation with finite fibres misses a general tuple of the target. -/
theorem avoid_of_lt_with (ex : c.exchanges d)
    {r : (Fin m → X) → (Fin n → Y) → Prop}
    (hr : c.relationWith d r) (hlt : m < n) (hf : ∀ P, {Q | r P Q}.Finite) :
    ∀ᶠ Q in tupleCofinite n, ¬∃ P, r P Q := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact (Nat.lt_irrefl _ hlt).elim
    | succ n =>
      rw [eventually_tuple_succ]
      refine (c.avoid_head d ex hr hf).mono fun t ht => ?_
      rw [eventually_tuple_zero] at ht
      refine Eventually.of_forall ?_
      rintro Q ⟨P, hP⟩
      exact ht ⟨Q, Subsingleton.elim P Fin.elim0 ▸ hP⟩
  | succ m ih =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ hlt).elim
    | succ n =>
      rw [eventually_tuple_succ]
      refine (c.avoid_head d ex hr hf).mono fun t ht => ?_
      refine c.avoid_thin_projection d (r := fun P Q => r P (Fin.cons t Q)) ?_ ?_ ht ?_
      · intro I A _ _ x P Q hP hQ
        exact hr P _ hP (d.cons (d.fixed x t) hQ)
      · intro P
        exact (hf P).preimage (Fin.cons_right_injective (α := fun _ => Y) t).injOn
      · exact fun _ hs hsf => ih hs (Nat.lt_of_succ_lt_succ hlt) hsf

/-- In equal dimensions, a constructible relation with finite fibres over the source
takes a general domain to a general image. -/
theorem generic_image_with [Infinite X] (ex : d.exchanges c)
    {r : (Fin n → X) → (Fin n → Y) → Prop}
    (hr : c.relationWith d r) (hd : ∀ᶠ P in tupleCofinite n, ∃ Q, r P Q)
    (hf : ∀ Q, {P | r P Q}.Finite) :
    ∀ᶠ Q in tupleCofinite n, ∃ P, r P Q := by
  have hg := d.dichotomyTuple (p := fun Q => ∃ P, r P Q) (by
    intro I A _ _ x Q hQ
    refine c.projectTuple (p := fun i P => r P (Q i)) ?_
    intro J B _ _ y v P hv hP
    exact hr _ _ hP (d.substTuple hQ hv))
  rcases hg with hg | hg
  · exact hg
  exfalso
  cases n with
  | zero =>
    obtain ⟨P, Q, h⟩ := hd.exists
    rw [eventually_tuple_zero] at hg
    exact hg ⟨P, Subsingleton.elim Q Fin.elim0 ▸ h⟩
  | succ n =>
    have hn := d.avoid_thin_projection c (r := fun Q P => r P Q)
      (fun Q P hQ hP => hr P Q hP hQ) hf hg
      (fun s hs hsf => d.avoid_of_lt_with c ex hs (Nat.lt_succ_self n) hsf)
    obtain ⟨_, h, he⟩ := (hn.and hd).exists
    exact h he

theorem avoid_of_lt {r : (Fin m → X) → (Fin n → X) → Prop}
    (hr : c.relation r) (hlt : m < n) (hf : ∀ P, {Q | r P Q}.Finite) :
    ∀ᶠ Q in tupleCofinite n, ¬∃ P, r P Q :=
  c.avoid_of_lt_with c c.exchanges_self hr hlt hf

theorem generic_image [Infinite X] {r : (Fin n → X) → (Fin n → X) → Prop}
    (hr : c.relation r) (hd : ∀ᶠ P in tupleCofinite n, ∃ Q, r P Q)
    (hf : ∀ Q, {P | r P Q}.Finite) :
    ∀ᶠ Q in tupleCofinite n, ∃ P, r P Q :=
  c.generic_image_with c c.exchanges_self hr hd hf

end AlgebraicCurve.Constructible.CurveParameter
