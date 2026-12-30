/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaGeneralMainPoints
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaCycleFamily
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelIndexedUpdate
import Mathlib.Tactic.FinCases

/-! # Generic transversality of the three main rows in arbitrary characteristic -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open Filter Constructible LSpace

universe u

variable {S : Type*} [DecidableEq S] {k : ℕ}

private theorem update_off_tuple {U T : Type*} (t : S → U) (i : S) (x : U)
    (b : T → S) (hb : ∀ j, b j ≠ i) : Function.update t i x ∘ b = t ∘ b :=
  funext fun j => Function.update_of_ne (hb j) _ _

private theorem update_triple {U : Type*} (a : Fin 3 → S) (ha : Function.Injective a)
    (t : S → U) (P Q R : U) :
    Function.update (Function.update (Function.update t (a 1) Q) (a 2) R) (a 0) P ∘ a =
      ![P, Q, R] := by
  funext j
  fin_cases j
  · exact Function.update_self _ _ _
  · change Function.update (Function.update (Function.update t (a 1) Q) (a 2) R) (a 0) P (a 1) = Q
    rw [Function.update_of_ne (ha.ne (by decide : (1 : Fin 3) ≠ 0)),
      Function.update_of_ne (ha.ne (by decide : (1 : Fin 3) ≠ 2)), Function.update_self]
  · change Function.update (Function.update (Function.update t (a 1) Q) (a 2) R) (a 0) P (a 2) = R
    rw [Function.update_of_ne (ha.ne (by decide : (2 : Fin 3) ≠ 0)), Function.update_self]

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [IsCurveOver K F] [Algebra.EssFiniteType K F] {W : Divisor K F}

omit [DecidableEq S] in
/-- General effective representatives are regular and reduced on every
specified list of distinct labels. -/
theorem eventually_main_reduced [Fintype S] (p : Place K F) (hk : k + 2 = genusFF K F)
    (b : Fin 3 → Fin (k + 1) → S) (hb : ∀ j, Function.Injective (b j)) :
    ∀ᶠ t : S → Place K F in indexedCofinite S, ∀ j, ReducedStar (tupleDivisor (t ∘ b j)) := by
  apply eventually_all.mpr
  intro j
  have hr : ∀ᶠ u : Fin (k + 1) → Place K F in tupleCofinite (k + 1),
      ReducedStar (tupleDivisor u) := by
    rw [show k + 1 = genusFF K F - 1 by omega]
    exact eventually_reducedStar_tuple p (by omega)
  exact eventually_indexed_subtuple p (b j) (hb j) (fun u hu =>
    (DivisorFamily.ordered_divisor p (t := u) hu).reduced_star p) hr

omit [DecidableEq S] in
/-- General independent head and tail labels give regular reduced rows
and a nonvanishing cyclic conormal determinant. -/
theorem eventually_main_transverse [Fintype S] (p : Place K F) (hw : IsCanonicalClass W)
    (hk : k + 2 = genusFF K F) (a : Fin 3 → S) (b : Fin 3 → Fin (k + 1) → S)
    (ha : Function.Injective a) (hb : ∀ j, Function.Injective (b j))
    (hd : ∀ j l r, b j r ≠ a l) (he : ∀ r, b 0 r ≠ b 2 0) :
    ∀ᶠ t : S → Place K F in indexedCofinite S,
      (∀ j, ReducedStar (tupleDivisor (t ∘ b j))) ∧
      ¬ IsCriticalCycle W (fun j => tupleDivisor (t ∘ b j)) (t ∘ a) := by
  classical
  let X (t : S → Place K F) (j : Fin 3) := tupleDivisor (t ∘ b j)
  let good (t : S → Place K F) := ∀ j, ReducedStar (X t j)
  let nc (t : S → Place K F) := ¬ IsCriticalCycle W (X t) (t ∘ a)
  have hgood : IndexedCondition good := by
    intro I A _ _ x t ht
    exact Family.all fun j =>
      (DivisorFamily.ordered_divisor p (t := fun i => t i ∘ b j)
        (fun r => ht (b j r))).reduced_star p
  have hnc : IndexedCondition nc := by
    intro I A _ _ x t ht
    exact (DivisorFamily.critical_cycle p W (D := fun i => X (t i)) (P := fun i => t i ∘ a)
      (fun j => DivisorFamily.ordered_divisor p (t := fun i => t i ∘ b j)
        (fun r => ht (b j r))) (fun j => ht (a j))).compl
  have hr : ∀ᶠ t in indexedCofinite S, good t := eventually_main_reduced p hk b hb
  refine hr.and ?_
  change ∀ᶠ t in indexedCofinite S, nc t
  let nc₀ (t : S → Place K F) := ∀ᶠ P in cofinite, nc (Function.update t (a 0) P)
  have h₀ : IndexedCondition nc₀ := hnc.generalize_update p (a 0)
  let nc₂ (t : S → Place K F) := ∀ᶠ P in cofinite, nc₀ (Function.update t (a 2) P)
  have h₂ : IndexedCondition nc₂ := h₀.generalize_update p (a 2)
  let nc₁ (t : S → Place K F) := ∀ᶠ P in cofinite, nc₂ (Function.update t (a 1) P)
  have h₁ : IndexedCondition nc₁ := h₂.generalize_update p (a 1)
  rw [← hnc.eventually_update_iff p (a 0), ← h₀.eventually_update_iff p (a 2),
    ← h₂.eventually_update_iff p (a 1), ← h₁.eventually_update_iff p (b 2 0)]
  refine (hr.and ((hgood.eventually_update_iff p (b 2 0)).mpr hr)).mono ?_
  rintro t ⟨ht, hz⟩
  obtain ⟨α, hα⟩ := (ht 0).1.exists_gaussSection p hw
  refine (hz.and (eventually_evalAtPoint_ne_zero hα.1)).mono ?_
  rintro Z ⟨hZ, hne⟩
  let u := Function.update t (b 2 0) Z
  have hα' : IsGaussSection (tupleDivisor (u ∘ b 0)) α := by
    rw [update_off_tuple t (b 2 0) Z (b 0) he]
    exact hα
  have hne' : evalAtPoint W ((u ∘ b 2) 0) α ≠ 0 := by
    rw [Function.comp_apply, show u (b 2 0) = Z from Function.update_self _ _ _]
    exact hne
  have hX (t : S → Place K F) (j : Fin 3) (Q : Place K F) :
      X (Function.update t (a j) Q) = X t := by
    funext l
    unfold X
    rw [update_off_tuple _ _ _ _ (hd l j)]
  have hg := eventually_noncritical_of_tail p hw (t := fun l => u ∘ b l) hZ hα' hne'
  refine hg.mono fun Q hQ => hQ.mono fun R hR => hR.mono fun P hP => ?_
  change nc (Function.update (Function.update (Function.update u (a 1) Q) (a 2) R) (a 0) P)
  unfold nc
  rw [hX, hX, hX, update_triple a ha]
  exact hP

end AlgebraicCurve.Divisor.ThetaCycle
