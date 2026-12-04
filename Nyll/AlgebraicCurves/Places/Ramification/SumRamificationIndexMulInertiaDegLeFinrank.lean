module

/-
Anthropic FLT upstream notice: Copyright 2026 Anthropic, PBC.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted Anthropic FLT source (pinned comparison revision):
https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/P2M/Sol/S_AlgebraicCurve_Place_sum_ramificationIndex_mul_inertiaDeg_le_finrank.lean
Upstream NOTICE: https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/NOTICE
Upstream per-file ATTRIBUTION (earlier FLT and Mathlib notices): https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/ATTRIBUTION.md

Local adaptation and maintenance: Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
AI assistance in local adaptation and maintenance: OpenAI Codex.
-/

public import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexEqRamificationIdxFiberCenter
public import Nyll.AlgebraicCurves.Places.Ramification.FiberCenterResidueComparison
public import Nyll.AlgebraicCurves.Places.Ramification.NegLogValuationFiberCenterEqOrd
public import Nyll.AlgebraicCurves.Places.Ramification.LeOrdIffMemPowFiberCenter
public import Nyll.AlgebraicCurves.Places.Orders.EqOrdAddHom
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDegFiberOver

/-!
# Place sum ramification Index mul inertia Deg le finrank
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_sum_ramificationIndex_mul_inertiaDeg_le_finrank

noncomputable section

open IsDedekindDomain WithZero IsLocalRing

namespace AlgebraicCurve
open _root_.AlgebraicCurve
open _root_.AlgebraicCurve

namespace Place
open _root_.AlgebraicCurve.Place
open _root_.AlgebraicCurve.Place

section Uniqueness

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (w : Place K F)

private theorem eq_ord_of_addHom_of_nonneg_iff (φ : F → ℤ)
    (hmul : ∀ x y, x ≠ 0 → y ≠ 0 → φ (x * y) = φ x + φ y)
    (hone : ∃ t, t ≠ 0 ∧ φ t = 1)
    (hiff : ∀ x, x ≠ 0 → (0 ≤ φ x ↔ x ∈ w.toValuationSubring))
    {x : F} (hx : x ≠ 0) : φ x = w.ord x :=
  _root_.AlgebraicCurve.Place.eq_ord_of_addHom_of_nonneg_iff w φ hmul hone hiff hx

end Uniqueness

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F']

section ValuationDictionary

variable {v : Place K F} {w : Place K F'}

private theorem ramificationIndex_eq_ramificationIdx_fiberCenter (hw : w.restrict F = v) :
    w.ramificationIndex F =
      (IsLocalRing.maximalIdeal v.toValuationSubring).ramificationIdx'
        (fiberCenter F' v hw).asIdeal :=
  _root_.AlgebraicCurve.Place.ramificationIndex_eq_ramificationIdx_fiberCenter v hw

end ValuationDictionary

section Assembly

variable (v : Place K F)

private theorem sum_ramificationIndex_mul_inertiaDeg_fiberOver :
    ∑ w ∈ v.fiberOver F', (w.ramificationIndex F : ℤ) * (w.inertiaDeg F : ℤ)
      = (Module.finrank F F' : ℤ) := by
  classical
  have hkey := Ideal.sum_ramification_inertia_eq_finrank
    (IsLocalRing.maximalIdeal v.toValuationSubring) (integralClosureAt F' v)
  rw [← IsFractionRing.finrank_eq v.toValuationSubring F (integralClosureAt F' v) F'] at hkey
  rw [← hkey]
  push_cast
  refine Finset.sum_bij
    (fun w hw => ⟨(fiberCenter F' v ((mem_fiberOver v).mp hw)).asIdeal,
      (fiberCenter F' v ((mem_fiberOver v).mp hw)).isPrime,
      fiberCenter_liesOver ((mem_fiberOver v).mp hw)⟩) ?_ ?_ ?_ ?_
  · intro w hw; exact Finset.mem_univ _
  · intro w hw w' hw' h
    exact eq_of_fiberCenter_eq ((mem_fiberOver v).mp hw) ((mem_fiberOver v).mp hw')
      (HeightOneSpectrum.ext (congrArg Subtype.val h))
  · intro P hP
    have hPne : P.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (maximalIdeal_ne_bot v) P.2
    let Q : HeightOneSpectrum (integralClosureAt F' v) := ⟨P.1, P.2.1, hPne⟩
    refine ⟨placeOfPrime Q, (mem_fiberOver v).mpr (restrict_placeOfPrime Q), ?_⟩
    apply Subtype.ext
    exact congrArg HeightOneSpectrum.asIdeal (fiberCenter_placeOfPrime Q)
  · intro w hw
    let hwv := (mem_fiberOver v).mp hw
    let Q := fiberCenter F' v hwv
    let : Q.asIdeal.IsPrime := Q.isPrime
    let : Q.asIdeal.LiesOver (IsLocalRing.maximalIdeal v.toValuationSubring) :=
      fiberCenter_liesOver hwv
    rw [ramificationIndex_eq_ramificationIdx_fiberCenter hwv,
      _root_.AlgebraicCurve.Place.inertiaDeg_eq_inertiaDeg_fiberCenter _ hwv,
      Ideal.ramificationIdx'_eq_ramificationIdx _ _ (maximalIdeal_ne_bot v)]

end Assembly

end Place

end AlgebraicCurve

end

open _root_.AlgebraicCurve

theorem _root_.AlgebraicCurve.Place.sum_ramificationIndex_mul_inertiaDeg_le_finrank {K F F' :
  Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower
  K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F'] (v : Place K F) (S : Finset (Place K
  F'))
    (hS : ∀ w ∈ S, w.restrict F = v) :
    ∑ w ∈ S, (w.ramificationIndex F : ℤ) * (w.inertiaDeg F : ℤ) ≤ (Module.finrank F F' : ℤ) :=
  le_of_le_of_eq
    (Finset.sum_le_sum_of_subset_of_nonneg (Place.subset_fiberOver_of_forall_restrict_eq v hS)
      (fun _ _ _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)))
    (Place.sum_ramificationIndex_mul_inertiaDeg_fiberOver v)
end AlgebraicCurves.Places.Proofs.Place_sum_ramificationIndex_mul_inertiaDeg_le_finrank
end ProofImplementation
