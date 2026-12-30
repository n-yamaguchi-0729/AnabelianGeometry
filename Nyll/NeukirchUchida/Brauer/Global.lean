/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Brauer.Restriction
public import Nyll.NeukirchUchida.Detection.Arithmetic
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Brauer.LocalizationInjective
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Brauer.ComplexPlace

/-! # Detecting a global class at finitely many finite places -/

public section

namespace Nyll.NeukirchUchida.Detection

open ClassFieldTheory.Brauer NumberField IsDedekindDomain

universe u

/-- Every nontrivial class at a totally complex level is detected by a
finite completion. The detecting set works for all compatible embeddings. -/
theorem numberDetection {p : ℕ} [NeZero p] (K : Type u) [Field K] [NumberField K]
    [IsTotallyComplex K] (h : ∃ ζ : Kˣ, IsPrimitiveRoot ζ p) : NumberDetection p K := by
  classical
  obtain ⟨ζ, hζ⟩ := h
  intro c hc
  obtain ⟨x, hx⟩ := hc.brauer hζ
  obtain ⟨S, hS⟩ := finitePlaceRestriction_hasFiniteSupport x
  let s := S.filter fun v ↦ finitePlaceRestriction K v x ≠ 0
  have mem (v) : v ∈ s ↔ finitePlaceRestriction K v x ≠ 0 := by
    unfold s
    rw [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hn ↦ Classical.byContradiction (fun h ↦ hn (hS v h))
  refine ⟨s, fun hn ↦ ?_, ?_⟩
  · by_contra he
    apply hn
    apply hx.zero_iff.mp
    apply localization_injective K
    rw [map_zero]
    apply DirectSum.ext
    intro v
    rw [localization_apply, DirectSum.zero_apply]
    cases v with
    | inl v =>
      exact Classical.byContradiction fun h ↦ he ⟨v, (mem v).mpr h⟩
    | inr v =>
      change infinitePlaceRestriction K v x = 0
      rw [infinitePlaceRestriction_eq_zero_of_isComplex (IsTotallyComplex.isComplex v)]
      rfl
  intro v F T j r hj hr
  rw [mem]
  exact (hx.restrict (algebraMap K (v.adicCompletion K)) j r hj hr hc).zero_iff.not

end Nyll.NeukirchUchida.Detection
