/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CommonAffineCoefficientImage
public import Mathlib.RingTheory.Localization.InvSubmonoid

/-! # A common ring inverting the marked equation denominators -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.WeightFiltration

/-- Enlarge the common coefficient model once more to invert the actual
denominator of every marked matching polynomial system. -/
theorem exists_fg_overring_inverting_markedEquationDenominators
    (K : Type) [Field K] (T : Subalgebra ℤ K) (hT : T.FG)
    [IsFractionRing T K] {I : Type} [Finite I]
    (r : I → T) (hr : ∀ i, r i ≠ 0) :
    ∃ (S : Subalgebra ℤ K) (hTS : T ≤ S), S.FG ∧ IsFractionRing S K ∧
      let _ : Algebra T S := (Subalgebra.inclusion hTS).toRingHom.toAlgebra
      ∀ i, IsUnit (algebraMap T S (r i)) := by
  let A (i : I) := Localization.Away (r i)
  let toA (i : I) : A i →ₐ[T] K := IsLocalization.Away.liftAlgHom
    (S := A i) (f := Algebra.ofId T K) (r i)
    ((map_ne_zero_iff _ (IsFractionRing.injective T K)).mpr (hr i)).isUnit
  let : ∀ i, Algebra.FiniteType T (A i) := fun i =>
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (r i)) (A i)
  obtain ⟨S, hTS, hS, hFrac, h, _⟩ :=
    exists_fg_coefficientRing_containing_algebraImages K T hT A toA
  refine ⟨S, hTS, hS, hFrac, ?_⟩
  intro algTS i
  rw [← (h i).commutes (r i)]
  exact (IsLocalization.Away.algebraMap_isUnit (S := A i) (r i)).map (h i)

end AnabelianGeometry.WeightFiltration
