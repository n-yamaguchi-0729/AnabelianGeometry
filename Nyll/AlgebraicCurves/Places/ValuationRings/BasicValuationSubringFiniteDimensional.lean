/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.IsPrincipalIdealRing
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Recovering a place from its valuation ring -/

@[expose] public section

namespace AlgebraicCurve.Place

/-- Among valuation rings containing the constants, exactly the proper ones
represent a unique place of a finite extension of a simple function field. -/
theorem uniquePlace_iff_proper {K F : Type*} [Field K] [Field F] [Algebra K F]
    (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (A : ValuationSubring F) (constants : ∀ a : K, algebraMap K F a ∈ A) :
    (∃! v : Place K F, v.toValuationSubring = A) ↔ A ≠ ⊤ := by
  constructor
  · rintro ⟨v, rfl, _⟩
    exact v.ne_top'
  · intro proper
    let v : Place K F :=
      { toValuationSubring := A
        algebraMap_mem' := constants
        ne_top' := proper
        isPrincipalIdealRing' :=
          ValuationSubring.isPrincipalIdealRing_of_finiteDimensional_adjoin x A constants proper }
    exact ⟨v, rfl, fun w hw => Place.ext hw⟩

theorem exists_of_valuationSubring_of_finiteDimensional
    {K F : Type*} [Field K] [Field F] [Algebra K F] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (A : ValuationSubring F) (hAK : ∀ a : K, algebraMap K F a ∈ A) (hA : A ≠ ⊤) :
    ∃ v : AlgebraicCurve.Place K F, v.toValuationSubring = A :=
  ((uniquePlace_iff_proper x A hAK).mpr hA).exists

theorem exists_toValuationSubring_eq_comap_ringHom_of_finiteDimensional
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (φ : F →+* F') (w : ValuationSubring F') (hwK : ∀ a : K, φ (algebraMap K F a) ∈ w)
    (hwx : ∃ y : F, φ y ∉ w) : ∃ v : Place K F, v.toValuationSubring = w.comap φ := by
  obtain ⟨a, outside⟩ := hwx
  have proper : w.comap φ ≠ ⊤ := by
    intro eq
    apply outside
    change a ∈ w.comap φ
    rw [eq]
    exact ValuationSubring.mem_top a
  exact ((uniquePlace_iff_proper (K := K) x (w.comap φ) hwK).mpr proper).exists

/-- A map from a local ring has a centre on the curve if its image
contains the constants and some nonunit survives. -/
theorem exists_center_of_local_map
    {K F D : Type*} [Field K] [Field F] [Algebra K F] [CommRing D] [IsLocalRing D]
    (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (g : D →+* F) (constants : ∀ c : K, algebraMap K F c ∈ g.range)
    (survives : ∃ d, g d ≠ 0 ∧ ¬ IsUnit d) :
    ∃ Q : Place K F, (∀ a, g a ∈ Q.toValuationSubring) ∧
      ∀ a, g a ∈ Q.toValuationSubring.nonunits ↔ ¬ IsUnit a := by
  obtain ⟨d, nz, nonunit⟩ := survives
  obtain ⟨V, contains, localMap⟩ := IsLocalRing.exists_factor_valuationRing g
  let j := g.codRestrict V.toSubring contains
  have : IsLocalHom j := localMap
  have reflects (a : D) : g a ∈ V.nonunits ↔ ¬ IsUnit a := by
    change ((j a : V) : F) ∈ V.nonunits ↔ _
    erw [V.coe_mem_nonunits_iff, IsLocalRing.mem_maximalIdeal, map_mem_nonunits_iff j,
      mem_nonunits_iff]
  have inside (c : K) : algebraMap K F c ∈ V := by
    obtain ⟨a, e⟩ := constants c
    exact e ▸ contains a
  have proper : V ≠ ⊤ := by
    intro top
    have outside := (V.mem_nonunits_iff_or.mp ((reflects d).mpr nonunit)).resolve_left nz
    rw [top] at outside
    exact outside (ValuationSubring.mem_top _)
  obtain ⟨Q, same, _⟩ := (uniquePlace_iff_proper x V inside).mpr proper
  refine ⟨Q, ?_⟩
  rw [same]
  exact ⟨contains, reflects⟩

/-- A local subring with a nonzero nonunit is dominated by a place of the function field. -/
theorem exists_forall_mem_and_mem_nonunits_iff_not_isUnit_of_isLocalRing
    {K F : Type*} [Field K] [Field F] [Algebra K F] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (D : Subring F) [IsLocalRing D] (hK : ∀ a : K, algebraMap K F a ∈ D)
    (hD : ∃ d : D, d ≠ 0 ∧ ¬ IsUnit d) :
    ∃ Q : AlgebraicCurve.Place K F, (∀ d : F, d ∈ D → d ∈ Q.toValuationSubring) ∧
      ∀ d : D, ((d : F) ∈ Q.toValuationSubring.nonunits ↔ ¬ IsUnit d) := by
  obtain ⟨d, nz, nonunit⟩ := hD
  obtain ⟨Q, inside, reflects⟩ := exists_center_of_local_map (K := K) x D.subtype
    (fun a => ⟨⟨_, hK a⟩, rfl⟩) ⟨d, fun e => nz (Subtype.ext e), nonunit⟩
  exact ⟨Q, fun a ha => inside ⟨a, ha⟩, reflects⟩

end AlgebraicCurve.Place
