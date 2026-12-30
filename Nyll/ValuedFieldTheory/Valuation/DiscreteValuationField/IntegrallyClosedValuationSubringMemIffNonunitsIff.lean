/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Localization.AsSubring
import StacksFrontier.RingTheory.UniqueFactorizationDomain.HeightOneOrders

/-! # The valuation subring at a height-one prime of a normal Noetherian domain -/

@[expose] public section

open IsLocalRing

theorem IsIntegrallyClosed.exists_valuationSubring_mem_iff_and_nonunits_iff_of_height_eq_one
    {C K : Type*} [CommRing C] [IsDomain C] [IsNoetherianRing C] [IsIntegrallyClosed C]
    [Field K] [Algebra C K] [IsFractionRing C K]
    (P : Ideal C) [P.IsPrime] (hP : P.height = 1) :
    ∃ V : ValuationSubring K,
      (∀ x : K, x ∈ V ↔ ∃ c s : C, s ∉ P ∧ x * algebraMap C K s = algebraMap C K c) ∧
      (∀ c : C, algebraMap C K c ∈ V) ∧
      (∀ c : C, algebraMap C K c ∈ V.nonunits ↔ c ∈ P) ∧
      (∀ ϖ : C, ϖ ∈ P →
        ((∀ f : K, f ∈ V.nonunits → ∃ g : K, g ∈ V ∧ f = algebraMap C K ϖ * g) ↔
          IsLocalRing.maximalIdeal (Localization.AtPrime P) =
            Ideal.span {algebraMap C (Localization.AtPrime P) ϖ})) ∧
      ∃ ι : IsLocalRing.ResidueField ↥V ≃+* P.ResidueField,
        ∀ (c : C) (hc : algebraMap C K c ∈ V),
          ι (IsLocalRing.residue ↥V ⟨algebraMap C K c, hc⟩) = algebraMap C P.ResidueField c := by
  let D : Subalgebra C K := Localization.subalgebra.ofField K P.primeCompl
    P.primeCompl_le_nonZeroDivisors
  let : IsLocalization.AtPrime D P := Localization.subalgebra.isLocalization_ofField K _ _
  let : IsLocalRing D := IsLocalization.AtPrime.isLocalRing D P
  let : IsDiscreteValuationRing D :=
    Stacks.RingTheory.HeightOneOrders.isDiscreteValuationRing_of_height_eq_one P hP D
  let V : ValuationSubring K := .ofSubring D.toSubring fun x ↦
    (ValuationRing.isInteger_or_isInteger D x).imp
      (fun ⟨d, hd⟩ ↦ hd ▸ d.property) (fun ⟨d, hd⟩ ↦ hd ▸ d.property)
  let e : D ≃ₐ[C] Localization.AtPrime P := IsLocalization.algEquiv P.primeCompl D _
  have hnon (a : D) : (a : K) ∈ V.nonunits ↔ a ∈ maximalIdeal D :=
    ValuationSubring.coe_mem_nonunits_iff (A := V) (a := a)
  refine ⟨V, ?_, D.algebraMap_mem, ?_, ?_, ?_⟩
  · intro x
    change x ∈ D ↔ _
    constructor
    · intro hx
      obtain ⟨⟨c, s⟩, heq⟩ := IsLocalization.surj P.primeCompl (⟨x, hx⟩ : D)
      exact ⟨c, s, s.property, congrArg Subtype.val heq⟩
    · rintro ⟨c, s, hs, heq⟩
      have hs0 : algebraMap C K s ≠ 0 := by
        simpa only [map_zero] using
          (IsFractionRing.injective C K).ne (fun h : s = 0 ↦ hs (h.symm ▸ P.zero_mem))
      let den : P.primeCompl := ⟨s, hs⟩
      let z := IsLocalization.mk' D c den
      have hz : (z : K) * algebraMap C K s = algebraMap C K c :=
        congrArg Subtype.val (IsLocalization.mk'_spec D c den)
      rw [mul_right_cancel₀ hs0 (heq.trans hz.symm)]
      exact z.property
  · intro c
    exact (hnon (algebraMap C D c)).trans (IsLocalization.AtPrime.to_map_mem_maximal_iff D P c)
  · intro t ht
    have hnon' (a : D) : (a : K) ∈ V.nonunits ↔ e a ∈ maximalIdeal (Localization.AtPrime P) := by
      rw [hnon]
      change a ∈ maximalIdeal D ↔ a ∈ (maximalIdeal (Localization.AtPrime P)).comap e.toRingHom
      have : IsLocalHom e.toRingEquiv.toRingHom := IsLocalHom.of_surjective _ e.surjective
      rw [IsLocalRing.maximalIdeal_comap]
    have hmul (a b : D) :
        e a = algebraMap C (Localization.AtPrime P) t * e b ↔
          (a : K) = algebraMap C K t * b := by
      rw [← e.commutes, ← map_mul, e.injective.eq_iff]
      exact Subtype.ext_iff
    constructor
    · intro hgen
      apply le_antisymm
      · intro a ha
        obtain ⟨x, rfl⟩ := e.surjective a
        obtain ⟨y, hy, hxy⟩ := hgen x ((hnon' x).mpr ha)
        exact Ideal.mem_span_singleton.mpr ⟨e ⟨y, hy⟩, (hmul x ⟨y, hy⟩).mpr hxy⟩
      · exact (Ideal.span_singleton_le_iff_mem _).mpr
          ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ P t).mpr ht)
    · intro hgen x hx
      let a : D := ⟨x, V.nonunits_subset hx⟩
      have ha := (hnon' a).mp hx
      rw [hgen] at ha
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
      obtain ⟨y, rfl⟩ := e.surjective b
      exact ⟨y, y.property, (hmul a y).mp hb⟩
  · let eV : ↥V ≃+* Localization.AtPrime P := e.toRingEquiv
    refine ⟨IsLocalRing.ResidueField.mapEquiv eV, ?_⟩
    intro c hc
    rw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
    change residue (Localization.AtPrime P) (e (algebraMap C D c)) =
      residue (Localization.AtPrime P) (algebraMap C (Localization.AtPrime P) c)
    rw [e.commutes]
