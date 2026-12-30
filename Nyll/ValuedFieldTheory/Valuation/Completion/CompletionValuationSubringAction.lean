/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Completion.DiscreteRingEquiv
public import Nyll.ValuedFieldTheory.Valuation.Completion.DiscreteValuedCompletion

/-! # Automorphisms of the completed valuation ring -/

@[expose] public section

noncomputable section

open Set Topology

namespace ValuationTheory.DiscreteValuationField.DVF

universe u v

variable {K : Type u} [Field K] (V : DVF.{u, v} K)

/-- The completed automorphism preserves integrality for the original
completed valuation. -/
theorem completionRingEquiv_mem_valuationSubring_iff
    (σ : K ≃+* K) (hσ : V.valuation.IsEquiv (V.valuation.comap σ.toRingHom)) :
    let w : _root_.Valuation V.valuation.Completion V.ValueGroup := Valued.v
    let τ := completionRingEquiv V V σ hσ
    ∀ x : V.valuation.Completion, τ x ∈ w.valuationSubring ↔ x ∈ w.valuationSubring := by
  intro w τ
  let C := V.valuation.Completion
  let O := w.valuationSubring
  let S : Set C := O
  let T : Set C := τ ⁻¹' S
  have hS : IsClopen S := Valued.isClopen_valuationSubring C
  have hτ : Continuous τ := UniformSpace.Completion.continuous_map
  have hT : IsClopen T := hS.preimage hτ
  have hclosed : IsClosed ((S ∩ T) ∪ (Sᶜ ∩ Tᶜ)) :=
    (hS.isClosed.inter hT.isClosed).union (hS.isOpen.isClosed_compl.inter hT.isOpen.isClosed_compl)
  let ι : WithVal V.valuation → C := fun x => x
  have hd : DenseRange ι := UniformSpace.Completion.denseRange_coe
  have hs : Set.range ι ⊆ (S ∩ T) ∪ (Sᶜ ∩ Tᶜ) := by
    rintro _ ⟨x, rfl⟩
    let a : K := WithVal.equiv V.valuation x
    have h : (ι x ∈ T) ↔ ι x ∈ S := by
      change w (τ (algebraMap K C a)) ≤ 1 ↔ w (algebraMap K C a) ≤ 1
      rw [show τ (algebraMap K C a) = algebraMap K C (σ a) from
        completionRingEquiv_algebraMap V V σ hσ a]
      rw [Valuation.completion_valuation_algebraMap, Valuation.completion_valuation_algebraMap]
      exact (hσ.le_one_iff_le_one (x := a)).symm
    by_cases hx : ι x ∈ S
    · exact Or.inl ⟨hx, h.mpr hx⟩
    · exact Or.inr ⟨hx, fun ht => hx (h.mp ht)⟩
  have hAll : Set.univ ⊆ (S ∩ T) ∪ (Sᶜ ∩ Tᶜ) :=
    hd.closure_range ▸ closure_minimal hs hclosed
  intro x
  rcases hAll (Set.mem_univ x) with ⟨hx, hτx⟩ | ⟨hx, hτx⟩
  · exact ⟨fun _ => hx, fun _ => hτx⟩
  · exact ⟨fun hz => (hτx hz).elim, fun hz => (hx hz).elim⟩

/-- Restrict the native completed automorphism to its actual valuation ring. -/
def completionValuationSubringEquiv
    (σ : K ≃+* K) (hσ : V.valuation.IsEquiv (V.valuation.comap σ.toRingHom)) :
    let w : _root_.Valuation V.valuation.Completion V.ValueGroup := Valued.v
    w.valuationSubring ≃+* w.valuationSubring := by
  intro w
  let τ := completionRingEquiv V V σ hσ
  let O := w.valuationSubring
  have h := completionRingEquiv_mem_valuationSubring_iff V σ hσ
  let f : O →+* O := (τ.toRingHom.comp O.subtype).codRestrict O.toSubring
    (fun x => (h x).mpr x.property)
  apply RingEquiv.ofBijective f
  constructor
  · intro x y he
    exact Subtype.ext (τ.injective (congrArg Subtype.val he))
  · intro y
    have hy : τ (τ.symm (y : V.valuation.Completion)) ∈ O :=
      (τ.apply_symm_apply _).symm ▸ y.property
    exact ⟨⟨τ.symm y, (h _).mp hy⟩, Subtype.ext (τ.apply_symm_apply _)⟩

/-- On the fraction field, restriction has the value of the completed map. -/
theorem completionValuationSubringEquiv_coe
    (σ : K ≃+* K) (hσ : V.valuation.IsEquiv (V.valuation.comap σ.toRingHom))
    (x : (Valued.v : _root_.Valuation V.valuation.Completion V.ValueGroup).valuationSubring) :
    (V.completionValuationSubringEquiv σ hσ x : V.valuation.Completion) =
      V.completionRingEquiv V σ hσ (x : V.valuation.Completion) := rfl

end ValuationTheory.DiscreteValuationField.DVF
