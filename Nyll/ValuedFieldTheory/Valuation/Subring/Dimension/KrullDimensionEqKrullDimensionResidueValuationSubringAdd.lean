/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Subring.Residue.ResidueValuationSubring
import StacksFrontier.Order.HeightCoheight
import StacksFrontier.RingTheory.Spectrum.Prime.LocalDimension

/-!
# Dimension at a coarsening of a valuation

Measure dimension in the linearly ordered set of overrings. The selected
overring has height equal to the dimension of the residue valuation and
coheight equal to its own dimension.
-/

@[expose] public section

namespace ValuationSubring

open Order

private theorem dimension_split {α : Type*} [LinearOrder α] (a : α) :
    krullDim α = (height a : WithBot ℕ∞) + (coheight a : WithBot ℕ∞) := by
  refine le_antisymm ?_ (height_add_coheight_le_krullDim a)
  have bound (n : ℕ) (x : α) (hx : a ≤ x) (hn : n ≤ height x) :
      (n : ℕ∞) + coheight x ≤ height a + coheight a := by
    induction n generalizing x with
    | zero =>
      rw [Nat.cast_zero, zero_add]
      exact (coheight_anti hx).trans le_add_self
    | succ n ih =>
      rcases hx.eq_or_lt with rfl | hax
      · exact add_le_add hn le_rfl
      have hlt : (n : ℕ∞) < height x := lt_of_lt_of_le
        (by exact_mod_cast Nat.lt_succ_self n) hn
      have witness : ∃ y < x, (n : ℕ∞) ≤ height y := by
        by_contra h
        exact hlt.not_ge (height_le_coe_iff.mpr fun y hy ↦
          lt_of_not_ge fun hn ↦ h ⟨y, hy, hn⟩)
      obtain ⟨y, hy, hyn⟩ := witness
      rw [Nat.cast_succ, add_assoc, add_comm 1]
      rcases le_total a y with hay | hya
      · exact (add_le_add le_rfl (coheight_add_one_le hy)).trans (ih y hay hyn)
      · exact add_le_add (hyn.trans (height_mono hya)) (coheight_add_one_le hax)
  rw [krullDim_eq_iSup_height, ← WithBot.coe_add]
  refine iSup_le fun x ↦ WithBot.coe_mono ?_
  rcases le_total x a with hx | hx
  · exact (height_mono hx).trans le_self_add
  rw [← ENat.forall_natCast_le_iff_le]
  exact fun n hn ↦ le_self_add.trans (bound n x hx hn)

section

variable {L : Type*} [Field L] (A S : ValuationSubring L) (h : A ≤ S)

/-- Dimension is the supremum of lengths of chains of valuation overrings. -/
theorem overring_dimension :
    ringKrullDim A = krullDim {T : ValuationSubring L // A ≤ T} := by
  change krullDim (PrimeSpectrum A) = _
  conv_lhs => rw [← krullDim_orderDual]
  exact krullDim_eq_of_orderIso A.primeSpectrumOrderEquiv

private theorem residue_height :
    ringKrullDim (A.residueValuationSubring S h) =
      (height (⟨S, h⟩ : {T : ValuationSubring L // A ≤ T}) : WithBot ℕ∞) := by
  let x : {T : ValuationSubring L // A ≤ T} := ⟨S, h⟩
  let q : PrimeSpectrum A := ⟨A.idealOfLE S h, inferInstance⟩
  have he : coheight q = height x :=
    (height_orderIso A.primeSpectrumOrderEquiv.symm x)
  change _ = (height x : WithBot ℕ∞)
  rw [← he, coheight_eq_krullDim_Ici, ← Stacks.Spectrum.LocalDimension.zeroLocus_asIdeal]
  exact krullDim_eq_of_orderIso
    (Ideal.primeSpectrumOrderIsoZeroLocusOfSurj (A.toResidueValuationSubring S h)
      (A.toResidueValuationSubring_surjective S h) (A.ker_toResidueValuationSubring S h))

end

theorem ringKrullDim_eq_ringKrullDim_residueValuationSubring_add
    {L : Type*} [Field L] (A S : ValuationSubring L) (h : A ≤ S) :
    ringKrullDim A = ringKrullDim (A.residueValuationSubring S h) + ringKrullDim S := by
  let : LinearOrder {T : ValuationSubring L // A ≤ T} := ValuationSubring.linearOrderOverring A
  let x : {T : ValuationSubring L // A ≤ T} := ⟨S, h⟩
  have e : Set.Ici x ≃o {T : ValuationSubring L // S ≤ T} :=
    { toFun := fun y ↦ ⟨y.val.val, y.property⟩
      invFun := fun y ↦ ⟨⟨y.val, h.trans y.property⟩, y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rw [overring_dimension A, dimension_split x, residue_height, overring_dimension S,
    coheight_eq_krullDim_Ici, krullDim_eq_of_orderIso e]

private theorem overring_interval_height {α β : Type*} [PartialOrder α] [PartialOrder β]
    (A : β) (e : αᵒᵈ ≃o {T : β // A ≤ T}) (q p : α) (h : q ≤ p) :
    (height (⟨(e (OrderDual.toDual q)).val, e.monotone (show OrderDual.toDual p ≤
        OrderDual.toDual q from h)⟩ : {T : β // (e (OrderDual.toDual p)).val ≤ T}) :
      WithBot ℕ∞) = Order.krullDim (Set.Icc q p) := by
  let x : {T : β // (e (OrderDual.toDual p)).val ≤ T} :=
    ⟨(e (OrderDual.toDual q)).val, e.monotone (show OrderDual.toDual p ≤
      OrderDual.toDual q from h)⟩
  let lift (z : Set.Iic x) : {T : β // A ≤ T} :=
    ⟨z.val.val, (e (OrderDual.toDual p)).property.trans z.val.property⟩
  have iso : Set.Iic x ≃o (Set.Icc q p)ᵒᵈ :=
    { toFun := fun z ↦ OrderDual.toDual
        ⟨OrderDual.ofDual (e.symm (lift z)),
          (e.le_iff_le.mp (by rw [e.apply_symm_apply]; exact z.property) :
            e.symm (lift z) ≤ OrderDual.toDual q),
          (e.le_iff_le.mp (by rw [e.apply_symm_apply]; exact z.val.property) :
            OrderDual.toDual p ≤ e.symm (lift z))⟩
      invFun := fun z ↦
        ⟨⟨(e (OrderDual.toDual (OrderDual.ofDual z).val)).val,
          e.monotone (show OrderDual.toDual p ≤ OrderDual.toDual (OrderDual.ofDual z).val
            from (OrderDual.ofDual z).property.2)⟩,
          e.monotone (show OrderDual.toDual (OrderDual.ofDual z).val ≤ OrderDual.toDual q
            from (OrderDual.ofDual z).property.1)⟩
      left_inv := fun z ↦ Subtype.ext (Subtype.ext
        (congrArg (fun t : {T : β // A ≤ T} ↦ t.val) (e.apply_symm_apply (lift z))))
      right_inv := fun z ↦ congrArg OrderDual.toDual (Subtype.ext
        (congrArg OrderDual.ofDual
          (e.symm_apply_apply (OrderDual.toDual (OrderDual.ofDual z).val))))
      map_rel_iff' := by
        intro z z'
        change e.symm (lift z) ≤ e.symm (lift z') ↔ lift z ≤ lift z'
        exact e.symm.le_iff_le }
  rw [height_eq_krullDim_Iic, krullDim_eq_of_orderIso iso, krullDim_orderDual]

theorem ringKrullDim_residueValuationSubring_ofPrime_eq_krullDim_Icc
    {L : Type*} [Field L] (A : ValuationSubring L) (Q P : Ideal A) [Q.IsPrime] [P.IsPrime]
    (hQP : Q ≤ P) :
    ringKrullDim ((A.ofPrime P).residueValuationSubring (A.ofPrime Q)
        (ValuationSubring.ofPrime_le_of_le A Q P hQP)) =
      Order.krullDim (Set.Icc (⟨Q, inferInstance⟩ : PrimeSpectrum A) ⟨P, inferInstance⟩) := by
  rw [residue_height]
  exact overring_interval_height A A.primeSpectrumOrderEquiv
    (⟨Q, inferInstance⟩ : PrimeSpectrum A) ⟨P, inferInstance⟩ hQP

end ValuationSubring
