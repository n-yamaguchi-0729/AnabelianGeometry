/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Ring.Pi
import Mathlib.Tactic.Choose
import Nyll.ValuedFieldTheory.Valuation.FiniteResidueExtension
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening
import Nyll.ValuedFieldTheory.Valuation.Subring.Arithmetic.MemSubMemNonunits

/-!
# Simultaneous residue lifts and the sum of residue degrees
-/

@[expose] public section

namespace ValuationSubring

open IsLocalRing

/-- Lift a basis of the product of residue fields by simultaneous approximation.
The lifted basis is independent in the extension field. -/
theorem sum_finrank_residueField_le_finrank_of_forall_mem_iff
    {E F : Type*} [Field E] [Field F] [Algebra E F]
    [FiniteDimensional E F]
    (O : ValuationSubring E)
    {ι : Type*} [Fintype ι]
    (O' : ι → ValuationSubring F)
    (hinj : Function.Injective O')
    (hO : ∀ (j : ι) (x : E), algebraMap E F x ∈ O' j ↔ x ∈ O)
    [∀ j, Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (O' j))]
    (hcompat : ∀ (j : ι) (a : O), algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField
      (O' j))
        (IsLocalRing.residue O a) = IsLocalRing.residue (O' j) ⟨algebraMap E F a, (hO j a).mpr
          a.property⟩) :
    (∀ j, FiniteDimensional (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (O' j))) ∧
      ∑ j, Module.finrank (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (O' j)) ≤
        Module.finrank E F := by
  classical
  have incomparable (i j : ι) (hle : O' i ≤ O' j) : i = j := by
    apply hinj
    apply ValuationSubring.eq_of_le_of_comap_eq (K := E) hle
    ext a
    exact (hO i a).trans (hO j a).symm
  let V := ∀ j, ResidueField (O' j)
  let I := Module.Basis.ofVectorSpaceIndex (ResidueField O) V
  let b : Module.Basis I (ResidueField O) V := Module.Basis.ofVectorSpace _ _
  choose y hy hred using fun i : I ↦ exists_forall_residue_eq O' incomparable (b i)
  have hind : LinearIndependent E y := by
    apply O.linearIndependent_of_residue_relations
    intro s c hc
    have hres : (∑ i : s, residue O (c i) • b i) = 0 := by
      funext j
      let u (i : s) : O' j := ⟨algebraMap E F (c i : E), (hO j _).mpr (c i).property⟩
      let z (i : s) : O' j := ⟨y i, hy i j⟩
      have hsum : ∑ i : s, u i * z i = 0 := by
        apply (O' j).subtype_injective
        rw [map_sum, map_zero]
        simp only [Algebra.smul_def] at hc
        exact hc
      rw [Finset.sum_apply, Pi.zero_apply]
      have h := congrArg (residue (O' j)) hsum
      rw [map_sum, map_zero] at h
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h
      rw [Pi.smul_apply, Algebra.smul_def, hcompat, map_mul]
      exact congrArg (residue (O' j) (u i) * ·) (hred i j).symm
    exact Fintype.linearIndependent_iff.mp
      (b.linearIndependent.comp (fun i : s ↦ (i : I)) Subtype.val_injective)
      (fun i ↦ residue O (c i)) hres
  have : Finite I := hind.finite
  let : Fintype I := Fintype.ofFinite I
  have : FiniteDimensional (ResidueField O) V := b.finiteDimensional_of_finite
  have finite (j : ι) : FiniteDimensional (ResidueField O) (ResidueField (O' j)) :=
    Module.Finite.of_surjective
      (LinearMap.proj (R := ResidueField O) (φ := fun i ↦ ResidueField (O' i)) j)
      (LinearMap.proj_surjective j)
  refine ⟨finite, ?_⟩
  let : ∀ j, FiniteDimensional (ResidueField O) (ResidueField (O' j)) := finite
  rw [← Module.finrank_pi_fintype (ResidueField O) (M := fun i ↦ ResidueField (O' i)),
    Module.finrank_eq_card_basis b]
  exact hind.fintype_card_le_finrank

/-- If a finite extension has at least as many prolongations as its degree, every
residue-field map is surjective. -/
theorem exists_sub_mem_nonunits_of_finrank_le_card
    {F F' : Type*} [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F']
    (O : ValuationSubring F) {ι : Type*} [Fintype ι] (O' : ι → ValuationSubring F')
    (hinj : Function.Injective O') (hO' : ∀ i, (O' i).comap (algebraMap F F') = O)
    (hcard : Module.finrank F F' ≤ Fintype.card ι) (i : ι) (x : F') (hx : x ∈ O' i) :
    ∃ y ∈ O, x - algebraMap F F' y ∈ (O' i).nonunits := by
  classical
  have hmem (j : ι) (a : F) : algebraMap F F' a ∈ O' j ↔ a ∈ O :=
    algebraMap_mem_iff_of_comap_eq (hO' j) a
  let r (j : ι) : O →+* O' j :=
    (algebraMap F F').restrict O (O' j) fun a ha => (hmem j a).mpr ha
  let : ∀ j, IsLocalHom (r j) := fun j => ⟨fun a ha => by
    rw [valuation_eq_one_iff] at ha ⊢
    exact (valuation_algebraMap_eq_one_iff_of_comap_eq (hO' j) (a : F)).mp ha⟩
  let : ∀ j, Algebra (ResidueField O) (ResidueField (O' j)) :=
    fun j => (ResidueField.map (r j)).toAlgebra
  have hres (j : ι) (a : O) :
      algebraMap (ResidueField O) (ResidueField (O' j)) (residue O a) = residue (O' j) (r j a) :=
    ResidueField.map_residue (r j) a
  obtain ⟨hfinite, hsum⟩ :=
    sum_finrank_residueField_le_finrank_of_forall_mem_iff O O' hinj hmem fun j a => hres j a
  let : ∀ j, FiniteDimensional (ResidueField O) (ResidueField (O' j)) := hfinite
  let d (j : ι) := Module.finrank (ResidueField O) (ResidueField (O' j))
  have hd (j : ι) : 0 < d j := Module.finrank_pos
  have hdi : d i = 1 := by
    have hrest : (Finset.univ.erase i).card ≤ ∑ j ∈ Finset.univ.erase i, d j := by
      have h : (∑ _j ∈ Finset.univ.erase i, (1 : ℕ)) ≤ ∑ j ∈ Finset.univ.erase i, d j :=
        Finset.sum_le_sum fun j _ => Nat.succ_le_of_lt (hd j)
      simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using h
    have hsize : (Finset.univ.erase i).card + 1 = Fintype.card ι := by
      simpa only [Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ i)
    change ∑ j, d j ≤ Module.finrank F F' at hsum
    rw [← Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)] at hsum
    have hpos := hd i
    omega
  have hsurj : Function.Surjective (algebraMap (ResidueField O) (ResidueField (O' i))) :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdi).surjective
  obtain ⟨b, hb⟩ := hsurj (residue (O' i) ⟨x, hx⟩)
  obtain ⟨a, ha⟩ := residue_surjective b
  have hm : residue (O' i) (⟨x, hx⟩ : O' i) = residue (O' i) (r i a) := by
    rw [← hres, ha]
    exact hb.symm
  refine ⟨(a : F), a.property, (ValuationSubring.coe_mem_nonunits_iff
    (a := (⟨x, hx⟩ : O' i) - r i a)).mpr ?_⟩
  rw [← residue_eq_zero_iff, map_sub, hm, sub_self]

end ValuationSubring
