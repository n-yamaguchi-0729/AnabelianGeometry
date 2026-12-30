/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening
import Nyll.ValuedFieldTheory.Valuation.Subring.Residue.SumFinrankResidueFieldLeFinrank
import Mathlib.Algebra.Polynomial.Inductions

/-! # Finitely many poles at valuations trivial on a coefficient field -/

public section

namespace Nyll.NeukirchUchida.Rigid

open Polynomial IntermediateField Module IsLocalRing

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- At a pole of the parameter the leading term determines each value. -/
private theorem pole_value {V : ValuationSubring L} {t : L} (ht : t ∉ V)
    (hv : V.comap (algebraMap F L) = ⊤) (p : F[X]) (hp : p ≠ 0) :
    V.valuation (aeval t p) = V.valuation t ^ p.natDegree := by
  have hx : 1 < V.valuation t := lt_of_not_ge (mt (V.valuation_le_one_iff _).mp ht)
  have : V.valuation.IsTrivialOn F := .of_le_one _ fun a ↦ (V.valuation_le_one_iff _).mpr
    (show a ∈ V.comap (algebraMap F L) by rw [hv]; exact ValuationSubring.mem_top _)
  induction p using Polynomial.recOnHornerConst with
  | hC a =>
    have ha : a ≠ 0 := fun h ↦ hp (by rw [h, C_0])
    rw [aeval_C, natDegree_C, pow_zero, Valuation.IsTrivialOn.eq_one _ ha]
  | ha p a _ hd ha ih =>
    have hp' : p ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hd; exact (lt_irrefl _ hd)
    rw [map_add, aeval_C, natDegree_add_C, V.valuation.map_add_eq_of_lt_left, ih hp']
    rw [ih hp', Valuation.IsTrivialOn.eq_one _ ha]
    exact one_lt_pow₀ hx hd.ne'
  | hX p h₀ ih =>
    rw [map_mul, aeval_X, map_mul, ih h₀, natDegree_mul_X h₀, pow_succ]

private theorem pole_comap {t : L} {V W : ValuationSubring L} (hv : t ∉ V) (hw : t ∉ W)
    (hV : V.comap (algebraMap F L) = ⊤) (hW : W.comap (algebraMap F L) = ⊤) :
    V.comap (algebraMap F⟮t⟯ L) = W.comap (algebraMap F⟮t⟯ L) := by
  ext x
  change (x : L) ∈ V ↔ (x : L) ∈ W
  obtain ⟨p, q, he⟩ := (mem_adjoin_simple_iff F _).mp x.property
  rw [he]
  by_cases hp : p = 0
  · simp only [hp, map_zero, zero_div, zero_mem]
  by_cases hq : q = 0
  · simp only [hq, map_zero, div_zero, zero_mem]
  have a (U : ValuationSubring L) (hu : t ∉ U) (h : U.comap (algebraMap F L) = ⊤) :
      aeval t p / aeval t q ∈ U ↔ p.natDegree ≤ q.natDegree := by
    have ht := lt_of_not_ge (mt (U.valuation_le_one_iff _).mp hu)
    rw [← U.valuation_le_one_iff, map_div₀, pole_value hu h p hp, pole_value hu h q hq,
      div_le_one₀ (pow_pos (zero_lt_one.trans ht) _), pow_le_pow_iff_right₀ ht]
  exact (a V hv hV).trans (a W hw hW).symm

private theorem finite_fiber [FiniteDimensional F L] (O : ValuationSubring F) :
    {V : ValuationSubring L | V.comap (algebraMap F L) = O}.Finite := by
  classical
  let S := {V : ValuationSubring L | V.comap (algebraMap F L) = O}
  by_contra h
  have : Infinite S := (show S.Infinite from h).to_subtype
  let n := finrank F L
  let u := Infinite.natEmbedding S
  let V (i : Fin (n + 1)) := (u i).val
  have hi : Function.Injective V := fun _ _ e ↦ Fin.ext (u.injective (Subtype.ext e))
  have hO (i : Fin (n + 1)) (x : F) : algebraMap F L x ∈ V i ↔ x ∈ O := by
    change x ∈ (V i).comap (algebraMap F L) ↔ _
    rw [show (V i).comap (algebraMap F L) = O from (u i).property]
  let f (i) : O →+* V i := (algebraMap F L).restrict O (V i) fun x hx ↦ (hO i x).mpr hx
  let : ∀ i, IsLocalHom (f i) := fun i ↦ ⟨fun x hx ↦ by
    rw [ValuationSubring.valuation_eq_one_iff] at hx ⊢
    exact (ValuationSubring.valuation_algebraMap_eq_one_iff_of_comap_eq
      (show (V i).comap (algebraMap F L) = O from (u i).property) (x : F)).mp hx⟩
  let : ∀ i, Algebra (ResidueField O) (ResidueField (V i)) :=
    fun i ↦ (ResidueField.map (f i)).toAlgebra
  obtain ⟨hf, hs⟩ := ValuationSubring.sum_finrank_residueField_le_finrank_of_forall_mem_iff
    O V hi hO (fun _ _ ↦ rfl)
  have hle : (∑ _ : Fin (n + 1), 1 : ℕ) ≤ finrank F L :=
    (Finset.sum_le_sum fun i _ ↦ show 1 ≤ finrank (ResidueField O) (ResidueField (V i)) from
      Nat.succ_le_of_lt (have := hf i; finrank_pos)).trans hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, n] at hle

/-- A function with a finite rational presentation has only finitely many
poles among all valuations trivial on its coefficient field. -/
theorem finite_poles (t : L) [FiniteDimensional F⟮t⟯ L] :
    {V : ValuationSubring L | t ∉ V ∧ V.comap (algebraMap F L) = ⊤}.Finite := by
  by_cases h : ∃ V : ValuationSubring L, t ∉ V ∧ V.comap (algebraMap F L) = ⊤
  · obtain ⟨V, hv, hV⟩ := h
    exact (finite_fiber (L := L) (V.comap (algebraMap F⟮t⟯ L))).subset
      fun _ hw ↦ pole_comap hw.1 hv hw.2 hV
  exact Set.finite_empty.subset fun V hv ↦ (h ⟨V, hv⟩).elim

end Nyll.NeukirchUchida.Rigid
