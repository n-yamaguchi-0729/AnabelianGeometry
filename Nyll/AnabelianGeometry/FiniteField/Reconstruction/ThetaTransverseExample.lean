/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaGeneralFiber
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaGenericTranslate
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTranslate

/-! # A transverse example with any fixed positive multiplier -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open Filter Constructible

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {k m : ℕ}
  [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  {W : Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)
local notation "cl" => (QuotientAddGroup.mk' (principal (K := K) (F := F)))

private theorem eventually_avoidsTheta {S : Type*} [Fintype S] (p : Place K F)
    (hk : k + 2 = genusFF K F) (hm : m ≠ 0)
    (b : Fin 3 → Fin (k + 1) → S) (hb : ∀ j, Function.Injective (b j)) :
    ∀ᶠ t : S → Place K F in indexedCofinite S,
      AvoidsTheta m (fun j => tupleDivisor (t ∘ b j)) := by
  have : Infinite (Place K F) := IsCurveOver.infinite_places p
  obtain ⟨R, hr⟩ := ((finite_places_multiple_translate (K := K) (F := F)
    (by omega) m hm 0).insert p).exists_notMem
  let D := m • (pt[p] - pt[R])
  have hd : degree D = 0 := by
    unfold D
    rw [map_nsmul, map_sub, degree_single, degree_single,
      IsCurveOver.deg_eq_one_of_isAlgClosed, IsCurveOver.deg_eq_one_of_isAlgClosed,
      sub_self, smul_zero]
  have hn : ¬ IsPrincipal D := by
    intro h
    have hz : cl D = 0 := (QuotientAddGroup.eq_zero_iff D).mpr (mem_principal.mpr h)
    unfold D at hz
    rw [map_nsmul] at hz
    exact hr (Set.mem_insert_of_mem _ ⟨p, fun e => hr (Set.mem_insert_iff.mpr (.inl e)), hz⟩)
  have h₁ : ∀ᶠ u : Fin (k + 1) → Place K F in tupleCofinite (k + 1),
      ell (tupleDivisor u + D) = 0 := by
    filter_upwards [eventually_not_onTheta_translated_tuple p hk hd hn] with u hu
    apply Nat.eq_zero_of_not_pos
    intro hp
    refine hu ⟨?_, hp⟩
    rw [map_add, hd, add_zero, show degree (tupleDivisor u) = k + 1 by
      simpa only [tupleDivisor, Nat.cast_add, Nat.cast_one] using degree_sum_geometric_points u]
    omega
  unfold AvoidsTheta
  apply eventually_all.mpr
  intro j
  have h₂ := eventually_indexed_subtuple p (b j) (hb j)
    (p := fun u => ell (tupleDivisor u + D) = 0)
    (fun t ht => ((DivisorFamily.ordered_divisor p (t := t) ht).add
      (DivisorFamily.const _ D)).ell_eq p 0) h₁
  exact h₂.mono fun t ht => ⟨p, R, fun h => (Nat.ne_of_gt h.2) ht⟩

/-- The comparison by maximum support size can start from a transverse
fiber with the prescribed multiplier, independently on either curve. -/
theorem exists_transverseFiber_example (p : Place K F) (hw : IsCanonicalClass W)
    (hg : 2 ≤ genusFF K F) (hm : m ≠ 0) :
    ∃ (A : Fin 3 → Divisor K F) (C : Cells (3 * genusFF K F) → Divisor K F),
      TransverseFiber m W A C := by
  have : Infinite (Place K F) := IsCurveOver.infinite_places p
  obtain ⟨k, hk⟩ : ∃ k, k + 2 = genusFF K F := ⟨genusFF K F - 2, by omega⟩
  let a (j : Fin 3) : Fin 3 × Fin (k + 2) := (j, 0)
  let b (j : Fin 3) (r : Fin (k + 1)) : Fin 3 × Fin (k + 2) := (j, r.succ)
  have ha : Function.Injective a := by
    intro j l h
    have he := congrArg Prod.fst h
    exact he
  have hb (j) : Function.Injective (b j) := by
    intro x y h
    have he := congrArg Prod.snd h
    exact Fin.succ_injective _ he
  have hd (j l r) : b j r ≠ a l := by
    intro h
    have he := congrArg Prod.snd h
    exact Fin.succ_ne_zero r he
  have he (r) : b 0 r ≠ b 2 0 := by
    intro h
    have hf := congrArg Prod.fst h
    exact (by decide : (0 : Fin 3) ≠ 2) hf
  have hc := eventually_main_transverse p hw hk a b ha hb hd he
  obtain ⟨t, ⟨hx, hn⟩, hd⟩ := (hc.and (eventually_avoidsTheta p hk hm b hb)).exists
  obtain ⟨A, C, _, hf, -⟩ := exists_transverseFiber hw hg hm hx hn hd
  exact ⟨A, C, hf⟩

end AlgebraicCurve.Divisor.ThetaCycle
