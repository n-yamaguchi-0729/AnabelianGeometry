/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaPackCell
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaReserveBlock

/-! # Representing a competing solution in the common point coordinates -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {k m : ℕ}
  [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  {X : Fin 3 → Divisor K F} {P Q : Fin 3 → Place K F}
  {t : BlockCoordinates k → Place K F} {Y : BlockCells k → Place K F}

/-- Any competing solution with a changed main point can be encoded. One
specified auxiliary cell remains fully visible in the comparison. -/
theorem exists_comparison (hk : k + 2 = genusFF K F) (ht : RegularSource P t)
    (hs : (Q, Y) ∈ support m (mainOutput m X P t) (cellOutput P t))
    {i : Fin 3} (hi : P i ≠ Q i) (d₀ : BlockCells k) :
    ∃ (b : Fin 3) (o : Omission k) (u : BlockCoordinates k → Place K F),
      Comparison m X P i b o u t ∧ alternativePoint i b o u = Q ∧
      (∀ j, alternativeDivisor i b o u j ∈ completeLinearSystem
        (mainClass m (mainOutput m X P t) Q Y j)) ∧
      (GoodTuple (cellTuple u d₀) ↔ ReducedStar (cellClass (cellOutput P t) Q Y d₀) ∧
          GoodCell (cellClass (cellOutput P t) Q Y d₀) (Y d₀)) ∧ ¬ Reserved i b d₀ := by
  obtain ⟨b, hb, hn⟩ := ht.exists_reserved hi Y d₀
  have hmain (j : Fin 3) : ∃ v : Fin (k + 1) → Place K F,
      tupleDivisor v ∈ completeLinearSystem (mainClass m (mainOutput m X P t) Q Y j) := by
    obtain ⟨E, he⟩ := (ell_pos_iff_completeLinearSystem_nonempty (Q j) _).mp (hs.1 j).2
    have hd := (degree_of_mem_completeLinearSystem he).trans (hs.1 j).1
    obtain ⟨v, hv⟩ := exists_tuple_sum_eq_of_effective (n := k + 1) he.1 (by omega)
    change tupleDivisor v = E at hv
    exact ⟨v, hv.symm ▸ he⟩
  choose r hr using hmain
  let data (j : Fin 3) : Fin (k + 2) → Place K F := Fin.cons (Q j) (r j)
  let slot (d : BlockCells k) := ((finProdFinEquiv : Fin 3 × Fin (k + 2) ≃ _).symm d.2.2).2
  choose o v hv using fun d : BlockCells k => exists_cell_coordinates hk (P d.1) (Q d.1)
    (Y d) (data d.2.1 (slot d)) (cellTuple t d) (hs.2 d) (Reserved i b d) (hn d)
  let u (a : BlockCoordinates k) := v a.1 a.2
  have hslot (j : Fin 3) (s : Fin (k + 2)) : u (mainSlot i b o j s) = data j s := by
    have h := ((hv (blockCell i b j s)).2.1 (reserved_blockCell i b j s)).2
    simpa only [u, mainSlot, slot, blockCell, Equiv.symm_apply_apply] using h
  have hQ : alternativePoint i b o u = Q := by
    funext j
    rw [alternativePoint, hslot]
    exact Fin.cons_zero _ _
  have hY : auxiliaryPoint u = Y := funext fun d => (hv d).1
  have hd (j) : alternativeDivisor i b o u j = tupleDivisor (r j) := by
    unfold alternativeDivisor
    apply congrArg tupleDivisor
    funext a
    rw [hslot]
    exact Fin.cons_succ _ _ _
  have hm (j) : alternativeDivisor i b o u j ∈
      completeLinearSystem (mainClass m (mainOutput m X P t) Q Y j) := by
    rw [hd]
    exact hr j
  refine ⟨b, o, u, ?_, hQ, hm, ((hv d₀).2.2 hb).2, hb⟩
  rw [Comparison, hQ, hY]
  exact ⟨ht.1, ht.2.1 i b, fun j => (hm j).2,
    fun d h => ((hv d).2.1 h).1, fun d h => ((hv d).2.2 h).1⟩

end AlgebraicCurve.Divisor.ThetaCycle
