/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaComparisonRows
public import Mathlib.Data.Set.Finite.Lattice

/-! # Finiteness of the fibers of the auxiliary-coordinate comparison -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {k m : ℕ}
  {X : Fin 3 → Divisor K F} {P : Fin 3 → Place K F}
  {i b : Fin 3} {o : Omission k} {u : BlockCoordinates k → Place K F}

local notation "cl" => (QuotientAddGroup.mk' (principal (K := K) (F := F)))

private theorem finite_of_finite_cells {s : Set (BlockCoordinates k → Place K F)}
    (h : ∀ d, ((fun t => cellTuple t d) '' s).Finite) : s.Finite := by
  have hi : Function.Injective (fun t : BlockCoordinates k → Place K F => cellTuple t) := by
    intro t t' he
    funext a
    exact congrFun (congrFun he a.1) a.2
  refine ((Set.Finite.pi' (t := fun d => (fun t => cellTuple t d) '' s) h).preimage
    hi.injOn).subset ?_
  intro t ht d
  exact ⟨t, ht, rfl⟩

variable [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]

private theorem finite_given_unreserved (p : Place K F) (hk : k + 2 = genusFF K F)
    (hm : m ≠ 0) {s : Set (BlockCoordinates k → Place K F)}
    (hs : ∀ t ∈ s, Comparison m X P i b o u t)
    (he : ∀ t ∈ s, ∀ t' ∈ s, ∀ d, ¬ Reserved i b d → cellTuple t d = cellTuple t' d) :
    s.Finite := by
  rcases s.eq_empty_or_nonempty with h | ⟨w, hw⟩
  · rw [h]
    exact Set.finite_empty
  let f := fun t : BlockCoordinates k → Place K F => blockPoints t i b
  have hf : (f '' s).Finite := by
    have hx (j : Fin 3) := finite_tuple_multiple_fiber (Fin (k + 2)) p m hm
      (m • cl (tupleDivisor (f w j)))
    refine (Set.Finite.pi' (t := fun j => {v : Fin (k + 2) → Place K F |
      ell (tupleDivisor v) = 1 ∧ m • cl (tupleDivisor v) = m • cl (tupleDivisor (f w j))})
      hx).subset ?_
    rintro _ ⟨t, ht, rfl⟩ j
    exact ⟨(hs t ht).2.1 j, (hs t ht).block_multiple (hs w hw) (he t ht w hw) j⟩
  refine Set.Finite.of_finite_fibers f hf ?_
  rintro _ ⟨t, ht, rfl⟩
  apply finite_of_finite_cells
  intro d
  by_cases hd : Reserved i b d
  · refine (finite_retained p hk (P d.1) (alternativePoint i b o u d.1)
      (auxiliaryPoint t d) (cellTuple u d) (o d)).subset ?_
    rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
    refine ⟨?_, (hs v hv).2.2.2.1 d hd⟩
    obtain ⟨j, r, rfl⟩ := hd.exists_blockCell
    have hfv : f v = f t := hv'
    exact congrFun (congrFun hfv j) r
  · refine (Set.finite_singleton (cellTuple t d)).subset ?_
    rintro _ ⟨v, ⟨hv, _⟩, rfl⟩
    exact he v hv t ht d hd

/-- The two arrays have the same number of coordinates. For a fixed
comparison array, recover the unreserved source cells first, then the
reserved distinguished points, and finally all omitted tail entries. -/
theorem finite_comparison (p : Place K F) (hk : k + 2 = genusFF K F) (hm : m ≠ 0)
    (X : Fin 3 → Divisor K F) (P : Fin 3 → Place K F)
    (i b : Fin 3) (o : Omission k) (u : BlockCoordinates k → Place K F) :
    {t | Comparison m X P i b o u t}.Finite := by
  let S := {d : BlockCells k // ¬ Reserved i b d}
  let f (t : BlockCoordinates k → Place K F) (d : S) := cellTuple t d.val
  let s := {t | Comparison m X P i b o u t}
  have hf : (f '' s).Finite := by
    refine (Set.Finite.pi' (t := fun d : S =>
      {v | GoodTuple v ∧ CellAgreement (P d.val.1) (alternativePoint i b o u d.val.1)
        v (cellTuple u d.val)}) (fun d => finite_source_cell p _ _ _)).subset ?_
    rintro _ ⟨t, ht, rfl⟩ d
    exact ⟨ht.1 d.val, ht.2.2.2.2 d.val d.property⟩
  refine Set.Finite.of_finite_fibers f hf ?_
  intro y _
  refine finite_given_unreserved p hk hm (X := X) (P := P) (i := i) (b := b)
    (o := o) (u := u) (fun _ h => h.1) ?_
  intro t ht t' ht' d hd
  have h₁ : f t = y := ht.2
  have h₂ : f t' = y := ht'.2
  exact congrFun (h₁.trans h₂.symm) ⟨d, hd⟩

end AlgebraicCurve.Divisor.ThetaCycle
