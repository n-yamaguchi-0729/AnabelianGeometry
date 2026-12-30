/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.ShiftProduct
public import Nyll.NeukirchUchida.Horizontal.NormRank
public import Nyll.NeukirchUchida.Horizontal.NormInterpolation
public import Nyll.NeukirchUchida.Horizontal.GermDescent

/-! # Degree bounds for the simultaneous specialization maps -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing Filter IntermediateField KummerMap
open scoped Matched

variable {K L A B Ω : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L] [CharZero A]
    [IsAlgClosure K A] [IsAlgClosure L B] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {i : Ω →+* A} {j : Ω →+* B} {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    (H : OpenSubgroup Gal(A/K))

local notation "F" => fixedField H.toSubgroup
local notation "D" => imageFixedField φ H

variable [Algebra.EssFiniteType ℚ K] [Algebra.EssFiniteType ℚ L] {d : ℕ}
    {u : Ultrafilter (Gal(A/ℚ) → Matched φ)}

/-- Interpolating products of translates bounds the degree at every finite level. -/
theorem GenericSlices.degreeBounds (hu : GenericSlices φ u)
    (h : Aligned φ i j) (hm : MatchesDivisors φ d)
    (hd : Algebra.trdeg ℚ K = ↑(d + 1)) (hd' : Algebra.trdeg ℚ L = ↑(d + 1)) :
    let _ := (hu.source i).toAlgebra
    DegreeBounds F ((hu.target j).comp (algebraMap D B)) := by
  intro algSource
  have : FiniteDimensional K F := finiteDimensional_fixedField_of_isOpen _ H.isOpen
  obtain ⟨_, hf, ht⟩ := finiteExtension_trdeg K F
  have hF : Algebra.trdeg ℚ F = ↑(d + 1) := by
    simpa only [hd, Cardinal.lift_natCast, Cardinal.lift_eq_natCast_iff] using ht
  have : IsAlgClosure F A := ⟨IsAlgClosure.isAlgClosed K,
    Algebra.IsAlgebraic.tower_top (K := K) F⟩
  intro s hs y
  let R := adjoin ℚ s
  obtain ⟨hr, hf', he⟩ := basis_extension hs
  have hR : Algebra.trdeg ℚ R ≠ 0 := by
    rw [show Algebra.trdeg ℚ R = _ from he, hF]
    exact Nat.cast_ne_zero.mpr d.succ_ne_zero
  obtain ⟨C⟩ := exists_norm_coordinates R F A
  have hprod := hu.shift_product H C h (hm.hasConjugateSlices hd hd') hR
    (hm.norm_rank H h hd hd' hs) y
  have hdeg := degree_of_products R
    (fun a ↦ observation i j u (C.g a) (algebraMap D B y)) hprod C.original
  rw [C.identity, observation_one hu] at hdeg
  exact ⟨hdeg.1, hdeg.2.trans C.count⟩

end Nyll.NeukirchUchida.Horizontal
