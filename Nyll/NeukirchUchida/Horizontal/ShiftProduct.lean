/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.SpecializationGerms
public import Nyll.NeukirchUchida.Horizontal.NormRepresentative

/-! # Products of shifted observations come from the rational subfield -/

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

variable {R : Type*} [Field R] [Algebra R (fixedField H.toSubgroup)]
    (C : NormCoordinates R (fixedField H.toSubgroup) A)

variable [CharZero R] [Algebra.EssFiniteType ℚ R]
    {u : Ultrafilter (Gal(A/ℚ) → Matched φ)}

/-- Every integer translate of a given function has a norm represented
in the chosen rational subfield. The zero translate needs no Kummer class. -/
theorem GenericSlices.shift_product (hu : GenericSlices φ u)
    (h : Aligned φ i j) (hs : HasConjugateSlices φ) (hd : Algebra.trdeg ℚ R ≠ 0)
    (hr : ∀ x : Dˣ, FiniteRankReps (normClasses R
      (fun n hn ↦ kummerClasses φ H (compareRoots i j) (h.equivariant H) n hn x)))
    (y : D) (n : ℕ) :
    ∃ r : R, hu.source i (algebraMap F A (algebraMap R F r)) =
      ∏ a, ((n : Germ u.toFilter Ω) - observation i j u (C.g a) (algebraMap D B y)) := by
  by_cases hn : (n : D) - y = 0
  · have he : y = n := (sub_eq_zero.mp hn).symm
    refine ⟨0, ?_⟩
    rw [map_zero, map_zero, map_zero, he, map_natCast]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ C.original)
    rw [C.identity, observation_one hu, map_natCast, sub_self]
  let x := Units.mk0 ((n : D) - y) hn
  obtain ⟨r, he⟩ := hu.norm_representative H C h hs hd x (hr x)
  refine ⟨r, germ_shift_product u n
    (fun P ↦ specialize (P 1).U (constantValue i (P 1).U) (algebraMap F A (algebraMap R F r)))
    (fun a P ↦ conjugateValue i j P (C.g a) (algebraMap D B y)) ?_⟩
  have hm : ∀ᶠ P in u.toFilter, ∀ a, algebraMap D B y ∈ (P (C.g a)).W :=
    eventually_all.mpr fun a ↦ hu.right _ _
  filter_upwards [he, hm] with P hP hmem
  rw [hP]
  refine Finset.prod_congr rfl (fun a _ ↦ ?_)
  rw [show (x : D) = n - y from rfl, map_sub, map_natCast]
  exact conjugateValue_sub_nat i j P _ n (hmem a)

end Nyll.NeukirchUchida.Horizontal
