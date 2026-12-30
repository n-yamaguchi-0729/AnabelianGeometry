/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.NormEvaluation
public import Nyll.NeukirchUchida.Horizontal.GenericSlices

/-! # Recovering the norm from arithmetic evaluations -/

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

/-- The norm system of one element has a single representative. Its
specializations agree with the product of conjugate values at every
generic family of arithmetic samples. -/
theorem GenericSlices.norm_representative (hu : GenericSlices φ u)
    (h : Aligned φ i j) (hs : HasConjugateSlices φ)
    (hd : Algebra.trdeg ℚ R ≠ 0) (x : Dˣ)
    (hr : FiniteRankReps (normClasses R
      (fun n hn ↦ kummerClasses φ H (compareRoots i j) (h.equivariant H) n hn x))) :
    ∃ r : R, ∀ᶠ P in u.toFilter,
      specialize (P 1).U (constantValue i (P 1).U) (algebraMap F A (algebraMap R F r)) =
        ∏ a, conjugateValue i j P (C.g a) (algebraMap D B x) := by
  obtain ⟨y, hy⟩ := (h.norm_sampled H C hs x).exists_rep hd
    (normClasses_coherent R (h.coherent H x)) hr
  refine ⟨y, ?_⟩
  have hleft : GenericFamily u.toFilter (fun P ↦ (P 1).U) := hu.left
  have hright (g) : GenericFamily u.toFilter (fun P ↦ (P g).W) := hu.right g
  have he : ∀ᶠ P in u.toFilter, ∀ a, (P (C.g a)).U = (P 1).U.comap (C.g a).toRingEquiv.toRingHom :=
    eventually_all.mpr fun _ ↦ hu.comap _
  have hx : ∀ᶠ P in u.toFilter, ∀ a, x ∈ ((P (C.g a)).W.comap (algebraMap D B)).unitGroup :=
    eventually_all.mpr fun a ↦ ((hright (C.g a)).comap (algebraMap D B)).units x
  let y' := Units.map (algebraMap R C.E).toMonoidHom y
  filter_upwards [he, hx, (hleft.comap (algebraMap C.E A)).units y'] with P h₁ h₂ h₃
  let V := (P 1).U.comap (algebraMap C.E A)
  let b : V := ⟨y', (unit_at_iff.mp h₃).1⟩
  have hb : IsUnit b := (V.valuation_eq_one_iff b).mpr ((V.mem_unitGroup_iff y').mp h₃)
  have := C.numberField (P 1).U
  obtain ⟨z, hz, hv⟩ := h.norm_evaluation H C P x h₁ h₂
  rw [← hv, hz.eq hy (b := b) rfl hb, ← C.commutes]
  exact specialize_mem _ _ (show algebraMap C.E A (algebraMap R C.E y) ∈ (P 1).U
    from b.property)

end Nyll.NeukirchUchida.Horizontal
