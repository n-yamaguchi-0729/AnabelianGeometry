/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.CoordinateValue
public import Nyll.NeukirchUchida.Horizontal.NormCoordinates
public import Nyll.NeukirchUchida.Horizontal.NormProduct
public import Nyll.NeukirchUchida.Horizontal.ConjugateSlices

/-! # Norm evaluations on a simultaneous family -/

@[expose] public section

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

/-- The target value in the coordinates belonging to `g`, expressed in
the common copy of the algebraic numbers. -/
noncomputable def conjugateValue (i : Ω →+* A) (j : Ω →+* B)
    (P : Gal(A/ℚ) → Matched φ) (g : Gal(A/ℚ)) (y : B) : Ω :=
  constantsAction ℚ i g (specialize (P g).W (constantValue j (P g).W) y)

/-- Simultaneous reduction of the norm and all its factors. -/
theorem Aligned.norm_evaluation (h : Aligned φ i j) (P : Gal(A/ℚ) → Matched φ) (x : Dˣ)
    (he : ∀ a, (P (C.g a)).U = (P 1).U.comap (C.g a).toRingEquiv.toRingHom)
    (hx : ∀ a, x ∈ ((P (C.g a)).W.comap (algebraMap D B)).unitGroup) :
    ∃ z, EvaluatesAt (normClasses R
        (fun n hn ↦ kummerClasses φ H (compareRoots i j) (h.equivariant H) n hn x))
        ((P 1).U.comap (algebraMap C.E A)) z ∧
      subfieldValue i (P 1).U C.E z =
        ∏ a, conjugateValue i j P (C.g a) (algebraMap D B x) := by
  choose z hz hv using fun a ↦ h.coordinate_value H (P 1) (P (C.g a)) (C.σ a) (C.g a)
    (C.lift a) (he a) x (hx a)
  refine ⟨_, evaluatesAt_norm R C.σ C.product hz, ?_⟩
  rw [map_prod]
  exact Finset.prod_congr rfl fun a _ ↦ hv a

variable [CharZero R]

/-- Every parameter in the rational field can be sampled in the common
finite extension, with the norm giving compatible residue evaluations. -/
theorem Aligned.norm_sampled (h : Aligned φ i j) (hs : HasConjugateSlices φ) (x : Dˣ) :
    Sampled C.E (normClasses R
      (fun n hn ↦ kummerClasses φ H (compareRoots i j) (h.equivariant H) n hn x)) := by
  intro t ht s hs'
  let f := (algebraMap C.E A).comp (algebraMap R C.E)
  have ht' : Transcendental ℚ (f t) :=
    fun ha ↦ ht ((isAlgebraic_algHom_iff f.toRatAlgHom f.injective).mp ha)
  let y := algebraMap D B x
  have hy : ({y, y⁻¹} : Set B).Finite := (Set.finite_singleton _).insert _
  filter_upwards [hs.family ht' (hs'.image f) hy (Set.finite_range C.g)] with k hk
  obtain ⟨P, hp, hu, hT⟩ := hk
  have he (a) := hT _ (Set.mem_range_self a)
  obtain ⟨z, hz, _⟩ := h.norm_evaluation H C P x (fun a ↦ (he a).1) (fun a ↦
    unit_at_iff.mpr ⟨(he a).2 (Set.mem_insert _ _), by
      rw [ValuationSubring.mem_comap, map_inv₀]
      exact (he a).2 (Set.mem_insert_of_mem _ rfl)⟩)
  refine ⟨_, C.numberField (P 1).U, ?_, fun a ha ↦ hu (Set.mem_image_of_mem _ ha), z, hz⟩
  rw [nonunits_comap, map_sub, map_pow, map_ofNat]
  exact hp

end Nyll.NeukirchUchida.Horizontal
