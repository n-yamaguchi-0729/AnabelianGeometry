/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.NormEvaluation
public import Nyll.NeukirchUchida.Horizontal.GenericSlices

/-! # The two field embeddings and the conjugate observations -/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing Filter IntermediateField KummerMap
open scoped Matched

variable {K L A B Ω : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L] [CharZero A]
    [IsAlgClosure K A] [IsAlgClosure L B] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {i : Ω →+* A} {j : Ω →+* B} {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {u : Ultrafilter (Gal(A/ℚ) → Matched φ)}

/-- The source embedding given by the original coordinate. -/
noncomputable def GenericSlices.source (hu : GenericSlices φ u) (i : Ω →+* A) :
    A →+* Germ u.toFilter Ω :=
  germMap u (fun P ↦ (P 1).U) (fun P ↦ constantValue i (P 1).U) hu.left

/-- The target embedding, with the same choice of arithmetic places. -/
noncomputable def GenericSlices.target (hu : GenericSlices φ u) (j : Ω →+* B) :
    B →+* Germ u.toFilter Ω :=
  germMap u (fun P ↦ (P 1).W) (fun P ↦ constantValue j (P 1).W) (hu.right 1)

/-- The value observed in one conjugate coordinate. -/
noncomputable def observation (i : Ω →+* A) (j : Ω →+* B)
    (u : Ultrafilter (Gal(A/ℚ) → Matched φ)) (g : Gal(A/ℚ)) (y : B) : Germ u.toFilter Ω :=
  Germ.ofFun (fun P ↦ conjugateValue i j P g y)

omit [CharZero K] [IsAlgClosure K A] in
theorem observation_one (hu : GenericSlices φ u) (i : Ω →+* A) (j : Ω →+* B) (y : B) :
    observation i j u 1 y = hu.target j y := by
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun P ↦ ?_
  change constantsAction ℚ i 1 _ = _
  rw [map_one, AlgEquiv.one_apply]

omit [CharZero K] [IsAlgClosure K A] in
theorem conjugateValue_sub_nat (i : Ω →+* A) (j : Ω →+* B)
    (P : Gal(A/ℚ) → Matched φ) (g : Gal(A/ℚ)) (n : ℕ) {y : B} (hy : y ∈ (P g).W) :
    conjugateValue i j P g (n - y) = n - conjugateValue i j P g y := by
  unfold conjugateValue
  rw [specialize_sub _ _ (natCast_mem (P g).W n) hy, specialize_nat, map_sub, map_natCast]

end Nyll.NeukirchUchida.Horizontal
