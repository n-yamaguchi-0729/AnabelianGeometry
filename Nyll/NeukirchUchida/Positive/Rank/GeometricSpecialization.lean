/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.GeometricResidues
public import Nyll.NeukirchUchida.Positive.Rank.RelativeConstants

/-! # Specializing coordinates to the perfected geometric residue field -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing IntermediateField
open scoped Horizontal
open Horizontal (residueAction fiberConstants)

private theorem of_algebraic_closure {E T : Type*} [Field E] [Field T] [Algebra E T]
    {x : T} (h : IsAlgebraic (algebraicClosure E T) x) : IsAlgebraic E x :=
  h.restrictScalars E

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {U : ValuationSubring A} {p d : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L]

variable (P : DivisorMatch φ U p d) (F : IntermediateField (ZMod p) L)

local notation "rL" => ResidueField P.place
local notation "Ω" => ResidueField P.W
local notation "k" => fiberConstants F P.place

/-- The correspondence on residue closures sends a base residue
into the perfection of the opposite base residue. -/
theorem DivisorMatch.transported_mem [IsAlgClosure L B] {x : K}
    (hx : algebraMap K A x ∈ U) :
    P.e.symm (residue U ⟨algebraMap K A x, hx⟩) ∈ perfectClosure rL Ω := by
  have : CharP L p := charP_of_injective_ringHom (algebraMap (ZMod p) L).injective p
  have := (residue_perfection_galois L P.W p).1
  apply (mem_perfection_iff_fixed _).mpr
  intro g
  obtain ⟨t, rfl⟩ := absolute_residue_surjective L B P.W p g
  let s : U.decompositionSubgroup K :=
    ⟨φ.symm t.val, (P.decomp _).mpr (by rw [φ.apply_symm_apply]; exact t.property)⟩
  apply P.e.injective
  rw [P.action s t (φ.apply_symm_apply _).symm, P.e.apply_symm_apply,
    Horizontal.residueAction_apply]
  exact congrArg (residue U) (Subtype.ext (s.val.commutes x))

/-- The same coordinate can be viewed inside the perfect closure
after adjoining all relative constants. -/
theorem DivisorMatch.geometric_mem [IsAlgClosure L B] {x : K}
    (hx : algebraMap K A x ∈ U) :
    let _ := fibreAlgebra F P.W
    P.e.symm (residue U ⟨algebraMap K A x, hx⟩) ∈
      perfectClosure (adjoin (algebraicClosure k Ω) (Set.range (algebraMap rL Ω))) Ω := by
  intro algFibre
  have : CharP L p := charP_of_injective_ringHom (algebraMap (ZMod p) L).injective p
  have := (residue_perfection_galois L P.W p).1
  exact mem_geometric_perfection (R := rL) k (fun g _ ↦
    fixes_perfection g ⟨_, P.transported_mem hx⟩)

/-- Failure to specialize to a relative constant survives extension
to the entire algebraic closure of the relative constants. -/
theorem DivisorMatch.transcendental_of_not_specializes {x : K}
    (h : ¬ P.specializes F x) (hx : algebraMap K A x ∈ U) :
    let _ := fibreAlgebra F P.W
    Transcendental (algebraicClosure k Ω) (P.e.symm (residue U ⟨algebraMap K A x, hx⟩)) := by
  intro algFibre
  exact fun ha ↦ h ⟨hx, of_algebraic_closure ha⟩

end Nyll.NeukirchUchida.Positive
