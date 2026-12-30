/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Passing to algebraically closed relative constants

Adjoining the algebraic constants of an ambient closure to a finitely
generated extension retains finite generation over the enlarged base
and does not change transcendence degree.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField

section

variable (K F A : Type*) [Field K] [Field F] [Field A]
    [Algebra K F] [Algebra F A] [Algebra K A] [IsScalarTower K F A]

variable (C : IntermediateField K A) (S : Set A)

local notation "L" => adjoin F S

/-- View the compositum as a finitely generated field over the enlarged
constants, with the expected tower properties. -/
theorem relative_constant_extension [Algebra.EssFiniteType K F]
    (hs : S ⊆ C) (hc : C ≤ adjoin K S) :
    ∃ (_ : Algebra K L) (_ : Algebra C L), IsScalarTower K F L ∧
      IsScalarTower K C L ∧ Algebra.EssFiniteType C L := by
  let : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
  have h₁ : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hC : C ≤ (L).restrictScalars K := hc.trans (adjoin_le_iff.mpr (subset_adjoin F S))
  let i : C →+* L := (algebraMap C A).codRestrict L (fun x ↦ hC x.property)
  let : Algebra C L := i.toAlgebra
  have h₂ : IsScalarTower K C L := IsScalarTower.of_algebraMap_eq fun x ↦
    Subtype.ext (show algebraMap F A (algebraMap K F x) = algebraMap K A x from
      (IsScalarTower.algebraMap_apply K F A x).symm)
  refine ⟨_, _, h₁, h₂, fg_top_iff.mp ?_⟩
  obtain ⟨s, hfin, he⟩ := fg_def.mp (fg_top_iff.mpr (show Algebra.EssFiniteType K F by
    infer_instance))
  let t := algebraMap F L '' s
  let T := adjoin C t
  refine fg_def.mpr ⟨t, hfin.image _, top_unique ?_⟩
  have hF (x : F) : algebraMap F L x ∈ T := by
    have hle : (⊤ : IntermediateField K F) ≤
        (T.restrictScalars K).comap (IsScalarTower.toAlgHom K F L) := by
      rw [← he]
      exact adjoin_le_iff.mpr fun y hy ↦ subset_adjoin C t ⟨y, hy, rfl⟩
    exact hle (show x ∈ (⊤ : IntermediateField K F) from trivial)
  rintro ⟨x, hx⟩ _
  refine adjoin_induction F (s := S) (motive := fun z hz ↦ (⟨z, hz⟩ : L) ∈ T)
    ?_ hF (fun _ _ _ _ h h' ↦ T.add_mem h h') (fun _ _ h ↦ T.inv_mem h)
    (fun _ _ _ _ h h' ↦ T.mul_mem h h') hx
  exact fun z hz ↦ T.algebraMap_mem (⟨z, hs hz⟩ : C)

end

universe u

variable (K F A : Type u) [Field K] [Field F] [Field A]
    [Algebra K F] [Algebra F A] [Algebra K A]

local notation "C" => algebraicClosure K A
local notation "L" => adjoin F (C : Set A)

/-- Both changes of field in the compositum are algebraic. -/
theorem relative_constant_trdeg [Algebra.IsAlgebraic F A]
    [Algebra K L] [Algebra C L] [IsScalarTower K F L] [IsScalarTower K C L] :
    Algebra.trdeg C L = Algebra.trdeg K F := by
  have h := trdeg_add_eq K C (A := L)
  rw [trdeg_eq_zero (R := K) (A := C), zero_add, ← trdeg_add_eq K F,
    trdeg_eq_zero (R := F) (A := L), add_zero] at h
  exact h

end Nyll.NeukirchUchida.Horizontal
