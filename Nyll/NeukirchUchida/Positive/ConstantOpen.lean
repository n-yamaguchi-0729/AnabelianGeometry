/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.KummerCoefficients

/-! # Open subgroups obtained by imposing a finite field of constants -/

@[expose] public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField KummerMap

variable {P A l : Type*} [Field P] [Field A] [Field l] [Algebra P A]
    (H : OpenSubgroup Gal(A/P)) [Finite l] (i : l →+* A)

/-- Extend an open level by pointwise fixing a prescribed field of constants. -/
noncomputable def constantOpen [Algebra.IsIntegral P A] : OpenSubgroup Gal(A/P) :=
  ⟨H.toSubgroup ⊓ ⨅ x : l, MulAction.stabilizer Gal(A/P) (i x), by
    change IsOpen ((H : Set Gal(A/P)) ∩
      (↑(⨅ x : l, MulAction.stabilizer Gal(A/P) (i x)) : Set Gal(A/P)))
    rw [Subgroup.coe_iInf]
    exact H.isOpen.inter (isOpen_iInter_of_finite fun x ↦ stabilizer_isOpen_of_isIntegral (i x))⟩

variable [Algebra.IsIntegral P A]

theorem mem_constantOpen {g : Gal(A/P)} :
    g ∈ constantOpen H i ↔ g ∈ H ∧ ∀ x, g (i x) = i x := by
  change g ∈ H ∧ g ∈ ⨅ x : l, MulAction.stabilizer Gal(A/P) (i x) ↔ _
  rw [Subgroup.mem_iInf]
  rfl

theorem constantOpen_le : constantOpen H i ≤ H :=
  fun _ hg ↦ ((mem_constantOpen H i).mp hg).1

/-- Imposing constants does not change the subgroup acting trivially on
a larger field of constants. -/
theorem constantOpen_geometric {Ω : Type*} [Field Ω] (a : Ω →+* A) (j : l →+* Ω)
    {g : Gal(A/P)} (hg : ∀ z, g (a z) = a z) :
    g ∈ constantOpen H (a.comp j) ↔ g ∈ H := by
  rw [mem_constantOpen]
  exact ⟨And.left, fun h ↦ ⟨h, fun x ↦ hg (j x)⟩⟩

variable {Q B Ω : Type*} [Field Q] [Field B] [Field Ω] [Algebra Q B]
    {φ : Gal(A/P) ≃ₜ* Gal(B/Q)}

/-- On the other side the enlarged open level contains both the original
fixed field and the chosen copy of the same constants. -/
theorem imageFixedField_constantOpen {a : Ω →+* A} {b : Ω →+* B}
    (h : Horizontal.Aligned φ a b) (j : l →+* Ω) :
    imageFixedField φ H ≤ imageFixedField φ (constantOpen H (a.comp j)) ∧
      ∀ x : l, b (j x) ∈ imageFixedField φ (constantOpen H (a.comp j)) := by
  refine ⟨fixedField_le (Subgroup.map_mono
    (show (constantOpen H (a.comp j)).toSubgroup ≤ H.toSubgroup from constantOpen_le H _)),
    fun x ↦ (mem_fixedField_iff _ _).mpr ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨y, hy, hy'⟩ := h g (j x)
  have he : g (a (j x)) = a (j x) := ((mem_constantOpen H (a.comp j)).mp hg).2 x
  exact hy'.trans (congrArg b (a.injective (hy.symm.trans he)))

end Nyll.NeukirchUchida.Positive
