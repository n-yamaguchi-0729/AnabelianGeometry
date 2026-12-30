/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.LevelNormRank

/-! # A finite model with both ambient scalar towers -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

universe w

variable {K : Type*} {A : Type w} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    (H : OpenSubgroup Gal(A/perfectClosure K A))

local notation "F" => fixedField H.toSubgroup

/-- Choose the model with its two compatible embeddings into the
algebraic closure, retaining lifts of any prescribed finite set. -/
theorem exists_embedded_level_model {s : Set (fixedField H.toSubgroup)} (hs : s.Finite) :
    ∃ (M : Type w) (_ : Field M) (_ : Algebra K M) (_ : FiniteDimensional K M)
      (_ : Algebra M A) (_ : IsScalarTower K M A)
      (_ : Algebra M F) (_ : IsScalarTower M F A) (_ : IsPurelyInseparable M F),
      ∀ x ∈ s, ∃ y : M, algebraMap M A y = (x : A) := by
  let _ : Algebra K F := Algebra.compHom F (algebraMap K (perfectClosure K A))
  obtain ⟨M, hM, hP, ht⟩ := exists_open_level_model H hs
  let _ : Algebra M A := Algebra.compHom A (algebraMap M F)
  have hMA : IsScalarTower M F A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hKA : IsScalarTower K M A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ⟨M, inferInstance, inferInstance, hM, inferInstance, hKA,
    inferInstance, hMA, hP, fun x hx ↦ ⟨⟨x, ht hx⟩, rfl⟩⟩

end Nyll.NeukirchUchida.Positive
