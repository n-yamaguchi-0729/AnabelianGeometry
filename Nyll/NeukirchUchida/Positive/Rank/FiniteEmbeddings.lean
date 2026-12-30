/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.FiniteStabilizers
public import Nyll.NeukirchUchida.Positive.PrimeDimension
public import Nyll.NeukirchUchida.Positive.Rank.FullCorrespondence

/-! # An embedding criterion for the finite extensions of one field -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

include k l in
/-- It suffices to embed each finite extension of the second field
into the first closure. The only constraints are one-sided inclusions
of the point stabilizers. The embeddings need not be equivariant,
surjective onto matched fields, or compatible across finite levels. -/
theorem realization_iff_finite_embeddings :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∀ D : IntermediateField L B, FiniteDimensional L D →
        ∃ i : D →+* A, ∀ (x : D) (g : Gal(A/K)), φ g x = x → g (i x) = i x := by
  constructor
  · rintro ⟨e, he⟩ D _
    exact ⟨e.toRingHom.comp (algebraMap D B), fun x g ↦
      (realization_iff_stabilizers k φ e).mp he g x⟩
  intro h
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k K)
  have he := trdeg_nat_of_iso k l φ hd
  apply (realization_iff_finite_stabilizers k φ).mpr
  intro s
  let D := adjoin L (s : Set B)
  have hD : FiniteDimensional L D := finiteDimensional_adjoin
    (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  obtain ⟨i, hi⟩ := h D hD
  let _ : Algebra l D := ((algebraMap L D).comp (algebraMap l L)).toAlgebra
  have : IsScalarTower l L D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨e, he⟩ := extend_level_embedding k l hd he (algebraMap D B)
    (IsScalarTower.algebraMap_apply L D B) i
  refine ⟨e, fun b hb g hg ↦ ?_⟩
  let x : D := ⟨b, subset_adjoin _ _ hb⟩
  change g (e (algebraMap D B x)) = e (algebraMap D B x)
  rw [he]
  exact hi x g hg

end Nyll.NeukirchUchida.Positive
