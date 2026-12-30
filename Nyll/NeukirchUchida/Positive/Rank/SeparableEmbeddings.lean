/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.FiniteStabilizers
public import Nyll.NeukirchUchida.Positive.PrimeDimension
public import Nyll.NeukirchUchida.Positive.Rank.FullCorrespondence

/-! # Restriction of the embedding test to finite Galois levels -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "T" => separableClosure L B
local notation "J" => FiniteGaloisIntermediateField L T

include k l in
/-- It suffices to embed a cofinal family of finite Galois
extensions in the separable closure of the second field. Powers of
Frobenius allow the finite tests in the full closure to descend. -/
theorem realization_iff_separable_embeddings :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∀ C : J, ∃ D ≥ C, ∃ i : D →+* A, ∀ (x : D) (g : Gal(A/K)),
        φ g (sepLevelMap D x) = sepLevelMap D x → g (i x) = i x := by
  constructor
  · rintro ⟨e, he⟩ C
    exact ⟨C, le_rfl, e.toRingHom.comp (sepLevelMap C), fun x g ↦
      (realization_iff_stabilizers k φ e).mp he g _⟩
  intro h
  obtain ⟨p, hp, hK, hL⟩ := common_prime_of_iso k l φ
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k K)
  apply (realization_iff_finite_stabilizers k φ).mpr
  intro s
  obtain ⟨C, hC⟩ := (s.finite_toSet.eventually_all.mpr
    (fun b _ ↦ eventually_at_level (L := L) p b)).exists
  obtain ⟨D, hD, i, hi⟩ := h C
  let _ : Algebra l D := ((algebraMap L D).comp (algebraMap l L)).toAlgebra
  have : IsScalarTower l L D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨e, he⟩ := extend_level_embedding k l hd (trdeg_nat_of_iso k l φ hd)
    (sepLevelMap D) (fun _ ↦ rfl) i
  refine ⟨e, fun b hb g hg ↦ ?_⟩
  obtain ⟨n, x, hx⟩ := hC b hb
  let y : D := ⟨x, hD x.property⟩
  have hy : sepLevelMap D y = b ^ p ^ n := hx
  have ht : φ g (sepLevelMap D y) = sepLevelMap D y := by rw [hy, map_pow, hg]
  have hf : e (b ^ p ^ n) = i y := by rw [← hy]; exact he y
  apply iterateFrobenius_inj A p n
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow g, ← map_pow e, hf]
  exact hi y g ht

end Nyll.NeukirchUchida.Positive
