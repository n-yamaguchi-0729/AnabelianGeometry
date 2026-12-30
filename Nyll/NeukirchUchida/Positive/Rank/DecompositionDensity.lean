/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.InvariantFlags
public import Nyll.NeukirchUchida.Positive.Rank.RankDescent
public import Nyll.NeukirchUchida.Positive.Curve.Orbit
public import Mathlib.FieldTheory.KrullTopology

/-! # Density of full-rank decomposition groups -/

public section

universe u v

open scoped Pointwise Topology

namespace Nyll.NeukirchUchida.Positive

variable {K : Type u} {A : Type v} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    (k : Type*) [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K] {d : ℕ}

/-- On every finite normal level, a given automorphism has a lift to a full-rank
decomposition group. The place on the finite level can be chosen integral on any
specified finite set. Normal extensions need not be separable here. -/
theorem exists_full_decomposition_lift (hd : Algebra.trdeg k K = d)
    (E : IntermediateField K A) [FiniteDimensional K E] [Normal K E]
    (s : Set E) (hs : s.Finite) (g : Gal(A/K)) :
    ∃ U : ValuationSubring A, s ⊆ U.comap (algebraMap E A) ∧ ValueRankAtLeast K d U ∧
      ∃ t : Gal(A/E), g * t.restrictScalars K ∈ U.decompositionSubgroup K := by
  let _ : Algebra k E := ((algebraMap K E).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.EssFiniteType k E := Algebra.EssFiniteType.comp k K E
  have : IsAlgClosure E A :=
    ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) E⟩
  let σ := g.restrictNormal E
  have hp : σ.restrictScalars k ^ orderOf σ = 1 := by
    change AlgEquiv.restrictScalarsHom k σ ^ orderOf σ = 1
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  obtain ⟨V, hsub, hσ, x, hx⟩ := exists_invariant_full_rank (σ.restrictScalars k)
    (orderOf_pos σ) hp (trdeg_finite_level k hd) s hs
  obtain ⟨U, hu⟩ := Horizontal.prolong (A := A) V
  have he : U.comap (algebraMap E A) = (g⁻¹ • U).comap (algebraMap E A) := by
    refine SetLike.ext fun z ↦ ?_
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap,
      ValuationSubring.mem_inv_pointwise_smul_iff]
    change algebraMap E A z ∈ U ↔ g (algebraMap E A z) ∈ U
    rw [← g.restrictNormal_commutes E]
    change z ∈ U.comap (algebraMap E A) ↔ σ z ∈ U.comap (algebraMap E A)
    rw [hu]
    exact (hσ z).symm
  obtain ⟨t, ht⟩ := closure_orbit he
  refine ⟨U, by rwa [hu], (rank_restrict_tower (L := K) E).mpr ⟨x, by rwa [hu]⟩, t, ?_⟩
  change (g * t.restrictScalars K) • U = U
  refine (mul_smul g (t.restrictScalars K) U).trans ?_
  exact (congrArg (fun W : ValuationSubring A ↦ g • W) ht).trans (smul_inv_smul g U)

/-- The union of the full-rank decomposition groups is dense in the absolute
Galois group of any finitely generated extension of a finite field. -/
theorem exists_full_decomposition_mem_open (hd : Algebra.trdeg k K = d)
    {O : Set Gal(A/K)} (ho : IsOpen O) (h : O.Nonempty) :
    ∃ U : ValuationSubring A, ValueRankAtLeast K d U ∧
      ∃ g : U.decompositionSubgroup K, g.val ∈ O := by
  obtain ⟨g, hg⟩ := h
  let S := (fun t : Gal(A/K) ↦ g * t) ⁻¹' O
  have hs : S ∈ 𝓝 (1 : Gal(A/K)) :=
    (ho.preimage (continuous_const.mul continuous_id)).mem_nhds
      (show g * 1 ∈ O by rwa [mul_one])
  obtain ⟨E, hf, hn, he⟩ := (krullTopology_mem_nhds_one_iff_of_normal K A S).mp hs
  obtain ⟨U, -, hu, t, ht⟩ := exists_full_decomposition_lift k hd E ∅ Set.finite_empty g
  have hfix : t.restrictScalars K ∈ E.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff E _).mpr fun x hx ↦ t.commutes (⟨x, hx⟩ : E)
  exact ⟨U, hu, ⟨_, ht⟩, he hfix⟩

end Nyll.NeukirchUchida.Positive
