/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorTransport
public import Nyll.NeukirchUchida.Positive.Rank.FullBase

/-! # Equivariant recovery of all prolongations of divisors -/

public section

namespace Nyll.NeukirchUchida.Positive

open scoped Pointwise

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "Divs" k:max F:max E:max =>
  {U : ValuationSubring E // IsDivisorial k (U.comap (algebraMap F E))}

private noncomputable def divisorMatch (u : Divs k K A) : Divs l L B :=
  let h := divisorial_correspondence k l φ u.property
  ⟨h.choose, h.choose_spec.1⟩

private theorem divisorMatch_decomposition (u : Divs k K A) (g : Gal(A/K)) :
    g ∈ u.val.decompositionSubgroup K ↔
      φ g ∈ (divisorMatch k l φ u).val.decompositionSubgroup L :=
  (divisorial_correspondence k l φ u.property).choose_spec.2.1 g

private theorem divisorMatch_reverse (u : Divs k K A) :
    divisorMatch l k φ.symm (divisorMatch k l φ u) = u := by
  apply Subtype.ext
  refine (unique_divisor_image l k φ.symm (divisorMatch k l φ u).property).unique
    ⟨(divisorMatch l k φ.symm (divisorMatch k l φ u)).property.coatom,
      divisorMatch_decomposition l k φ.symm _⟩ ⟨u.property.coatom, fun g ↦ ?_⟩
  rw [divisorMatch_decomposition k l φ u, φ.apply_symm_apply]

/-- The canonical correspondence between prolongations of
divisorial valuations over finite coefficient fields. -/
noncomputable def divisorialEquiv : Divs k K A ≃ Divs l L B where
  toFun := divisorMatch k l φ
  invFun := divisorMatch l k φ.symm
  left_inv := divisorMatch_reverse k l φ
  right_inv := divisorMatch_reverse l k φ.symm

/-- Reversing the group isomorphism inverts the correspondence. -/
theorem divisorialEquiv_symm :
    (divisorialEquiv k l φ).symm = divisorialEquiv l k φ.symm := by
  apply Equiv.ext
  intro w
  apply (Equiv.symm_apply_eq (divisorialEquiv k l φ)).mpr
  exact (divisorMatch_reverse l k φ.symm w).symm

/-- Decomposition groups match at the lifted divisors. -/
theorem divisorialEquiv_decomposition (u : Divs k K A) (g : Gal(A/K)) :
    g ∈ u.val.decompositionSubgroup K ↔
      φ g ∈ (divisorialEquiv k l φ u).val.decompositionSubgroup L :=
  divisorMatch_decomposition k l φ u g

/-- Inertia groups, including wild inertia elements, correspond. -/
theorem divisorialEquiv_inertia (u : Divs k K A) (g : Gal(A/K)) :
    g ∈ u.val.inertiaSubgroupIn K ↔
      φ g ∈ (divisorialEquiv k l φ u).val.inertiaSubgroupIn L :=
  (divisorial_correspondence k l φ u.property).choose_spec.2.2 g

/-- The decomposition group alone characterizes the correspondence. -/
theorem divisorialEquiv_eq_iff (u : Divs k K A) (w : Divs l L B) :
    divisorialEquiv k l φ u = w ↔
      ∀ g : Gal(A/K), g ∈ u.val.decompositionSubgroup K ↔
        φ g ∈ w.val.decompositionSubgroup L := by
  refine ⟨fun h ↦ h ▸ divisorialEquiv_decomposition k l φ u, fun h ↦ ?_⟩
  exact Subtype.ext ((unique_divisor_image k l φ u.property).unique
    ⟨(divisorialEquiv k l φ u).property.coatom, divisorialEquiv_decomposition k l φ u⟩
    ⟨w.property.coatom, h⟩)

variable {d : ℕ}

private theorem divisorial_le (hd : Algebra.trdeg k K = d)
    (s : {S : ValuationSubring A // ValueRankAtLeast K d S})
    (u : Divs k K A) (h : s.val ≤ u.val) :
    (fullRankEquiv k l φ hd s).val ≤ (divisorialEquiv k l φ u).val :=
  refinement_of_coarse_decomposition k l φ hd s.property h u.property.coatom
    (divisorialEquiv k l φ u).property.coatom
    (fun g ↦ (fullRankEquiv_inertia k l φ hd s g).mp)
    (fun g ↦ (divisorialEquiv_decomposition k l φ u g).mp)

/-- All incidences of full-rank valuations with divisors are preserved. -/
theorem divisorialEquiv_refinement (hd : Algebra.trdeg k K = d)
    (s : {S : ValuationSubring A // ValueRankAtLeast K d S}) (u : Divs k K A) :
    s.val ≤ u.val ↔ (fullRankEquiv k l φ hd s).val ≤ (divisorialEquiv k l φ u).val := by
  refine ⟨divisorial_le k l φ hd s u, fun h ↦ ?_⟩
  have he := divisorial_le l k φ.symm (trdeg_nat_of_iso k l φ hd) _ _ h
  rwa [← fullRankEquiv_symm k l φ hd, ← divisorialEquiv_symm k l φ,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply] at he

/-- Equivariance follows by moving a single full refinement and
using uniqueness of its rank-one coarsening. -/
theorem divisorialEquiv_smul (u v : Divs k K A) (g : Gal(A/K)) (hv : v.val = g • u.val) :
    (divisorialEquiv k l φ v).val = φ g • (divisorialEquiv k l φ u).val := by
  obtain ⟨n, hd⟩ := u.property.dimension
  obtain ⟨S, hs, hr⟩ := u.property.refinement hd
  have ht : ValueRankAtLeast K (n + 1) (g • S) := by
    rw [ValueRankAtLeast, Horizontal.restrict_smul]
    exact hr
  have htv : g • S ≤ v.val := by
    rw [hv]
    exact ValuationSubring.pointwise_smul_le_pointwise_smul_iff.mpr hs
  have h₁ := divisorial_le k l φ hd ⟨g • S, ht⟩ v htv
  have h₂ := divisorial_le k l φ hd ⟨S, hr⟩ u hs
  rw [fullRankEquiv_smul k l φ hd ⟨S, hr⟩ ⟨g • S, ht⟩ g rfl] at h₁
  exact Rigid.coarsening_unique (divisorialEquiv k l φ v).property.coatom
    (Rigid.smul_coatom _ (divisorialEquiv k l φ u).property.coatom) h₁
    (ValuationSubring.pointwise_smul_le_pointwise_smul_iff.mpr h₂)

end Nyll.NeukirchUchida.Positive
