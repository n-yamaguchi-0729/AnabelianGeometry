/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.FullCorrespondence
public import Nyll.NeukirchUchida.Horizontal.ProlongationOrbit

/-! # The equivariant bijection of full-rank valuations -/

public section

namespace Nyll.NeukirchUchida.Positive

open scoped Pointwise

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) {d : ℕ} (hd : Algebra.trdeg k K = d)

local notation "Places" F:max E:max => {U : ValuationSubring E // ValueRankAtLeast F d U}

private noncomputable def fullMatch (u : Places K A) : Places L B :=
  let h := full_correspondence k l φ hd u.property
  ⟨h.choose, h.choose_spec.1⟩

private theorem fullMatch_inertia (u : Places K A) (g : Gal(A/K)) :
    g ∈ u.val.inertiaSubgroupIn K ↔ φ g ∈ (fullMatch k l φ hd u).val.inertiaSubgroupIn L :=
  (full_correspondence k l φ hd u.property).choose_spec.2.2 g

private theorem fullMatch_reverse (he : Algebra.trdeg l L = d) (u : Places K A) :
    fullMatch l k φ.symm he (fullMatch k l φ hd u) = u := by
  apply Subtype.ext
  have h := existsUnique_full_inertia l k φ.symm he (fullMatch k l φ hd u).property
  exact h.unique (fun g ↦ (fullMatch_inertia l k φ.symm he _ g).mp) fun g hg ↦
    (fullMatch_inertia k l φ hd u (φ.symm g)).mpr (by rwa [φ.apply_symm_apply])

/-- The bijection on all valuations with full rational rank on the
ground field, including those of non-discrete ordered type. -/
noncomputable def fullRankEquiv : Places K A ≃ Places L B where
  toFun := fullMatch k l φ hd
  invFun := fullMatch l k φ.symm (trdeg_nat_of_iso k l φ hd)
  left_inv := fullMatch_reverse k l φ hd (trdeg_nat_of_iso k l φ hd)
  right_inv := fullMatch_reverse l k φ.symm (trdeg_nat_of_iso k l φ hd) hd

/-- Preservation of full inertia, in the original absolute groups. -/
theorem fullRankEquiv_inertia (u : Places K A) (g : Gal(A/K)) :
    g ∈ u.val.inertiaSubgroupIn K ↔ φ g ∈ (fullRankEquiv k l φ hd u).val.inertiaSubgroupIn L :=
  fullMatch_inertia k l φ hd u g

/-- Decomposition inclusion already characterizes the bijection
when the target valuation has full rank. -/
theorem fullRankEquiv_eq_iff (u : Places K A) (w : Places L B) :
    fullRankEquiv k l φ hd u = w ↔ ∀ g ∈ u.val.decompositionSubgroup K,
      φ g ∈ w.val.decompositionSubgroup L := by
  constructor
  · rintro rfl g
    exact ((full_correspondence k l φ hd u.property).choose_spec.2.1 g).mp
  intro h
  apply Subtype.ext
  exact (existsUnique_full_inertia k l φ hd u.property).unique
    (fun g ↦ (fullRankEquiv_inertia k l φ hd u g).mp)
    (fun _ ↦ inertia_of_full_decomposition k l φ hd u.property w.property h)

/-- Preservation of decomposition in both directions. -/
theorem fullRankEquiv_decomposition (u : Places K A) (g : Gal(A/K)) :
    g ∈ u.val.decompositionSubgroup K ↔
      φ g ∈ (fullRankEquiv k l φ hd u).val.decompositionSubgroup L :=
  (full_correspondence k l φ hd u.property).choose_spec.2.1 g

omit [IsAlgClosure K A] [Infinite K] in
private theorem conjugate_stabilizer {U : ValuationSubring A} (g s : Gal(A/K)) :
    s ∈ (g • U).decompositionSubgroup K ↔ g⁻¹ * s * g ∈ U.decompositionSubgroup K := by
  unfold ValuationSubring.decompositionSubgroup
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj g U,
    Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

/-- Equivariance with respect to the absolute Galois actions. -/
theorem fullRankEquiv_smul (u v : Places K A) (g : Gal(A/K)) (hv : v.val = g • u.val) :
    (fullRankEquiv k l φ hd v).val = φ g • (fullRankEquiv k l φ hd u).val := by
  let w := fullRankEquiv k l φ hd u
  have hw : ValueRankAtLeast L d (φ g • w.val) := by
    rw [ValueRankAtLeast, Horizontal.restrict_smul]
    exact w.property
  suffices fullRankEquiv k l φ hd v = ⟨_, hw⟩ from congrArg Subtype.val this
  apply (fullRankEquiv_eq_iff k l φ hd v _).mpr
  intro s hs
  rw [hv, conjugate_stabilizer] at hs
  have he := (fullRankEquiv_decomposition k l φ hd u (g⁻¹ * s * g)).mp hs
  rw [map_mul, map_mul, map_inv] at he
  exact (conjugate_stabilizer _ _).mpr he

end Nyll.NeukirchUchida.Positive
