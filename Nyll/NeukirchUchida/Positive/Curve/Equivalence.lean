/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.Transport

/-! # The canonical equivariant matching of all prolongations over function fields -/

public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open scoped Pointwise

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra (RatFunc k) K] [Algebra (RatFunc l) L]
    [IsScalarTower k (RatFunc k) K] [IsScalarTower l (RatFunc l) L]
    [FunctionField k K] [FunctionField l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "Places" F:max => {V : ValuationSubring F // V ≠ ⊤}

private def matched (u : Places A) : Places B :=
  let h := (curve_decomposition k l φ u.property).exists
  ⟨h.choose, h.choose_spec.1⟩

private theorem matched_iff (u : Places A) (g : Gal(A/K)) :
    g ∈ u.val.decompositionSubgroup K ↔ φ g ∈ (matched k l φ u).val.decompositionSubgroup L :=
  (curve_decomposition k l φ u.property).exists.choose_spec.2 g

private theorem reverse_match (u : Places A) : matched l k φ.symm (matched k l φ u) = u := by
  apply Subtype.ext
  refine curve_separation (K := K) k (matched l k φ.symm (matched k l φ u)).property
    u.property fun g ↦ ?_
  exact ((matched_iff l k φ.symm (matched k l φ u) (φ g)).trans (by
    rw [φ.symm_apply_apply])).symm.trans (matched_iff k l φ u g).symm

/-- A topological isomorphism of the absolute groups induces a
bijection of the nontrivial valuation rings of the algebraic closures. -/
def curveEquiv : Places A ≃ Places B where
  toFun := matched k l φ
  invFun := matched l k φ.symm
  left_inv := reverse_match k l φ
  right_inv := reverse_match l k φ.symm

/-- This is the unique matching respecting decomposition groups. -/
theorem curveEquiv_eq_iff (u : Places A) (w : Places B) :
    curveEquiv k l φ u = w ↔
      ∀ g : Gal(A/K), g ∈ u.val.decompositionSubgroup K ↔ φ g ∈ w.val.decompositionSubgroup L := by
  constructor
  · rintro rfl
    exact matched_iff k l φ u
  intro h
  apply Subtype.ext
  exact (curve_decomposition k l φ u.property).unique
    ⟨(curveEquiv k l φ u).property, matched_iff k l φ u⟩ ⟨w.property, h⟩

/-- The same bijection respects full inertia. -/
theorem curveEquiv_inertia (u : Places A) (g : Gal(A/K)) :
    g ∈ u.val.inertiaSubgroupIn K ↔
      φ g ∈ (curveEquiv k l φ u).val.inertiaSubgroupIn L :=
  curve_inertia k l φ u.property (curveEquiv k l φ u).property (matched_iff k l φ u) g

omit [IsAlgClosure K A] in
private theorem stabilizer_conj {U : ValuationSubring A} (g s : Gal(A/K)) :
    s ∈ (g • U).decompositionSubgroup K ↔ g⁻¹ * s * g ∈ U.decompositionSubgroup K := by
  unfold ValuationSubring.decompositionSubgroup
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj g U,
    Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

/-- Equivariance on prolongations in the algebraic closure. -/
theorem curveEquiv_smul (u v : Places A) (g : Gal(A/K)) (hv : v.val = g • u.val) :
    (curveEquiv k l φ v).val = φ g • (curveEquiv k l φ u).val := by
  have hw := Rigid.smul_coatom (φ g) (curve_coatom (K := L) l (curveEquiv k l φ u).property)
  let w : Places B := ⟨_, hw.1⟩
  suffices curveEquiv k l φ v = w from congrArg Subtype.val this
  apply (curveEquiv_eq_iff k l φ v w).mpr
  intro s
  have h := (curveEquiv_eq_iff k l φ u _).mp rfl (g⁻¹ * s * g)
  rw [map_mul, map_mul, map_inv] at h
  change _ ↔ φ s ∈ (φ g • (curveEquiv k l φ u).val).decompositionSubgroup L
  rw [hv, stabilizer_conj, stabilizer_conj]
  exact h

/-- Reversing the group isomorphism gives the inverse bijection. -/
theorem curveEquiv_symm : (curveEquiv k l φ).symm = curveEquiv l k φ.symm := by
  apply Equiv.ext
  intro w
  apply (Equiv.symm_apply_eq (curveEquiv k l φ)).mpr
  symm
  apply (curveEquiv_eq_iff k l φ _ _).mpr
  intro g
  have h := (curveEquiv_eq_iff l k φ.symm w _).mp rfl (φ g)
  rw [φ.symm_apply_apply] at h
  exact h.symm

end Nyll.NeukirchUchida.Positive
