/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.FixedField
public import Nyll.GaloisCohomology.Topology.GaloisRestrictionScalars
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # The absolute Galois group of the fixed field of a closed subgroup -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Detection

open IntermediateField

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    (U : OpenSubgroup Gal(A/K))

local notation "E" => fixedField U.toSubgroup

section Galois

variable [IsGalois K A]

theorem openDegree : Module.finrank K E = U.toSubgroup.index := by
  have h : (E).fixingSubgroup = U.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U.toSubgroup, U.isClosed⟩
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, h]

/-- Forgetting the larger base identifies the relative Galois group with the closed subgroup. -/
def closedGroupEquiv (H : Subgroup Gal(A/K)) (hH : IsClosed (H : Set Gal(A/K))) :
    Gal(A/fixedField H) ≃ₜ* H :=
  have h : (fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hH⟩
  let e := (fixedField H).fixingSubgroupEquiv.symm.trans (MulEquiv.subgroupCongr h)
  have hc : Continuous e.toEquiv :=
    (InfiniteGalois.restrictScalarsHom_continuous K (fixedField H) A).subtype_mk _
  ⟨e, hc, hc.homeoOfEquivCompactToT2.continuous_invFun⟩

theorem closedGroupEquiv_apply (H : Subgroup Gal(A/K)) (hH : IsClosed (H : Set Gal(A/K)))
    (g : Gal(A/fixedField H)) (a : A) : (closedGroupEquiv H hH g).val a = g a := rfl

/-- The specialization of `closedGroupEquiv` to an open subgroup. -/
abbrev openGroupEquiv : Gal(A/E) ≃ₜ* U := closedGroupEquiv U.toSubgroup U.isClosed

theorem openGroupEquiv_apply (g : Gal(A/E)) (a : A) :
    (openGroupEquiv U g).val a = g a := rfl

end Galois

variable [CharZero K] [IsAlgClosure K A]

/-- Comparison with the designated separable closure of the fixed field. -/
def openClosureEquiv : SeparableClosure E ≃ₐ[E] A := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  letI : IsAlgClosure E A := ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top
    (K := K) E⟩
  exact IsAlgClosure.equiv E _ _

/-- The open subgroup expressed in the separable-closure model. -/
def openSeparableEquiv : Gal(SeparableClosure E/E) ≃ₜ* U :=
  (conjugation (RingEquiv.refl E) (openClosureEquiv U).toRingEquiv
    (openClosureEquiv U).commutes).symm.trans (openGroupEquiv U)

theorem openSeparableEquiv_apply (σ : Gal(SeparableClosure E/E)) (x : SeparableClosure E) :
    (openSeparableEquiv U σ).val (openClosureEquiv U x) = openClosureEquiv U (σ x) := by
  let e := openClosureEquiv U
  change e (σ (e.symm (e x))) = e (σ x)
  rw [e.symm_apply_apply]

end Nyll.NeukirchUchida.Detection
