/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.FullEquivalence
public import Nyll.NeukirchUchida.Positive.Rank.FullFrobenius
public import Nyll.NeukirchUchida.Positive.Curve.Orbit

/-! # Full-rank valuations on the original finitely generated fields -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open Horizontal (ValueIndependent)
open scoped Pointwise

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {d : ℕ}

local notation "Places" F:max E:max => {U : ValuationSubring E // ValueRankAtLeast F d U}
local notation "Base" F:max => {V : ValuationSubring F // ∃ x : Fin d → Fˣ, ValueIndependent V x}

private theorem rankAbove (v : Base K) :
    ∃ u : Places K A, u.val.comap (algebraMap K A) = v.val := by
  obtain ⟨U, hU⟩ := Horizontal.prolong (A := A) v.val
  exact ⟨⟨U, by rw [ValueRankAtLeast, hU]; exact v.property⟩, hU⟩

variable [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K] [Infinite L]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (hd : Algebra.trdeg k K = d)

/-- The image on the original field depends only on the restriction
of the source valuation. -/
theorem fullRankEquiv_comap (u v : Places K A)
    (h : u.val.comap (algebraMap K A) = v.val.comap (algebraMap K A)) :
    (fullRankEquiv k l φ hd u).val.comap (algebraMap L B) =
      (fullRankEquiv k l φ hd v).val.comap (algebraMap L B) := by
  obtain ⟨g, hg⟩ := closure_orbit h
  rw [fullRankEquiv_smul k l φ hd u v g hg.symm, Horizontal.restrict_smul]

/-- Reversing the given isomorphism gives the inverse bijection. -/
theorem fullRankEquiv_symm : (fullRankEquiv k l φ hd).symm =
    fullRankEquiv l k φ.symm (trdeg_nat_of_iso k l φ hd) := by
  apply Equiv.ext
  intro w
  apply (Equiv.symm_apply_eq (fullRankEquiv k l φ hd)).mpr
  symm
  apply (fullRankEquiv_eq_iff k l φ hd _ _).mpr
  intro g hg
  apply (fullRankEquiv_decomposition l k φ.symm (trdeg_nat_of_iso k l φ hd) w (φ g)).mpr
  rwa [φ.symm_apply_apply]

private noncomputable def baseMatch (v : Base K) : Base L :=
  let w := fullRankEquiv k l φ hd (rankAbove (A := A) v).choose
  ⟨w.val.comap (algebraMap L B), w.property⟩

private theorem baseMatch_restrict (v : Base K) (u : Places K A)
    (hu : u.val.comap (algebraMap K A) = v.val) :
    (fullRankEquiv k l φ hd u).val.comap (algebraMap L B) = (baseMatch k l φ hd v).val :=
  fullRankEquiv_comap k l φ hd _ _ (hu.trans (rankAbove (A := A) v).choose_spec.symm)

private theorem reverse_base (he : Algebra.trdeg l L = d) (v : Base K) :
    baseMatch l k φ.symm he (baseMatch k l φ hd v) = v := by
  obtain ⟨u, hu⟩ := rankAbove (A := A) v
  have h := baseMatch_restrict l k φ.symm he (baseMatch k l φ hd v)
    (fullRankEquiv k l φ hd u) (baseMatch_restrict k l φ hd v u hu)
  conv_lhs at h => rw [← fullRankEquiv_symm k l φ hd, Equiv.symm_apply_apply]
  exact Subtype.ext (h.symm.trans hu)

/-- The induced bijection on all ground-field valuations of full
rational rank. No ordering or model of the ground fields is fixed. -/
noncomputable def fullBaseEquiv : Base K ≃ Base L where
  toFun := baseMatch k l φ hd
  invFun := baseMatch l k φ.symm (trdeg_nat_of_iso k l φ hd)
  left_inv := reverse_base k l φ hd (trdeg_nat_of_iso k l φ hd)
  right_inv := reverse_base l k φ.symm (trdeg_nat_of_iso k l φ hd) hd

/-- Restriction at every prolongation of a full-rank valuation. -/
theorem fullBaseEquiv_restrict (v : Base K) (u : Places K A)
    (hu : u.val.comap (algebraMap K A) = v.val) :
    (fullRankEquiv k l φ hd u).val.comap (algebraMap L B) = (fullBaseEquiv k l φ hd v).val :=
  baseMatch_restrict k l φ hd v u hu

/-- The finite residue fields of matching full-rank valuations have
equal cardinality on the original fields. -/
theorem fullBaseEquiv_card (v : Base K) :
    Nat.card (ResidueField v.val) = Nat.card (ResidueField (fullBaseEquiv k l φ hd v).val) := by
  obtain ⟨u, hu⟩ := rankAbove (A := A) v
  have h := full_residue_card k l φ hd u.property (fullRankEquiv k l φ hd u).property
    (fullRankEquiv_decomposition k l φ hd u)
  rwa [hu, fullBaseEquiv_restrict k l φ hd v u hu] at h

end Nyll.NeukirchUchida.Positive
