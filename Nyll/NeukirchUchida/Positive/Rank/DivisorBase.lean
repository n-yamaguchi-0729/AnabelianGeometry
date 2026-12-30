/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorEquivalence

/-! # Divisors and full rank valuations over the original fields -/

public section

namespace Nyll.NeukirchUchida.Positive

open Horizontal (ValueIndependent)
open scoped Pointwise

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]
    (k l : Type*) [Field k] [Field l] [Algebra k K] [Algebra l L]

local notation "Divs" k:max F:max E:max =>
  {U : ValuationSubring E // IsDivisorial k (U.comap (algebraMap F E))}
local notation "Base" k:max F:max => {V : ValuationSubring F // IsDivisorial k V}

/-- Every divisor has a prolongation, with no choice of model. -/
theorem divisorAbove (v : Base k K) :
    ∃ u : Divs k K A, u.val.comap (algebraMap K A) = v.val := by
  obtain ⟨U, hu⟩ := Horizontal.prolong (A := A) v.val
  exact ⟨⟨U, by rw [hu]; exact v.property⟩, hu⟩

/-- A fixed prolongation realizes every prescribed refinement of
the underlying base valuation. -/
theorem refine_above {T : ValuationSubring K} {U : ValuationSubring A}
    (h : T ≤ U.comap (algebraMap K A)) :
    ∃ S ≤ U, S.comap (algebraMap K A) = T := by
  obtain ⟨S, hs, he⟩ := Horizontal.refine_over U (T.residueValuationSubring _ h)
  refine ⟨S, hs, le_antisymm (fun a ha ↦ ?_) (fun a ha ↦ ?_)⟩
  · exact (residual_membership h ⟨a, hs ha⟩).mpr ((he ⟨a, hs ha⟩).mp ha)
  exact (he ⟨a, h ha⟩).mpr ((residual_membership h ⟨a, h ha⟩).mp ha)

variable [Finite k] [Finite l] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K] [Infinite L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

/-- Two lifts of the same divisor have images over the same divisor. -/
theorem divisorialEquiv_comap (u v : Divs k K A)
    (h : u.val.comap (algebraMap K A) = v.val.comap (algebraMap K A)) :
    (divisorialEquiv k l φ u).val.comap (algebraMap L B) =
      (divisorialEquiv k l φ v).val.comap (algebraMap L B) := by
  obtain ⟨g, hg⟩ := closure_orbit h
  rw [divisorialEquiv_smul k l φ u v g hg.symm, Horizontal.restrict_smul]

private noncomputable def divisorBaseMatch (v : Base k K) : Base l L :=
  let w := divisorialEquiv k l φ (divisorAbove (A := A) k v).choose
  ⟨w.val.comap (algebraMap L B), w.property⟩

private theorem divisorBaseMatch_restrict (v : Base k K) (u : Divs k K A)
    (hu : u.val.comap (algebraMap K A) = v.val) :
    (divisorialEquiv k l φ u).val.comap (algebraMap L B) = (divisorBaseMatch k l φ v).val :=
  divisorialEquiv_comap k l φ _ _ (hu.trans (divisorAbove (A := A) k v).choose_spec.symm)

private theorem reverse_divisor (v : Base k K) :
    divisorBaseMatch l k φ.symm (divisorBaseMatch k l φ v) = v := by
  obtain ⟨u, hu⟩ := divisorAbove (A := A) k v
  have h := divisorBaseMatch_restrict l k φ.symm (divisorBaseMatch k l φ v)
    (divisorialEquiv k l φ u) (divisorBaseMatch_restrict k l φ v u hu)
  conv_lhs at h => rw [← divisorialEquiv_symm k l φ, Equiv.symm_apply_apply]
  exact Subtype.ext (h.symm.trans hu)

/-- The induced bijection on divisorial valuations of the
original finitely generated fields. -/
noncomputable def divisorialBaseEquiv : Base k K ≃ Base l L where
  toFun := divisorBaseMatch k l φ
  invFun := divisorBaseMatch l k φ.symm
  left_inv := reverse_divisor k l φ
  right_inv := reverse_divisor l k φ.symm

/-- The base correspondence commutes with restriction at every lift. -/
theorem divisorialBaseEquiv_restrict (v : Base k K) (u : Divs k K A)
    (hu : u.val.comap (algebraMap K A) = v.val) :
    (divisorialEquiv k l φ u).val.comap (algebraMap L B) = (divisorialBaseEquiv k l φ v).val :=
  divisorBaseMatch_restrict k l φ v u hu

variable {d : ℕ}

local notation "Full" F:max => {T : ValuationSubring F // ∃ x : Fin d → Fˣ, ValueIndependent T x}

/-- Reversing the isomorphism inverts the full-rank base correspondence. -/
theorem fullBaseEquiv_inverse (hd : Algebra.trdeg k K = d) (t : Full K) :
    fullBaseEquiv l k φ.symm (trdeg_nat_of_iso k l φ hd)
    (fullBaseEquiv k l φ hd t) = t := by
  obtain ⟨S, hs⟩ := Horizontal.prolong (A := A) t.val
  have hr : ValueRankAtLeast K d S := by rw [ValueRankAtLeast, hs]; exact t.property
  have he := fullBaseEquiv_restrict l k φ.symm (trdeg_nat_of_iso k l φ hd)
    (fullBaseEquiv k l φ hd t)
    (fullRankEquiv k l φ hd ⟨S, hr⟩) (fullBaseEquiv_restrict k l φ hd t ⟨S, hr⟩ hs)
  conv_lhs at he => rw [← fullRankEquiv_symm k l φ hd, Equiv.symm_apply_apply]
  exact Subtype.ext (he.symm.trans hs)

private theorem base_incidence (hd : Algebra.trdeg k K = d)
    (t : Full K) (v : Base k K) (h : t.val ≤ v.val) :
    (fullBaseEquiv k l φ hd t).val ≤ (divisorialBaseEquiv k l φ v).val := by
  obtain ⟨u, hu⟩ := divisorAbove (A := A) k v
  obtain ⟨S, hs, hS⟩ := refine_above (U := u.val) (h.trans_eq hu.symm)
  have hr : ValueRankAtLeast K d S := by rw [ValueRankAtLeast, hS]; exact t.property
  rw [← fullBaseEquiv_restrict k l φ hd t ⟨S, hr⟩ hS, ← divisorialBaseEquiv_restrict k l φ v u hu]
  exact fun _ ha ↦ (divisorialEquiv_refinement k l φ hd ⟨S, hr⟩ u).mp hs ha

/-- Incidence also holds downstairs, with arbitrary choices
of prolongations eliminated. -/
theorem divisorialBaseEquiv_refinement (hd : Algebra.trdeg k K = d)
    (t : Full K) (v : Base k K) :
    t.val ≤ v.val ↔ (fullBaseEquiv k l φ hd t).val ≤ (divisorialBaseEquiv k l φ v).val := by
  refine ⟨base_incidence k l φ hd t v, fun h ↦ ?_⟩
  have he := base_incidence l k φ.symm (trdeg_nat_of_iso k l φ hd) _ _ h
  have hv : divisorialBaseEquiv l k φ.symm (divisorialBaseEquiv k l φ v) = v :=
    reverse_divisor k l φ v
  rwa [fullBaseEquiv_inverse k l φ hd t, hv] at he

end Nyll.NeukirchUchida.Positive
