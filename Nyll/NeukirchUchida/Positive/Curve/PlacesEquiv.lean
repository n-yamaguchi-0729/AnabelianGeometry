/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.Orbit
public import Nyll.NeukirchUchida.Positive.Curve.Frobenius
public import Nyll.NeukirchUchida.Horizontal.Prolongation

/-! # The canonical bijection of the closed points of the two function fields -/

public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open AlgebraicCurve

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra (RatFunc k) K] [Algebra (RatFunc l) L]
    [IsScalarTower k (RatFunc k) K] [IsScalarTower l (RatFunc l) L]
    [FunctionField k K] [FunctionField l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "Places" F:max => {V : ValuationSubring F // V ≠ ⊤}

omit [IsAlgClosure K A] [Finite k] [Algebra (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] [FunctionField k K] in
/-- Every place has a prolongation to the chosen algebraic closure. -/
theorem curveAbove (v : Place k K) :
    ∃ u : Places A, u.val.comap (algebraMap K A) = v.toValuationSubring := by
  obtain ⟨U, hu⟩ := Horizontal.prolong (A := A) v.toValuationSubring
  refine ⟨⟨U, ?_⟩, hu⟩
  rintro rfl
  exact v.ne_top' (hu.symm.trans (top_unique fun x _ ↦ ValuationSubring.mem_top _))

include φ in
private theorem descend_place (v : Place k K) :
    ∃ w : Place l L, ∀ u : Places A, u.val.comap (algebraMap K A) = v.toValuationSubring →
      (curveEquiv k l φ u).val.comap (algebraMap L B) = w.toValuationSubring := by
  obtain ⟨u, hu⟩ := curveAbove (A := A) k v
  let t := curveEquiv k l φ u
  have ht : t.val.comap (algebraMap L B) ≠ ⊤ :=
    fun he ↦ t.property (t.val.eq_top_of_comap_eq_top he)
  obtain ⟨w, hw⟩ := curve_place l _ ht
  exact ⟨w, fun z hz ↦ (curveEquiv_comap k l φ z u (hz.trans hu.symm)).trans hw.symm⟩

private theorem reverse_place (v : Place k K) :
    (descend_place l k φ.symm (descend_place k l φ v).choose).choose = v := by
  obtain ⟨u, hu⟩ := curveAbove (A := A) k v
  have h := (descend_place l k φ.symm (descend_place k l φ v).choose).choose_spec
    (curveEquiv k l φ u) ((descend_place k l φ v).choose_spec u hu)
  conv_lhs at h => rw [← curveEquiv_symm, Equiv.symm_apply_apply]
  exact Place.ext (h.symm.trans hu)

/-- Every topological isomorphism induces a bijection of the actual
function field places, with arbitrary finite fields of definition. -/
def placeEquiv : Place k K ≃ Place l L where
  toFun v := (descend_place k l φ v).choose
  invFun w := (descend_place l k φ.symm w).choose
  left_inv := reverse_place k l φ
  right_inv := reverse_place l k φ.symm

/-- The bijections upstairs and downstairs commute with restriction of
valuation rings on every prolongation. -/
theorem placeEquiv_restrict (v : Place k K) (u : Places A)
    (hu : u.val.comap (algebraMap K A) = v.toValuationSubring) :
    (curveEquiv k l φ u).val.comap (algebraMap L B) = (placeEquiv k l φ v).toValuationSubring :=
  (descend_place k l φ v).choose_spec u hu

/-- The matching of closed points preserves their absolute norms.
This compares the actual residue fields even for different finite
fields of definition. -/
theorem placeEquiv_card (v : Place k K) :
    Nat.card v.ResidueField = Nat.card (placeEquiv k l φ v).ResidueField := by
  obtain ⟨u, hu⟩ := curveAbove (A := A) k v
  have he := curve_residue_card k l φ u.property (curveEquiv k l φ u).property
    ((curveEquiv_eq_iff k l φ u _).mp rfl)
  rwa [hu, placeEquiv_restrict k l φ v u hu] at he

/-- If the two fields of definition have the same cardinality the
usual degrees of the places also agree. -/
theorem placeEquiv_deg (hc : Nat.card k = Nat.card l) (v : Place k K) :
    v.deg = (placeEquiv k l φ v).deg := by
  let w := placeEquiv k l φ v
  have := FunctionField.finite_residueField k K v
  have := FunctionField.finite_residueField l L w
  have h : Nat.card v.ResidueField = Nat.card w.ResidueField := placeEquiv_card k l φ v
  rw [Module.natCard_eq_pow_finrank (K := k),
    Module.natCard_eq_pow_finrank (K := l) (V := w.ResidueField), hc] at h
  let := Fintype.ofFinite l
  have hl : 1 < Nat.card l := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  exact Nat.pow_right_injective hl h

end Nyll.NeukirchUchida.Positive
