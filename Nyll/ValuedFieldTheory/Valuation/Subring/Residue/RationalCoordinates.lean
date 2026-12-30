/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Reducing rational functions at a prescribed centre -/

public section

namespace ValuationSubring

open IsLocalRing MvPolynomial

variable {k A ι : Type*} [Field k] [Field A] [Algebra k A] (V : ValuationSubring A)
    (h : ∀ a : k, algebraMap k A a ∈ V)

/-- The coefficient field embeds into the residue field of a
place trivial on the coefficients. -/
@[expose] noncomputable def coefficientReduction : k →+* ResidueField V :=
  (residue V).comp ((algebraMap k A).codRestrict V h)

/-- A prescribed constant represents the reduction exactly when
the difference has strictly positive order. -/
theorem coefficientReduction_eq_iff (x : V) (a : k) :
    V.coefficientReduction h a = residue V x ↔
      (x : A) - algebraMap k A a ∈ V.nonunits := by
  change residue V ⟨algebraMap k A a, h a⟩ = residue V x ↔ _
  rw [eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← V.coe_mem_nonunits_iff]
  rfl

variable {x : ι → A} {c : ι → k} (hx : ∀ i, x i - algebraMap k A (c i) ∈ V.nonunits)

include hx

/-- Polynomial evaluation commutes with reduction of the coordinates. -/
theorem aeval_at_centre (P : MvPolynomial ι k) :
    ∃ y : V, (y : A) = aeval x P ∧ residue V y = V.coefficientReduction h (eval c P) := by
  let i := (algebraMap k A).codRestrict V h
  have hu (j) : x j ∈ V := by
    have he := V.add_mem _ _ (V.nonunits_subset (hx j)) (h (c j))
    rwa [sub_add_cancel] at he
  let u (j) : V := ⟨_, hu j⟩
  have he (j) : residue V (u j) = V.coefficientReduction h (c j) :=
    ((V.coefficientReduction_eq_iff h (u j) (c j)).mpr (hx j)).symm
  refine ⟨eval₂Hom i u P, ?_, ?_⟩
  · change V.subtype (eval₂Hom i u P) = _
    rw [map_eval₂Hom]
    rfl
  change residue V (eval₂Hom i u P) =
    V.coefficientReduction h (eval₂Hom (RingHom.id k) c P)
  rw [map_eval₂Hom, map_eval₂Hom]
  simp_rw [he]
  rfl

/-- For a rational expression only the denominator must be
avoided at the chosen centre. -/
theorem fraction_at_centre (P Q : MvPolynomial ι k) (hq : eval c Q ≠ 0) :
    ∃ y : V, (y : A) = aeval x P / aeval x Q ∧
      residue V y = V.coefficientReduction h (eval c P / eval c Q) := by
  obtain ⟨a, ha, ha'⟩ := V.aeval_at_centre h hx P
  obtain ⟨b, hb, hb'⟩ := V.aeval_at_centre h hx Q
  have hu : IsUnit b := (residue_ne_zero_iff_isUnit _).mp (by
    rw [hb']
    exact (map_ne_zero _).mpr hq)
  let z := (hu.unit⁻¹ : Vˣ).val
  have he : b * z = 1 := hu.unit.mul_inv
  have hz : (z : A) = (b : A)⁻¹ := (inv_eq_of_mul_eq_one_right (congrArg Subtype.val he)).symm
  have hz' : residue V z = (residue V b)⁻¹ :=
    (inv_eq_of_mul_eq_one_right (by rw [← map_mul, he, map_one])).symm
  refine ⟨a * z, ?_, ?_⟩
  · change (a : A) * (z : A) = _
    rw [ha, hz, hb, div_eq_mul_inv]
  rw [map_mul, hz', ha', hb', map_div₀, div_eq_mul_inv]

end ValuationSubring
