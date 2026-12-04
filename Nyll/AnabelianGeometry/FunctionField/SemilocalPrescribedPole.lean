/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FunctionField.MinimalPencilGeneration
public import Nyll.AnabelianGeometry.FunctionField.MinimalPencils
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.CanonicalDivisorGenusRiemannRoch
public import Nyll.AlgebraicCurves.Models.Points.InfinitePlace
public import Nyll.AlgebraicCurves.Places.Evaluation.RationalPlaceValues
public import Nyll.AlgebraicCurves.Places.ValuationRings.SemilocalUnits
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseIsRational
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SinglePointSectionOrder

/-!
# Minimal semilocal units with a prescribed simple pole

The existing simultaneous degree-genus divisor theorem supplies the auxiliary
divisor, including all boundary-pair vanishing conditions. A nonconstant
section has a simple pole at the chosen exterior point and distinct actual
values at every boundary point. Adding one allowed constant makes it an
original semilocal unit while preserving the pole and all distinct values.
-/

@[expose] public section

open AlgebraicCurve Module

namespace AnabelianGeometry.FunctionField

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]

/-- The existing finite-family divisor supplier gives all prescribed-pole
boundary-pair vanishing conditions while avoiding the entire specified finite set. -/
theorem exists_semilocal_prescribed_pole_divisor
    [DecidableEq (Place K F)] (W : Divisor K F) (g : ℕ)
    (hRR : ∀ D : Divisor K F,
      (ell D : ℤ) - ell (W - D) = Divisor.degree D + 1 - g)
    (S : Finset (Place K F)) (hS : S.Nonempty)
    (Q : Place K F) (T : Finset (Place K F)) :
    ∃ D : Divisor K F, 0 ≤ D ∧ Divisor.degree D = g ∧ ell D = 1 ∧
      (∀ P ∈ insert Q (S ∪ T), D P = 0) ∧
      ∀ P ∈ S, ∀ R ∈ S,
        ell (D + Finsupp.single Q 1 - Finsupp.single P 1 - Finsupp.single R 1) = 0 := by
  classical
  let C : Option S → Divisor K F := fun i => match i with
    | none => 0
    | some P => Finsupp.single P.val 1 - Finsupp.single Q 1
  have hC (i : Option S) : Divisor.degree (C i) = 0 := by
    cases i with
    | none => exact map_zero _
    | some P =>
      change Divisor.degree (Finsupp.single P.val 1 - Finsupp.single Q 1) = 0
      rw [map_sub, Divisor.degree_single, Divisor.degree_single,
        IsCurveOver.deg_eq_one_of_isAlgClosed P.val,
        IsCurveOver.deg_eq_one_of_isAlgClosed Q, sub_self]
  obtain ⟨t, ht, hfd, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  obtain ⟨M⟩ := CurveModel.nonempty_of_perfectField K F ⟨t, ht, hfd⟩
  have : Infinite (Place K F) := CurveModel.infinite_place M
  let B : Finset (Place K F) := insert Q (S ∪ T)
  let U : Set (Place K F) := Set.univ \ (B : Set (Place K F))
  have hU : U.Infinite := Set.infinite_univ.sdiff B.finite_toSet
  obtain ⟨D, hD, hdeg, hsupport, htranslate⟩ :=
    exists_simultaneous_degree_genus_divisor W g hRR C hC S hS U hU
  have hdim : ell D = 1 := by
    simpa only [C, sub_zero] using (htranslate none).1
  have hzero (P : Place K F) (hP : P ∈ B) : D P = 0 := by
    by_contra hDP
    exact (hsupport P (Finsupp.mem_support_iff.mpr hDP)).2 hP
  refine ⟨D, hD, hdeg, hdim, hzero, ?_⟩
  intro P hP R hR
  have h := (htranslate (some ⟨R, hR⟩)).2 P hP
  have heq : D - C (some ⟨R, hR⟩) - Finsupp.single P 1 =
      D + Finsupp.single Q 1 - Finsupp.single P 1 - Finsupp.single R 1 := by
    dsimp only [C]
    abel
  rwa [heq] at h

/-- A minimal original semilocal unit can have a simple pole at any exterior
place, be regular at any prescribed finite set avoiding that place, and have
pairwise distinct original values on the entire boundary. -/
theorem exists_minimal_semilocalUnit_prescribed_pole
    (S : Finset (Place K F)) (hS : S.Nonempty)
    (Q : Place K F) (hQ : Q ∉ S)
    (T : Finset (Place K F)) (hQT : Q ∉ T) :
    ∃ u : semilocalUnits (S : Set (Place K F)),
      IsMinimal (K := K) (u.val : F) ∧ Q.ord (u.val : F) = -1 ∧
      (∀ P ∈ T, 0 ≤ P.ord (u.val : F)) ∧
      Set.InjOn (fun P : Place K F => P.evalAt (u.val : F)) (S : Set (Place K F)) := by
  classical
  obtain ⟨P₀, hP₀⟩ := hS
  have : Nonempty (Place K F) := ⟨P₀⟩
  have : FiniteDimensional K (LSpace (0 : Divisor K F)) := finiteDimensional_lSpace_zero K F
  have hRat (P : Place K F) : P.IsRational :=
    P.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed P)
  have hC : ConstantsAreBase K F := constantsAreBase_of_exists_isRational P₀ (hRat P₀)
    (by rw [IsCurveOver.deg_eq_one_of_isAlgClosed]; exact one_ne_zero)
  obtain ⟨W, g, hRR⟩ := exists_canonicalDivisor_genus_riemannRoch K F
  obtain ⟨D, hD, hdeg, hdim, hDzero, hvanish⟩ :=
    exists_semilocal_prescribed_pole_divisor W g hRR S ⟨P₀, hP₀⟩ Q T
  let B : Divisor K F := D + Finsupp.single Q 1
  have hB : 0 ≤ B := add_nonneg hD (Finsupp.single_nonneg.mpr zero_le_one)
  have hBdeg : Divisor.degree B = (g : ℤ) + 1 := by
    change Divisor.degree (D + Finsupp.single Q 1) = (g : ℤ) + 1
    rw [map_add, hdeg, Divisor.degree_single, one_mul,
      IsCurveOver.deg_eq_one_of_isAlgClosed Q, Nat.cast_one]
  have htwo : 2 ≤ ell B := by
    have h := hRR B
    rw [hBdeg] at h
    omega
  obtain ⟨z, hz, hzc⟩ := exists_nonconstant_of_two_le_ell hC hB htwo
  have hz0 : z ≠ 0 := fun h => hzc ⟨0, (map_zero _).trans h.symm⟩
  have hzMinimal := isMinimal_of_mem_degree_genus_add_place hC W g hRR
    hD hdeg hdim Q hz hzc
  have hnot : z ∉ LSpace (B - Finsupp.single Q 1) := by
    intro h
    have hmem : z ∈ LSpace D := by
      simpa only [B, add_sub_cancel_right] using h
    rw [lSpace_eq_zero_of_ell_eq_one hC hD hdim, hC] at hmem
    exact hzc hmem
  have hzQ : Q.ord z = -1 := by
    have h := ord_eq_neg_of_mem_lSpace_not_mem_sub_single Q hz hnot
    have hDQ := hDzero Q (Finset.mem_insert_self _ _)
    simpa only [B, Finsupp.add_apply, hDQ, Finsupp.single_eq_same, zero_add] using h
  have hBzero (P : Place K F) (hP : P ∈ S ∪ T) : B P = 0 := by
    have hPQ : P ≠ Q := by
      intro h
      subst P
      exact (Finset.mem_union.mp hP).elim hQ hQT
    have hDP := hDzero P (Finset.mem_insert_of_mem hP)
    simp only [B, Finsupp.add_apply, hDP, Finsupp.single_eq_of_ne hPQ, add_zero]
  have hregular (P : Place K F) (hP : P ∈ S ∪ T) : 0 ≤ P.ord z := by
    have h := (mem_lSpace_iff_ord.mp hz).resolve_left hz0 P
    rwa [hBzero P hP, neg_zero] at h
  have hvalue (P : Place K F) (hP : P ∈ S) : P.HasValue z (P.evalAt z) :=
    P.hasValue_evalAt_of_ord_nonneg (hRat P) z hz0
      (hregular P (Finset.mem_union_left T hP))
  have hseparates : Set.InjOn (fun P : Place K F => P.evalAt z)
      (S : Set (Place K F)) := by
    intro P hP R hR hvalues
    by_contra hPR
    let y : F := z - algebraMap K F (P.evalAt z)
    have hy0 : y ≠ 0 := fun h => hzc ⟨P.evalAt z, (sub_eq_zero.mp h).symm⟩
    have hy : y ∈ LSpace B := (LSpace B).sub_mem hz
      (lSpace_mono hB (algebraMap_mem_lSpace_zero (P.evalAt z)))
    have hyP : P.HasValue y 0 := by
      simpa only [sub_self] using (hvalue P hP).sub (P.hasValue_algebraMap (P.evalAt z))
    have hyR : R.HasValue y 0 := by
      have hres : R.HasValue y (R.evalAt z - P.evalAt z) :=
        (hvalue R hR).sub (R.hasValue_algebraMap (P.evalAt z))
      rw [sub_eq_zero.mpr hvalues.symm] at hres
      exact hres
    have hfirst := mem_lSpace_sub_single_of_hasValue_zero P hy
      (hBzero P (Finset.mem_union_left T hP)) hyP
    have hsecondBound : (B - Finsupp.single P 1 : Divisor K F) R = 0 := by
      rw [Finsupp.sub_apply, hBzero R (Finset.mem_union_left T hR),
        Finsupp.single_eq_of_ne (Ne.symm hPR), sub_zero]
    let E : Divisor K F := B - Finsupp.single P 1 - Finsupp.single R 1
    have hsecond : y ∈ LSpace E :=
      mem_lSpace_sub_single_of_hasValue_zero R hfirst hsecondBound hyR
    have : FiniteDimensional K (LSpace E) := finiteDimensional_lSpace E
    have hzero : LSpace E = ⊥ :=
      Submodule.finrank_eq_zero.mp (hvanish P hP R hR)
    rw [hzero, Submodule.mem_bot] at hsecond
    exact hy0 hsecond
  obtain ⟨b, u, hu⟩ := exists_add_constant_semilocalUnit_of_isAlgClosed S ⟨P₀, hP₀⟩
    (fun P hP => hregular P (Finset.mem_union_left T hP))
  have huMinimal : IsMinimal (K := K) (u.val : F) := by
    rw [hu]
    simpa only [map_one, one_mul] using hzMinimal.affine hC 1 b one_ne_zero
  have huQ : Q.ord (u.val : F) = -1 := by
    rw [hu]
    by_cases hb : b = 0
    · rw [hb, map_zero, add_zero, hzQ]
    · have hlt : Q.ord z < Q.ord (algebraMap K F b) := by
        rw [hzQ, Q.ord_algebraMap]
        norm_num
      rw [Q.ord_add_eq_of_lt hz0 ((map_ne_zero (algebraMap K F)).mpr hb) hlt, hzQ]
  have huvalue (P : Place K F) (hP : P ∈ S) :
      P.evalAt (u.val : F) = P.evalAt z + b := by
    have hleft := P.hasValue_evalAt_of_ord_nonneg (hRat P) (u.val : F) u.val.ne_zero
      (by rw [u.property P hP])
    have hright : P.HasValue (u.val : F) (P.evalAt z + b) := by
      rw [hu]
      exact (hvalue P hP).add (P.hasValue_algebraMap b)
    exact hleft.unique hright
  refine ⟨u, huMinimal, huQ, ?_, ?_⟩
  · intro P hP
    apply P.ord_nonneg_of_mem
    rw [hu]
    exact add_mem (P.mem_of_ord_nonneg hz0 (hregular P (Finset.mem_union_right S hP)))
      (P.algebraMap_mem' b)
  · intro P hP R hR hvalues
    apply hseparates hP hR
    exact add_right_cancel ((huvalue P hP).symm.trans (hvalues.trans (huvalue R hR)))

end AnabelianGeometry.FunctionField
