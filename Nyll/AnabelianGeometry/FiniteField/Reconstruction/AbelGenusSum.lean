/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.PointedPicard
public import Nyll.AlgebraicCurves.Divisors.Principal.MemPrincipalEllPosAdd
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelOpenSums
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaIntersection

/-!
# Two properties of the degree-g Abel map

Riemann–Roch gives surjectivity. Choosing points independently in the canonical
system gives a fiber with just one effective divisor and finitely many orderings.
-/

public section

namespace AlgebraicCurve.Divisor

universe u

variable {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F]

/-- Over an algebraically closed field an effective divisor of degree n
can be listed as n points, including repetitions. -/
theorem exists_tuple_sum_eq_of_effective {n : ℕ} {D : Divisor K F}
    (hD : 0 ≤ D) (hd : D.degree = n) :
    ∃ t : Fin n → Place K F, (∑ i, Finsupp.single (t i) 1 : Divisor K F) = D := by
  induction n generalizing D with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rw [Fin.sum_univ_zero, effective_zero hD (hd.trans Nat.cast_zero)]
  | succ n ih =>
    have hne : D ≠ 0 := by
      intro he
      rw [he, map_zero] at hd
      omega
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hs : 0 ≤ D - Finsupp.single v 1 := by
      apply sub_nonneg.mpr
      intro u
      by_cases h : v = u
      · subst u
        rw [Finsupp.single_eq_same]
        have hn := Finsupp.mem_support_iff.mp hv
        have hv' : 0 ≤ D v := hD v
        omega
      · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
        exact hD u
    obtain ⟨t, ht⟩ := ih hs (by
      rw [map_sub, hd, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
        Nat.cast_one, one_mul]
      omega)
    refine ⟨Fin.cons v t, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, ht, add_sub_cancel]


private theorem abelTupleClass (p : Place K F) (hp : p.deg = 1)
    {n : ℕ} (t : Fin n → Place K F) :
    H1Gm.ofPic0 K F (∑ i, Pic0.placeDifference p hp (t i)) =
      H1Gm.mk (∑ i, Finsupp.single (t i) 1) - H1Gm.mk (Finsupp.single p (n : ℤ)) := by
  let f : Divisor K F →+ Pic0 K F :=
    (Pic0.pointedClass p hp).comp (QuotientAddGroup.mk' principal)
  change H1Gm.ofPic0 K F (∑ i, f (Finsupp.single (t i) 1)) = _
  rw [← map_sum]
  exact (Pic0.ofPic0_pointedClass p hp (H1Gm.mk (∑ i, Finsupp.single (t i) 1))).trans
    (by rw [H1Gm.degree_mk, degree_sum_geometric_points])

variable [Algebra.EssFiniteType K F]

/-- Every class is a sum of g points, with the usual base point correction. -/
theorem exists_genus_tuple_of_pic0 (p : Place K F) (hp : p.deg = 1) (x : Pic0 K F) :
    ∃ t : Fin (genusFF K F) → Place K F, ∑ i, Pic0.placeDifference p hp (t i) = x := by
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  let B : Divisor K F := Finsupp.single p (genusFF K F : ℤ)
  let A := (D : Divisor K F) + B
  have hd : A.degree = genusFF K F := by
    rw [show A = (D : Divisor K F) + B from rfl, map_add, D.property, zero_add]
    unfold B
    rw [degree_single, hp, Nat.cast_one, mul_one]
  obtain ⟨W, hw⟩ := exists_canonicalDivisor_genusFF_riemannRoch K F
  have h := hw A
  rw [hd] at h
  obtain ⟨E, he⟩ := (ell_pos_iff_completeLinearSystem_nonempty p A).mp (by omega)
  obtain ⟨t, ht⟩ := exists_tuple_sum_eq_of_effective he.1
    ((degree_of_mem_completeLinearSystem he).trans hd)
  refine ⟨t, H1Gm.ofPic0_injective K F ?_⟩
  rw [abelTupleClass, ht, H1Gm.ofPic0_mk]
  let f : Divisor K F →+ Pic K F := QuotientAddGroup.mk' principal
  have h0 : f (E - A) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr he.2
  unfold A at h0
  rw [map_sub, map_add, sub_eq_zero] at h0
  change f E - f B = f D
  rw [h0, add_sub_cancel_right]

/-- A nonspecial effective divisor of degree g gives a finite fiber of
the ordered sum of g pointed Abel images. -/
theorem exists_finite_genus_tuple_fiber (p : Place K F) (hp : p.deg = 1) :
    ∃ x : Pic0 K F, {t : Fin (genusFF K F) → Place K F |
      ∑ i, Pic0.placeDifference p hp (t i) = x}.Finite := by
  have : Infinite (Place K F) := IsCurveOver.infinite_places p
  obtain ⟨W, hw⟩ := exists_canonicalDivisor_genusFF_riemannRoch K F
  obtain ⟨u, hu, -⟩ := exists_simultaneous_ell_sub_points_zero id id
    Function.injective_id Function.injective_id W (fun _ : Empty => W) (genusFF K F)
    (isCanonicalClass_of_riemannRoch p hw).2.le (fun i => i.elim)
  let D : Divisor K F := ∑ i, Finsupp.single (u i) 1
  have h := hw D
  change ell (W - D) = 0 at hu
  rw [hu, show D.degree = genusFF K F from degree_sum_geometric_points u] at h
  obtain ⟨E, -, he⟩ := (ell_eq_one_iff_unique_representative p D).mp (by omega)
  refine ⟨∑ i, Pic0.placeDifference p hp (u i), ?_⟩
  refine (Set.Finite.pi' (t := fun _ : Fin (genusFF K F) => (E.support : Set (Place K F)))
    (fun _ => E.support.finite_toSet)).subset ?_
  intro t ht
  have h' := congrArg (H1Gm.ofPic0 K F) (Set.mem_ofPred.mp ht)
  rw [abelTupleClass, abelTupleClass, sub_left_inj] at h'
  let A : Divisor K F := ∑ i, Finsupp.single (t i) 1
  have hA (i : Fin (genusFF K F)) (_ : i ∈ Finset.univ) :
      (0 : Divisor K F) ≤ Finsupp.single (t i) 1 := Finsupp.single_nonneg.mpr zero_le_one
  have hmem : A ∈ completeLinearSystem D := by
    refine ⟨Finset.sum_nonneg hA, mem_principal.mp ((QuotientAddGroup.eq_zero_iff (A - D)).mp ?_)⟩
    let f : Divisor K F →+ Pic K F := QuotientAddGroup.mk' principal
    change f (A - D) = 0
    rw [map_sub, sub_eq_zero]
    exact h'
  intro i
  rw [← he A hmem, Finset.mem_coe, Finsupp.mem_support_iff]
  have hi : (1 : ℤ) ≤ A (t i) := by
    have hle : Finsupp.single (t i) 1 ≤ A := Finset.single_le_sum hA (Finset.mem_univ i)
    exact (Finsupp.single_eq_same (a := t i) (b := (1 : ℤ))).symm.le.trans (hle (t i))
  omega

end AlgebraicCurve.Divisor
