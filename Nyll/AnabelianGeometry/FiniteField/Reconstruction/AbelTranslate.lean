/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardDegree
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCanonicalSystems
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelIndependentPoints
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDegreeOne
public import Nyll.JacobianVarieties.Picard.Torsion.PicardFiniteTorsion

/-! # Finite intersections with nonzero translates of the Abel curve -/

public section

universe u

namespace AlgebraicCurve.Divisor

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)
local notation "cl" => (QuotientAddGroup.mk' (principal (K := K) (F := F)))

/-- In genus at least two, only finitely many differences of places
realize a prescribed nonprincipal degree-zero divisor. The first
coordinates are base points of a nonempty residual linear system. -/
theorem finite_places_translate (hg : 2 ≤ genusFF K F) {D : Divisor K F}
    (hd : degree D = 0) (hn : ¬IsPrincipal D) :
    {P : Place K F | ∃ Q, IsPrincipal (pt[Q] - (D + pt[P]))}.Finite := by
  obtain ⟨W, hw⟩ := exists_canonicalDivisor_genusFF_riemannRoch K F
  have hz : ¬0 < ell D := fun h => hn (mem_principal.mp (principal_of_section hd h))
  have he := hw D
  rw [hd] at he
  rcases (Set.eq_empty_or_nonempty {P : Place K F | ∃ Q, IsPrincipal (pt[Q] - (D + pt[P]))})
    with h | ⟨p, -⟩
  · rw [h]
    exact Set.finite_empty
  obtain ⟨E, hE⟩ :=
    (ell_pos_iff_completeLinearSystem_nonempty p (W - D)).mp (by omega)
  refine E.support.finite_toSet.subset ?_
  rintro P ⟨Q, hq⟩
  by_contra hP
  have hlt := ell_sub_point_lt_of_avoids P hE (Finsupp.notMem_support_iff.mp hP)
  have hp : 0 < ell (D + pt[P]) :=
    (ell_pos_iff_completeLinearSystem_nonempty P _).mpr
      ⟨pt[Q], Finsupp.single_nonneg.mpr zero_le_one, hq⟩
  have h := hw (D + pt[P])
  rw [← sub_sub, map_add, hd, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed] at h
  omega

/-- Every fiber of multiplication on the full Picard group is finite,
including when n is divisible by the characteristic. -/
theorem finite_pic_multiplication_fiber (n : ℕ) (hn : n ≠ 0) (c : Pic K F) :
    {z : Pic K F | n • z = c}.Finite := by
  have : Finite (Pic0.torsion K F n) := Pic0.finite_torsion_of_isAlgClosed n hn
  rcases (Set.eq_empty_or_nonempty {z : Pic K F | n • z = c}) with h | ⟨x, hx⟩
  · rw [h]
    exact Set.finite_empty
  refine (Set.finite_range
    (fun t : Pic0.torsion K F n => H1Gm.ofPic0 K F t.val + x)).subset ?_
  intro y hy
  have hz : n • (y - x) = 0 := by
    rw [nsmul_sub, show n • y = c from hy, show n • x = c from hx, sub_self]
  have hd : H1Gm.degree K F (y - x) = 0 := by
    have he := congrArg (H1Gm.degree K F) hz
    rw [map_nsmul, nsmul_eq_mul, map_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (Int.natCast_ne_zero.mpr hn)
  obtain ⟨t, ht, -⟩ := H1Gm.uniqueLift K F (y - x) hd
  have hm : t ∈ Pic0.torsion K F n := by
    apply Pic0.mem_torsion.mpr
    apply H1Gm.ofPic0_injective K F
    rw [map_zsmul, ht, natCast_zsmul, hz, map_zero]
  refine ⟨⟨t, hm⟩, ?_⟩
  change H1Gm.ofPic0 K F t + x = y
  rw [ht, sub_add_cancel]

/-- Even if we prescribe only a nonzero multiple of the difference
class, distinct pairs have just finitely many possible first coordinates. -/
theorem finite_places_multiple_translate (hg : 2 ≤ genusFF K F)
    (n : ℕ) (hn : n ≠ 0) (c : Pic K F) :
    {P : Place K F | ∃ Q, P ≠ Q ∧ n • cl (pt[Q] - pt[P]) = c}.Finite := by
  let S (z : Pic K F) := {P : Place K F | ∃ Q, P ≠ Q ∧ cl (pt[Q] - pt[P]) = z}
  have hs (z : Pic K F) : (S z).Finite := by
    rcases (S z).eq_empty_or_nonempty with h | ⟨p, q, hpq, he⟩
    · rw [h]
      exact Set.finite_empty
    have hd : degree (pt[q] - pt[p]) = 0 := by
      rw [map_sub, degree_single, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
        IsCurveOver.deg_eq_one_of_isAlgClosed, sub_self]
    have hn' : ¬IsPrincipal (pt[q] - pt[p]) := fun h =>
      hpq (eq_of_single_sub_single_principal_of_genus_pos (by omega) q p h).symm
    refine (finite_places_translate hg hd hn').subset ?_
    rintro P ⟨Q, -, hQ⟩
    refine ⟨Q, mem_principal.mp ((QuotientAddGroup.eq_zero_iff _).mp ?_)⟩
    rw [add_comm, ← sub_sub]
    exact (map_sub cl _ _).trans (sub_eq_zero.mpr (hQ.trans he.symm))
  have hf := (finite_pic_multiplication_fiber n hn c).biUnion fun z _ => hs z
  refine hf.subset ?_
  rintro P ⟨Q, hne, he⟩
  exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨he, Q, hne, rfl⟩⟩

end AlgebraicCurve.Divisor
