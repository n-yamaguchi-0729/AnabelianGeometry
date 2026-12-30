/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDivisorPartition
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelMovingClasses
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Two kernels cannot partition the geometric points

We move an arbitrary degree-zero class by a tuple of points killed
by the first map. Its complementary part is killed by the second.
The simultaneous fibers in bounded degree are finite, so that part
can be forced to vanish. This replaces a density estimate by a
Riemann–Roch argument over the algebraic closure.
-/

public section

universe u

namespace AlgebraicCurve.Divisor

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsCurveOver K F] {A B : Type*} [AddCommGroup A] [AddCommGroup B]
  (f : Pic K F →+ A) (g : Pic K F →+ B)
  (hker : Set.Finite {z : Pic K F | f z = 0 ∧ g z = 0 ∧ H1Gm.degree K F z = 0})

include hker in
private theorem finite_joint_fiber_of_bounded_degree (a : A) (m : ℤ) :
    Set.Finite {z : Pic K F | f z = a ∧ g z = 0 ∧ H1Gm.degree K F z ∈ Set.Icc 0 m} := by
  let Z (n : ℤ) := {z : Pic K F | f z = a ∧ g z = 0 ∧ H1Gm.degree K F z = n}
  have hz (n : ℤ) : (Z n).Finite := by
    rcases (Z n).eq_empty_or_nonempty with h | ⟨x, hx, hx', hd⟩
    · exact h.symm ▸ Set.finite_empty
    refine (hker.image (fun z => z + x)).subset ?_
    rintro y ⟨hy, hy', he⟩
    refine ⟨y - x, ⟨?_, ?_, ?_⟩, sub_add_cancel _ _⟩
    · rw [map_sub, hy, hx, sub_self]
    · rw [map_sub, hy', hx', sub_self]
    · rw [map_sub, he, hd, sub_self]
  have hu : (⋃ n ∈ Set.Icc 0 m, Z n).Finite :=
    (Set.finite_Icc 0 m).biUnion fun n _ => hz n
  refine hu.subset ?_
  rintro z ⟨he, he', hd⟩
  exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hd, he, he', rfl⟩⟩

variable [IsAlgClosed K] [Algebra.EssFiniteType K F]

include hker in
/-- Suppose that outside finitely many exceptions the class of every
geometric point lies in one of two kernels. If their degree-zero
intersection is finite, the kernel containing infinitely many points
contains every degree-zero class. -/
theorem vanishes_of_infinite_kernel_and_alternative
    (S : Set (Place K F)) (hs : S.Finite)
    (hu : Set.Infinite {v : Place K F | f (H1Gm.mk (Finsupp.single v 1)) = 0})
    (halt : ∀ v ∉ S, f (H1Gm.mk (Finsupp.single v 1)) = 0 ∨
      g (H1Gm.mk (Finsupp.single v 1)) = 0)
    (z : Pic K F) (hz : H1Gm.degree K F z = 0) : f z = 0 := by
  obtain ⟨D, rfl⟩ := H1Gm.mk_surjective z
  let q : Divisor K F →+ Pic K F := QuotientAddGroup.mk' principal
  have hd : D.degree = 0 := hz
  obtain ⟨t, E, hE, hS, hA⟩ := exists_translate_avoiding_finite_classes _ S hu hs _
    (finite_joint_fiber_of_bounded_degree f g hker (f (q D)) (genusFF K F)) D hd
  let T := ∑ j, Finsupp.single (t j).val (1 : ℤ)
  have he : q E = q (D + T) := by
    rw [← sub_eq_zero, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (mem_principal.mpr hE.2)
  have ht : f (q T) = 0 := by
    unfold T
    rw [map_sum, map_sum]
    exact Finset.sum_eq_zero fun j _ => (t j).property
  have he' : f (q E) = f (q D) := by rw [he, map_add, map_add, ht, add_zero]
  have hdeg : E.degree = ↑(genusFF K F) := by
    have e : degree (E - (D + T)) = 0 := degree_eq_zero_of_isPrincipal hE.2
    have hv : degree T = ↑(genusFF K F) := degree_sum_geometric_points fun j => (t j).val
    rwa [map_sub, map_add, hd, zero_add, hv, sub_eq_zero] at e
  obtain ⟨W, hw, hw', hf, hg⟩ := exists_effective_part_of_alternative
    (f.comp q) (g.comp q) E hE.1 (fun v hv => halt v fun h => hv (hS v h))
  change f (q W) = f (q E) at hf
  have hwdeg : degree W ≤ degree E := by
    have h := degree_nonneg_of_nonneg (D := E - W) (sub_nonneg.mpr hw')
    rwa [map_sub, sub_nonneg] at h
  have hzero := hA W hw hw' ⟨hf.trans he', hg, degree_nonneg_of_nonneg hw, hwdeg.trans_eq hdeg⟩
  change f (q D) = 0
  rw [← he', ← hf, hzero, map_zero, map_zero]

end AlgebraicCurve.Divisor
