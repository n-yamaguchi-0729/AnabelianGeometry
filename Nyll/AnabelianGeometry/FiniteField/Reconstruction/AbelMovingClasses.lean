/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardDegree
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelMovingSystem

/-! # Avoiding all nonzero effective sub-divisors in prescribed classes -/

public section

universe u

namespace AlgebraicCurve.Divisor

variable {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Algebra.EssFiniteType K F]

/-- In addition to avoiding a prescribed finite set of points, the
translated system admits no nonzero effective part in any of a given
finite set of classes. One fixed effective representative per class
suffices, since the point avoidance holds in the whole linear system. -/
theorem exists_translate_avoiding_finite_classes
    (U S : Set (Place K F)) (hu : U.Infinite) (hs : S.Finite)
    (Z : Set (Pic K F)) (hz : Z.Finite) (D : Divisor K F) (hd : D.degree = 0) :
    ∃ (t : Fin (genusFF K F) → U) (E : Divisor K F),
      E ∈ completeLinearSystem (D + ∑ j, Finsupp.single (t j).val 1) ∧
      (∀ v ∈ S, E v = 0) ∧
      ∀ A : Divisor K F, 0 ≤ A → A ≤ E → H1Gm.mk A ∈ Z → A = 0 := by
  let I := {z : Pic K F | z ∈ Z ∧
    ∃ A : Divisor K F, 0 ≤ A ∧ H1Gm.mk A = z ∧ ∃ p, A p ≠ 0}
  have hI : I.Finite := hz.subset fun _ h => h.1
  have : Finite I := hI.to_subtype
  choose B hb he p hp using fun i : I => i.property.2
  obtain ⟨t, ⟨E, hE⟩, ha⟩ := exists_translate_avoiding_finite_set U (S ∪ Set.range p)
    hu (hs.union (Set.finite_range p)) D hd
  let T := D + ∑ j, Finsupp.single (t j).val 1
  refine ⟨t, E, hE, fun v hv => ha E hE v (Or.inl hv), ?_⟩
  intro A hA hle hZ
  apply Finsupp.ext
  intro v
  rw [zero_apply]
  by_contra hv
  let i : I := ⟨H1Gm.mk A, hZ, A, hA, rfl, v, hv⟩
  have hc : H1Gm.mk (B i) = H1Gm.mk A := he i
  have hP : B i - A ∈ principal := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change (QuotientAddGroup.mk' principal) (B i - A) = 0
    rw [map_sub, sub_eq_zero]
    exact hc
  have ht : E - A + B i ∈ completeLinearSystem T := by
    refine ⟨add_nonneg (sub_nonneg.mpr hle) (hb i), mem_principal.mp ?_⟩
    rw [show E - A + B i - T = (E - T) + (B i - A) by abel]
    exact AddSubgroup.add_mem _ (mem_principal.mpr hE.2) hP
  have h := ha _ ht (p i) (Or.inr ⟨i, rfl⟩)
  rw [add_apply] at h
  have h₁ : 0 ≤ (E - A) (p i) := (sub_nonneg.mpr hle : 0 ≤ E - A) (p i)
  have h₂ : 0 ≤ B i (p i) := hb i (p i)
  exact hp i (by omega)

end AlgebraicCurve.Divisor
