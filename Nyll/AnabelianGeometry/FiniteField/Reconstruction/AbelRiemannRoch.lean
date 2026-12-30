/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.RROpensFinsetSubsetEllSubSumSingleEqZero
public import Nyll.AlgebraicCurves.Divisors.Principal.PrincipalHom
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseDegEqOne
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDivisorTransport

/-! # Recovering dimensions of complete linear systems from divisors -/

public section

namespace AlgebraicCurve.Divisor

variable {K F L : Type*} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [IsCurveOver K F]

private theorem finite_lSpace_of_place (p : Place K F) (D : Divisor K F) :
    FiniteDimensional K (LSpace D) := by
  have hconst := constantsAreBase_of_deg_eq_one p (IsCurveOver.deg_eq_one_of_isAlgClosed p)
  have : FiniteDimensional K (LSpace (0 : Divisor K F)) := by
    rw [hconst]
    infer_instance
  exact finiteDimensional_lSpace D

/-- The existence of an effective representative is exactly the existence
of a nonzero section of the divisor. -/
theorem ell_pos_iff_completeLinearSystem_nonempty (p : Place K F) (D : Divisor K F) :
    0 < ell D ↔ (completeLinearSystem D).Nonempty := by
  have : FiniteDimensional K (LSpace D) := finite_lSpace_of_place p D
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Module.finrank_pos_iff_exists_ne_zero.mp h
    have hne : (s : F) ≠ 0 := fun e => hs (Subtype.ext e)
    refine ⟨divOf (s : F) + D, ?_, ?_⟩
    · intro v
      rw [zero_apply, add_apply, divOf_coeff]
      have hv := (mem_lSpace_iff_ord.mp s.property).resolve_left hne v
      omega
    · rw [add_sub_cancel_right]
      exact mem_principal.mp (divOf_mem_principal hne)
  · rintro ⟨A, ha, ht⟩
    obtain ⟨f, hf, he⟩ := isPrincipal_iff_eq_divOf.mp ht
    have hmem : f ∈ LSpace D := by
      refine mem_lSpace_iff_ord.mpr (.inr ?_)
      intro v
      rw [← divOf_coeff (K := K), ← he, sub_apply]
      have hv : 0 ≤ A v := ha v
      omega
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨f, hmem⟩, fun hz => hf (congrArg Subtype.val hz)⟩

variable [Field L] [Algebra K L] [IsCurveOver K L]
  (e : Place K F ≃ Place K L)
  (he : ∀ A : Divisor K F, IsPrincipal (Finsupp.domCongr e A) ↔ A.IsPrincipal)

include he

/-- The dimension is bounded above by the number of point conditions that
kill all sections. A set of independent points realizes the bound. -/
private theorem ell_domCongr_le (p : Place K F) (D : Divisor K F) :
    ell (Finsupp.domCongr e D) ≤ ell D := by
  classical
  have : Infinite (Place K F) := IsCurveOver.infinite_places p
  obtain ⟨S, _, hS⟩ := (Set.infinite_univ (α := Place K F)).exists_subset_card_eq
    (D.degree.toNat + 1)
  obtain ⟨T, _, hT, hdrop⟩ := RROpens.select_independent_points S
    (fun v _ => IsCurveOver.deg_eq_one_of_isAlgClosed v) D (by omega) (ell D) le_rfl
  let A : Divisor K F := ∑ v ∈ T, Finsupp.single v 1
  have hdeg : degree A = T.card :=
    RROpens.degree_points T (fun v _ => IsCurveOver.deg_eq_one_of_isAlgClosed v)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.mpr zero_le_one
  have hz : ell (D - A) = 0 := Nat.add_right_cancel (hdrop.trans (zero_add _).symm)
  have hzero : ell (Finsupp.domCongr e (D - A)) = 0 := by
    by_contra hn
    obtain ⟨B, hB, hB'⟩ :=
      (ell_pos_iff_completeLinearSystem_nonempty (e p) _).mp (Nat.pos_of_ne_zero hn)
    obtain ⟨B₀, rfl⟩ := (Finsupp.domCongr e).surjective B
    have hb : 0 ≤ B₀ := (domCongr_le_iff e 0 B₀).mp (by rw [map_zero]; exact hB)
    have hp : IsPrincipal (B₀ - (D - A)) := (he _).mp (by rw [map_sub]; exact hB')
    exact (Nat.ne_of_gt
      ((ell_pos_iff_completeLinearSystem_nonempty p _).mpr ⟨B₀, hb, hp⟩)) hz
  have : FiniteDimensional K (LSpace (Finsupp.domCongr e D)) :=
    finite_lSpace_of_place (e p) _
  have hb := ell_sub_ell_le_degree_sub_degree
    ((domCongr_le_iff e _ _).mpr (sub_le_self D hA))
  rw [hzero, degree_domCongr, degree_domCongr, map_sub, hdeg, hT] at hb
  omega

/-- The abstract point correspondence preserving principal divisors
recovers all section dimensions, with no field map supplied. -/
theorem ell_domCongr (p : Place K F) (D : Divisor K F) :
    ell (Finsupp.domCongr e D) = ell D := by
  have hr (B : Divisor K L) : IsPrincipal (Finsupp.domCongr e.symm B) ↔ B.IsPrincipal := by
    obtain ⟨A, rfl⟩ := (Finsupp.domCongr e).surjective B
    rw [← Finsupp.domCongr_symm, AddEquiv.symm_apply_apply, he]
  have h := ell_domCongr_le e.symm hr (e p) (Finsupp.domCongr e D)
  rw [← Finsupp.domCongr_symm, AddEquiv.symm_apply_apply] at h
  exact le_antisymm (ell_domCongr_le e he p D) h

end AlgebraicCurve.Divisor
