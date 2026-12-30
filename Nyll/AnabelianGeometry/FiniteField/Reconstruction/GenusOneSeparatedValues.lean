/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GenusOnePencilFiber
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilMatchingOrders

/-!
# Separating three points by a double pencil

Hold one simple pole fixed. Each prohibited coincidence removes just
one choice for the other pole, by uniqueness in degree one.
-/

public section

namespace AlgebraicCurve.DoublePencil

open Divisor

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Algebra.EssFiniteType K F]
  {p q r s : Place K F}

private theorem exists_avoid_same (hg : genusFF K F = 1) (q : Place K F) (hpr : p ≠ r) :
    ∃ w : Place K F, ∀ Q : Place K F, Q ≠ w → ∀ x : F, SplitPoles x q Q →
      ¬Place.SamePencilFiber x p r := by
  obtain ⟨w, _, hw⟩ := existsUnique_partner hg p r q
  refine ⟨w, fun Q hn x hx hf => hn (hw Q ?_)⟩
  have ha := (Divisor.principal (K := K) (F := F)).neg_mem
    (mem_principal.mpr (hx.principal_of_same hg hpr hf))
  rwa [neg_sub, mem_principal] at ha

/-- A normalized coordinate vanishing at the first mark and mapping
two further points into distinct nonzero finite fibers. The free pole
can be required to avoid any prescribed finite set. -/
theorem exists_separating_coordinate (hg : genusFF K F = 1) (hpq : p ≠ q)
    (hrp : r ≠ p) (hrq : r ≠ q) (hsp : s ≠ p) (hsq : s ≠ q) (hrs : r ≠ s)
    {S : Set (Place K F)} (hS : S.Finite) :
    ∃ (Q : Place K F) (x : F) (u : K), Q ∉ S ∧ SplitPoles x q Q ∧ p.HasValue x 0 ∧
      s.HasValue x 1 ∧ r.HasValue x u ∧ u ≠ 0 ∧ u ≠ 1 := by
  have : Infinite (Place K F) := IsCurveOver.infinite_places p
  obtain ⟨a, ha⟩ := exists_avoid_same hg q hrp
  obtain ⟨b, hb⟩ := exists_avoid_same hg q hsp
  obtain ⟨c, hc⟩ := exists_avoid_same hg q hrs
  obtain ⟨Q, hQ⟩ :=
    (((((((hS.insert a).insert b).insert c).insert p).insert q).insert r).insert s).exists_notMem
  simp only [Set.mem_insert_iff, not_or] at hQ
  obtain ⟨hs, hr, hq, hp, hQc, hQb, hQa, hQS⟩ := hQ
  obtain ⟨z, hz, hz₀⟩ := exists_coordinate hg (Ne.symm hq) hpq (Ne.symm hp)
  have hne : z ≠ 0 := fun he => hz.transcendental (he.symm ▸ isAlgebraic_zero)
  have ho : s.ord z = 0 := by
    apply le_antisymm _ (hz.regular hsq (Ne.symm hs))
    by_contra! hpos
    apply hb Q hQb z hz
    refine Or.inl ⟨0, ?_, hz₀⟩
    rw [Place.hasValue_iff_vanishesAt_sub, map_zero, sub_zero, Place.vanishesAt_iff]
    exact Or.inr hpos
  obtain ⟨x, hx₁, hm⟩ := exists_normalize_at_unit ho hne
  have hx : SplitPoles x q Q := ⟨hz.1, fun v => by rw [hm, hz.2]⟩
  have hx₀ : p.HasValue x 0 := by
    rw [Place.hasValue_iff_vanishesAt_sub, map_zero, sub_zero, Place.vanishesAt_iff] at hz₀ ⊢
    exact Or.inr ((hm p).symm ▸ hz₀.resolve_left hne)
  obtain ⟨u, hu, _⟩ := r.exists_hasValue_of_surjective
    (r.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed _))
    (r.mem_toValuationSubring_of_ord_nonneg (hx.regular hrq (Ne.symm hr)))
  exact ⟨Q, x, u, hQS, hx, hx₀, hx₁, hu,
    fun he => ha Q hQa x hx (Or.inl ⟨0, he ▸ hu, hx₀⟩),
    fun he => hc Q hQc x hx (Or.inl ⟨1, he ▸ hu, hx₁⟩)⟩

end AlgebraicCurve.DoublePencil
