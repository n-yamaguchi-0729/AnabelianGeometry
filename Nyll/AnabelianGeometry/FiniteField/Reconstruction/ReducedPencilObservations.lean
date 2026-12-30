/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ReducedGaussMember

/-! # Three observations in a reduced canonical pencil -/

public section

namespace AlgebraicCurve.Divisor

open Filter

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [IsCurveOver K F] [Algebra.EssFiniteType K F] {W : Divisor K F}

/-- One complete canonical pencil works simultaneously for all generic
choices of three observation points. At each triple one may exclude a
single finite set of members and then select all remaining flags independently. -/
theorem exists_pencil_reduced_observations (p : Place K F) (hg : 2 ≤ genusFF K F)
    (hw : IsCanonicalClass W) :
    ∃ T : Divisor K F, ell (W - T) = 2 ∧
      ∀ᶠ Q in cofinite, ∀ᶠ P in cofinite, ∀ᶠ R in cofinite,
        ∃ S : Set (Divisor K F), S.Finite ∧
          ∀ D ∈ completeLinearSystem (W - T), D ∉ S →
            (∃ X, ReducedGaussMember W T D X) ∧
            (D + T) P = 0 ∧ (D + T) Q = 0 ∧ (D + T) R = 0 := by
  obtain ⟨T, ht, hred, hd, ha⟩ := exists_reduced_canonical_pencil p hg hw
  obtain ⟨B, hb⟩ :=
    (ell_pos_iff_completeLinearSystem_nonempty p _).mp (show 0 < ell (W - T) by omega)
  have hg' := eventually_canonical_member_reduced_gauss hw ht hred hd ha hb
  have hobs : ∀ᶠ P in cofinite, ∀ᶠ D in cofinite,
      D ∈ completeLinearSystem (W - T) → (D + T) P = 0 := by
    filter_upwards [B.support.eventually_cofinite_notMem, T.support.eventually_cofinite_notMem]
      with P hp hp'
    filter_upwards [eventually_pencil_member_avoids ha hb (Finsupp.notMem_support_iff.mp hp)]
      with D hD hd'
    rw [add_apply, hD hd', Finsupp.notMem_support_iff.mp hp', zero_add]
  refine ⟨T, ha, ?_⟩
  filter_upwards [hobs] with Q hq
  filter_upwards [hobs] with P hp
  filter_upwards [hobs] with R hr
  have h := hg'.and (hp.and (hq.and hr))
  refine ⟨_, eventually_cofinite.mp h, ?_⟩
  intro D hD hn
  obtain ⟨hgD, hpD, hqD, hrD⟩ := not_not.mp hn
  obtain ⟨X, α, hX, hα, he⟩ := hgD hD
  exact ⟨⟨X, hX, α, hα, he⟩, hpD hD, hqD hD, hrD hD⟩

end AlgebraicCurve.Divisor
