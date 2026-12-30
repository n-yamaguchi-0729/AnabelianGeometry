/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Semilinear.AlgAutSmulPlace
public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AlgebraicCurves.Places.Restriction.OrdRestrictAlongEqNatCardAlgHom
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilRatios

/-!
# Conjugacy over a finite value or over infinity

For a Galois pencil, places in one fiber are conjugate. Using the
reciprocal coordinate includes the pole fiber in the same statement.
-/

public section

namespace AlgebraicCurve.Place

open IntermediateField

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {x : F} {a : K}
  {v w : Place K F}

open AlgebraicCurves.Places.Proofs in
open Place_ord_restrictAlong_eq_natCard_algHom_of_isGalois.ProofAuxKcA.HilbertB in
private theorem restrict_eq_of_value {E : IntermediateField K F}
    [Algebra.IsIntegral E F] (hE : K⟮x⟯ = E) (hx : Transcendental K x)
    (hv : v.HasValue x a) (hw : w.HasValue x a) : v.restrict E = w.restrict E := by
  subst E
  have hn : x ≠ algebraMap K F a := by
    rintro rfl
    exact hx (isAlgebraic_algebraMap a)
  have ho (u : Place K F) (hu : u.HasValue x a) : 0 < u.ord (x - algebraMap K F a) :=
    ((u.hasValue_iff_mem_and_eq_or_ord_sub_pos x a).mp hu).2.resolve_left hn
  exact (restrict_eq_basePlace x hx v a (ho v hv)).1.trans
    (restrict_eq_basePlace x hx w a (ho w hw)).1.symm

/-- Conjugacy in a fiber, with a single automorphism group for all
finite values as well as the pole fiber. -/
theorem exists_conjugate_of_pencil_fiber (hx : Transcendental K x)
    [FiniteDimensional K⟮x⟯ F] [IsGalois K⟮x⟯ F]
    (h : (∃ t : K, v.HasValue x t ∧ w.HasValue x t) ∨ (v.ord x < 0 ∧ w.ord x < 0)) :
    ∃ σ : F ≃ₐ[K⟮x⟯] F, σ.restrictScalars K • v = w := by
  have he : w.restrict K⟮x⟯ = v.restrict K⟮x⟯ := by
    rcases h with ⟨t, hv, hw⟩ | ⟨hv, hw⟩
    · exact restrict_eq_of_value rfl hx hw hv
    have hf : K⟮x⁻¹⟯ = K⟮x⟯ := by
      apply le_antisymm
      · exact adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self K x))
      · apply adjoin_simple_le_iff.mpr
        simpa only [inv_inv] using inv_mem (mem_adjoin_simple_self K x⁻¹)
    have ht : Transcendental K x⁻¹ := fun ht => hx (by simpa only [inv_inv] using ht.inv)
    exact restrict_eq_of_value hf ht (hasValue_inv_zero_of_pole hw) (hasValue_inv_zero_of_pole hv)
  obtain ⟨σ, hσ⟩ := exists_algEquiv_smul_eq_of_restrict_eq v w he
  rw [SemilinearAut.ofAlgAut_smul_place] at hσ
  exact ⟨σ, hσ⟩

end AlgebraicCurve.Place
