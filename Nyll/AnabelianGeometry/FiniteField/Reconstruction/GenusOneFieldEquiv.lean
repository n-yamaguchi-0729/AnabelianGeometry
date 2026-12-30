/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.DoublePencilGeneration
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GenusOnePlaceComparison
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GenusOneScalarRigidity
public import Nyll.AnabelianGeometry.FunctionField.CofiniteGeneratorEquiv

/-!
# Reconstructing a twice-punctured genus-one function field

The normalized value correspondence determines the coefficient field.
Two double pencils then determine a semilinear field map inducing the
prescribed place map, including its values at both missing points.
-/

public section

namespace AlgebraicCurve.Modulus.MatchesNormalizedValues

open Divisor DoublePencil AnabelianGeometry.FunctionField

variable {K F G : Type*} [Field K] [IsAlgClosed K] [Field F] [Field G]
  [Algebra K F] [Algebra K G] [IsCurveOver K F] [IsCurveOver K G]
  [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K G]
  {e : Place K F ≃ Place K G} {p q : Place K F} {ρ : K ≃* K}

/-- Over an algebraically closed field of arbitrary characteristic, two
marked points on a genus-one curve suffice for the field reconstruction. -/
theorem exists_semilinear_of_genus_one (h : MatchesNormalizedValues e p q ρ)
    (hpr : ∀ A : Divisor K F, IsPrincipal (Finsupp.domCongr e A) ↔ A.IsPrincipal)
    (hg : genusFF K F = 1) (hg' : genusFF K G = 1) (hpq : p ≠ q) :
    ∃ (σ : K ≃+* K) (φ : F ≃+* G), (∀ a, σ a = ρ a) ∧
      (∀ a : K, φ (algebraMap K F a) = algebraMap K G (σ a)) ∧
      ∀ v f, (e v).ord (φ f) = v.ord f := by
  let σ := MulEquiv.toRingEquiv ρ (h.map_add_of_genus_one hpr hg hg' hpq)
  obtain ⟨r, x, y, _, hx, hy, ho, hv⟩ :=
    h.exists_matching_split_poles hpr hg hg' hpq Set.finite_empty
  obtain ⟨s, z, w, hsr, hz, hw, ho', hv'⟩ :=
    h.exists_matching_split_poles hpr hg hg' hpq (Set.finite_singleton r)
  have hrs : r ≠ s := fun he => hsr he.symm
  have : Infinite (Place K F) := IsCurveOver.infinite_places p
  obtain ⟨φ, hc, hxy, hzw⟩ := exists_ringEquiv_of_two_cofinite_generators σ e
    (hx.cofinite (σ := σ) hv) (hz.cofinite (σ := σ) hv') (hx.adjoin_pair hz hrs)
    (hy.adjoin_pair hw (e.injective.ne hrs))
  exact ⟨σ, φ, fun _ => rfl, hc, ord_eq_of_two_pencils (σ := σ) hg' hy hw hrs
    ho ho' hv hv' φ hc hxy hzw⟩

end AlgebraicCurve.Modulus.MatchesNormalizedValues
