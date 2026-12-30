/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncPlaceRatFuncTower
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCanonicalDensity
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelMovingSectionOrder
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelReducedGauss

/-! # Simple zeros and Gauss incidence of a general canonical section -/

public section

universe u

open Filter

namespace AlgebraicCurve

namespace Constructible.LinearFamily

/-- A finite basis makes the universal vector a linear family on the
space of coefficients. -/
theorem of_basis {K I V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite I]
    (b : Module.Basis I K V) :
    LinearFamily (tuple K I) (fun x => b.equivFun.symm x) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  have h (s : Finset I) :
      LinearFamily (tuple K I) (fun x => ∑ i ∈ s, x i • b i) := by
    induction s using Finset.induction_on with
    | empty =>
      exact (const (0 : V)).congr fun _ => by rw [Finset.sum_empty]
    | insert i s hi ih =>
      have hc : Scalar (tuple K I) (fun x => x i) :=
        (Scalar.regular (tuple K I) (MvPolynomial.X i)).congr fun x => tuple_X x i
      refine (((const (b i)).smul hc).add ih).congr fun x => ?_
      rw [Finset.sum_insert hi]
  exact (h Finset.univ).congr fun x => (b.equivFun_symm_apply x).symm

variable {K F I A : Type u} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [IsCurveOver K F] [Algebra.EssFiniteType K F] {W : Divisor K F}
  [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K} {f : I → LSpace W}

/-- A nonzero section is reduced exactly when there is no point of
vanishing order at least two. -/
theorem reduced (p : Place K F) (hf : LinearFamily x f) :
    Family x (fun i => (f i).val ≠ 0 ∧ ∀ P, (Divisor.divOf (K := K) (f i).val + W) P ≤ 1) := by
  have hb : Family x (fun i => ∃ P, (f i).val ≠ 0 ∧
      2 ≤ (Divisor.divOf (K := K) (f i).val + W) P) := by
    apply Family.exists_point p
    intro J B _ _ y v P hv hP
    exact (hf.subst hv).order_lower p hP 2
  refine (hf.value.zero.compl.inter hb.compl).congr fun i => ?_
  refine and_congr_right fun hn => ?_
  constructor
  · intro h P
    by_contra! hlt
    exact h ⟨P, hn, by omega⟩
  · rintro h ⟨P, _, hP⟩
    exact (not_le.mpr (lt_of_le_of_lt (h P) (by decide : (1 : ℤ) < 2))) hP

end Constructible.LinearFamily

namespace Divisor

open Constructible

variable {K F I : Type u} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [IsCurveOver K F] [Algebra.EssFiniteType K F] {W : Divisor K F} [Finite I]

/-- Outside a hypersurface in the coefficient space, a canonical section
is nonzero with only simple zeros and admits a regular theta subdivisor. -/
theorem eventually_general_canonical (hw : IsCanonicalClass W)
    (hg : 2 ≤ genusFF K F) (b : Module.Basis I K (LSpace W)) :
    ∀ᶠ x in general K I, (b.equivFun.symm x).val ≠ 0 ∧
      (∀ P, (divOf (b.equivFun.symm x).val + W : Divisor K F) P ≤ 1) ∧
      ∃ X, GaussIncidence X (divOf (b.equivFun.symm x).val + W) := by
  obtain ⟨z, ht, hfd, hs⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  obtain ⟨p⟩ :=
    nonempty_place_of_transcendental_of_finiteDimensional K z ht hfd
  have hr := (((LinearFamily.of_basis b).reduced p).dichotomy (tuple_generic K I)).resolve_right
    (frequently_reduced_canonical p hw hg b)
  filter_upwards [hr] with x hx
  obtain ⟨hn, hred⟩ := hx
  have hm : divOf (b.equivFun.symm x).val + W ∈ completeLinearSystem W := by
    refine ⟨(effective_divOf_add_iff hn).mpr (b.equivFun.symm x).property, ?_⟩
    rw [add_sub_cancel_right]
    exact mem_principal.mp (divOf_mem_principal hn)
  obtain ⟨he, hc⟩ := (mem_canonicalSystem_iff p hw _).mp hm
  exact ⟨hn, hred, exists_gaussIncidence_of_reduced p hc he hred⟩

end Divisor

end AlgebraicCurve
