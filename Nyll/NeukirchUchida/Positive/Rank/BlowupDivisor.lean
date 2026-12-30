/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorCriterion
public import Nyll.NeukirchUchida.Positive.Rank.DivisorPoles
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.BlowupCoordinates
public import Nyll.ValuedFieldTheory.Valuation.Subring.Nonunits

/-! # Divisorial specialization at a prescribed centre -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField AlgebraicCurve

variable {A : Type*} [Field A]

private theorem zero_of_parameter (F : Type*) [Field F] [Algebra F A]
    {t : A} (ht : Transcendental F t) :
    ∃ U : ValuationSubring A, U ≠ ⊤ ∧ (∀ a, algebraMap F A a ∈ U) ∧ t ∈ U.nonunits := by
  let E := F⟮t⁻¹⟯
  have : Algebra.EssFiniteType F E :=
    essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_singleton _))
  let x : E := AdjoinSimple.gen F (t⁻¹)
  have hx : Transcendental F x :=
    (transcendental_algebraMap_iff (algebraMap E A).injective).mp
      (fun h ↦ ht (IsAlgebraic.inv_iff.mp h))
  obtain ⟨V, _, hc, hv⟩ := exists_relative_divisorial_pole F hx
  obtain ⟨U, hu⟩ := Horizontal.prolong (A := A) V
  have hn : t⁻¹ ∉ U := by
    rw [← hu] at hv
    exact hv
  refine ⟨U, fun h ↦ hn (h.symm ▸ ValuationSubring.mem_top _), fun a ↦ ?_,
    U.mem_nonunits_iff_or.mpr (Or.inr hn)⟩
  rw [IsScalarTower.algebraMap_apply F E A, ← ValuationSubring.mem_comap, hu]
  exact hc _

variable {K C : Type*} [Field K] [Field C] [Algebra K A] [IsAlgClosure K A]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra.EssFiniteType (ZMod p) K]
    [Algebra (ZMod p) C] [Algebra C A]

/-- Every rational point in a transcendence basis is the centre
of a prime divisor. The ratios of the translated coordinates give
the requisite independent residues even at an inseparable level. -/
theorem blowup_divisor (hd : Algebra.trdeg (ZMod p) K = ↑(d + 1))
    {x : Fin (d + 1) → A} (hx : IsTranscendenceBasis C x) (c : Fin (d + 1) → C) :
    ∃ U : ValuationSubring A, IsDivisorial (ZMod p) (U.comap (algebraMap K A)) ∧
      (∀ b : C, algebraMap C A b ∈ U) ∧ ∀ i, x i - algebraMap C A (c i) ∈ U.nonunits := by
  obtain ⟨y, hy, ht, he⟩ := blowup_coordinates hx c
  let F := adjoin C (Set.range y)
  let z (j) : F := ⟨y j, subset_adjoin _ _ (Set.mem_range_self j)⟩
  have hi : AlgebraicIndependent C z := AlgebraicIndependent.of_comp F.val hy
  let _ : Algebra (ZMod p) F := ((algebraMap C F).comp (algebraMap (ZMod p) C)).toAlgebra
  have : IsScalarTower (ZMod p) C F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hi' := hi.restrictScalars (algebraMap (ZMod p) C).injective
  obtain ⟨U, hn, hu, hz⟩ := zero_of_parameter F ht
  have hind := independentAt_of_field p (algebraMap F A) hu hi'
  refine ⟨U, hind.divisor hn hd, fun b ↦ hu (algebraMap C F b), ?_⟩
  refine Fin.cases hz fun j ↦ ?_
  rw [he]
  exact U.mul_mem_nonunits hz (hu (z j))

end Nyll.NeukirchUchida.Positive
