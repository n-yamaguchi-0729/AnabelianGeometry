/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.ResidualDimension
public import Nyll.NeukirchUchida.Positive.Rank.Coarsening
public import Nyll.NeukirchUchida.Horizontal.DivisorResidue

/-! # Divisorial valuations as places of maximal residue dimension -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing AlgebraicCurve WithZero
open Horizontal (ValueIndependent ValueBasis)

variable {K : Type*} [Field K] {V : ValuationSubring K}

/-- A proper place whose finitely generated residue field loses
one transcendence degree. Discreteness is a consequence. -/
def IsDivisorial (k : Type*) [Field k] [Algebra k K] (V : ValuationSubring K) : Prop :=
  V ≠ ⊤ ∧ ∃ _ : Algebra k (ResidueField V), Algebra.EssFiniteType k (ResidueField V) ∧
    Algebra.trdeg k (ResidueField V) + 1 = Algebra.trdeg k K

private theorem independent_one (h : V ≠ ⊤) : ∃ x : Fin 1 → Kˣ, ValueIndependent V x := by
  obtain ⟨a, _, ha⟩ := Set.not_subset.mp (lt_top_iff_ne_top.mpr h).not_ge
  have hp : 1 < V.valuation a := lt_of_not_ge (mt (V.valuation_le_one_iff _).mp ha)
  have hn : a ≠ 0 := fun hz ↦ ha (hz.symm ▸ V.zero_mem)
  refine ⟨fun _ ↦ Units.mk0 a hn, fun m hm i ↦ ?_⟩
  rw [Fintype.prod_eq_single i (fun j hj ↦ (hj (Subsingleton.elim _ _)).elim),
    V.mem_unitGroup_iff, Units.val_zpow_eq_zpow_val, map_zpow₀] at hm
  exact (zpow_eq_one_iff_right₀ zero_le hp.ne').mp hm

variable {k : Type*} [Field k] [Finite k] [Algebra k K] {d : ℕ}
    {A : Type*} [Field A] [Algebra K A] {U : ValuationSubring A}

local notation "V₀" => U.comap (algebraMap K A)

omit [Finite k] in
/-- Recover the residue dimension from the ambient dimension. -/
theorem IsDivisorial.residue (h : IsDivisorial k V) (hd : Algebra.trdeg k K = ↑(d + 1)) :
    ∃ _ : Algebra k (ResidueField V), Algebra.EssFiniteType k (ResidueField V) ∧
      Algebra.trdeg k (ResidueField V) = d := by
  obtain ⟨j, hf, he⟩ := h.2
  exact ⟨j, hf, Cardinal.add_one_inj.mp (he.trans (hd.trans (Nat.cast_succ _)))⟩

private theorem residue_flag (h : IsDivisorial k V) (hd : Algebra.trdeg k K = ↑(d + 1)) :
    ∃ T : ValuationSubring (ResidueField V), ∃ y : Fin d → (ResidueField V)ˣ,
      IndependentValuesMod T 2 y := by
  obtain ⟨j, hf, he⟩ := h.residue hd
  obtain ⟨T, _, y, hy⟩ := exists_finite_flag (n := 2) (by decide) he
  exact ⟨T, y, hy⟩

/-- Every prolongation of a divisor admits a full refinement. -/
theorem IsDivisorial.refinement (h : IsDivisorial k V₀) (hd : Algebra.trdeg k K = ↑(d + 1)) :
    ∃ S ≤ U, ValueRankAtLeast K (d + 1) S := by
  obtain ⟨T, y, hy⟩ := residue_flag h hd
  obtain ⟨x, hx⟩ := independent_one h.1
  obtain ⟨S, hs, hS⟩ := Horizontal.refine_over U T
  have hle : S.comap (algebraMap K A) ≤ (V₀) := fun _ ha ↦ hs ha
  refine ⟨S, hs, ?_⟩
  rw [Nat.add_comm]
  exact independent_refinement hle hS hx (hy.independent (by decide))

variable [Algebra.EssFiniteType k K]

omit [Finite k] in
/-- Triviality on a coefficient field of codimension one forces
divisoriality. The residue field is a finite extension of a copy of
this coefficient field, even if the extension is inseparable. -/
theorem isDivisorial_of_coefficient_field (M : IntermediateField k K)
    [Algebra.EssFiniteType k M] [V.valuation.IsTrivialOn M]
    (hn : V ≠ ⊤) (he : Algebra.trdeg k M + 1 = Algebra.trdeg k K) : IsDivisorial k V := by
  have ht : Algebra.trdeg M K = 1 :=
    Cardinal.eq_of_add_eq_add_left ((trdeg_add_eq k M (A := K)).trans he.symm)
      (trdeg_lt_aleph0 k M)
  have : Algebra.EssFiniteType M K := Algebra.EssFiniteType.of_comp k M K
  obtain ⟨x, hx⟩ := independent_one hn
  obtain ⟨j, hj⟩ := residue_degree_of_full_values M hx (by rw [ht, Nat.cast_one])
  let _ : Algebra k (ResidueField V) :=
    ((algebraMap M (ResidueField V)).comp (algebraMap k M)).toAlgebra
  have : IsScalarTower k M (ResidueField V) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine ⟨hn, inferInstance, Algebra.EssFiniteType.comp k M _, ?_⟩
  rw [← trdeg_add_eq k M (A := ResidueField V), trdeg_eq_zero (R := M), add_zero, he]

/-- Maximal residue dimension forces a single integral value
coordinate. This does not require a prior discreteness assumption. -/
theorem IsDivisorial.basis (h : IsDivisorial k V₀) (hd : Algebra.trdeg k K = ↑(d + 1)) :
    Nonempty (ValueBasis V₀ 1) := by
  obtain ⟨S, hs, x, hx⟩ := h.refinement hd
  obtain ⟨r, e, j, he, ⟨c⟩, hf, ht⟩ := coarsening_dimensions k hs hx hd
  obtain ⟨T, y, hy⟩ := residue_flag h hd
  have hl : d ≤ e := Nat.cast_le.mp ((hy.le_trdeg k (by decide)).trans_eq ht)
  have hp := c.positive h.1
  exact (show r = 1 by omega) ▸ ⟨c⟩

omit [Finite k] [Algebra.EssFiniteType k K] in
/-- A divisor witnesses positive transcendence degree. -/
theorem IsDivisorial.dimension (h : IsDivisorial k V) :
    ∃ d : ℕ, Algebra.trdeg k K = ↑(d + 1) := by
  obtain ⟨j, hf, he⟩ := h.2
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k (ResidueField V))
  exact ⟨d, by rw [← he, hd, Nat.cast_succ]⟩

/-- The valuation can be normalized to have value group the integers. -/
theorem IsDivisorial.normalization (h : IsDivisorial k V) :
    ∃ v : Valuation K ℤᵐ⁰, Function.Surjective v ∧ v.valuationSubring = V := by
  obtain ⟨d, hK⟩ := h.dimension
  obtain ⟨U, hu⟩ := Horizontal.prolong (A := K) V
  have hb := (show IsDivisorial k (U.comap (algebraMap K K)) by rwa [hu]).basis hK
  rw [hu] at hb
  obtain ⟨b⟩ := hb
  have := trivial_on_finite k V
  let w : Place k K := ⟨V, fun a ↦ (V.valuation_le_one_iff _).mp
    (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ a), h.1, b.principal rfl h.1⟩
  have : IsPrincipalIdealRing w.toValuationSubring := w.isPrincipalIdealRing'
  exact ⟨w.adicValuation, IsDedekindDomain.HeightOneSpectrum.valuation_surjective K
    w.heightOneSpectrum, w.adicValuation_valuationSubring⟩

/-- A prolongation of a divisor to an algebraic extension has rank one. -/
theorem IsDivisorial.coatom [Algebra.IsAlgebraic K A] (h : IsDivisorial k V₀) :
    IsCoatom U := by
  obtain ⟨v, hv, he⟩ := h.normalization
  exact Horizontal.coatom_of_restriction (K := K) (he ▸ Horizontal.discrete_coatom hv)

end Nyll.NeukirchUchida.Positive
