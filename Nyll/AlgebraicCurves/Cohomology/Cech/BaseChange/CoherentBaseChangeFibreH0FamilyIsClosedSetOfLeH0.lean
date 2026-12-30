/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.Spectrum.Prime.MatrixRankLocus
public import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.TwoChartCechTwoTermComplexKerMapBaseChangeBijective
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.BaseChange.CoherentBaseChangeFamily

/-!
# Closed loci for lower bounds on fibre cohomology

On an affine chart, the dimension of the kernel is the rank of the source minus the
rank of the differential. The Stacks matrix rank locus describes the resulting closed set.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u v

namespace CoherentBaseChange

namespace TwoTermComplex

theorem isClosed_le_fibreH0 {R : Type u} [CommRing R] (G : TwoTermComplex.{u, v} R)
    (n : ℕ) : IsClosed {𝔭 : PrimeSpectrum R | n ≤ G.fibreH0 𝔭} := by
  by_cases hR : ¬ Nontrivial R
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    have hEmpty : {p : PrimeSpectrum R | n ≤ G.fibreH0 p} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun p => isEmptyElim p
    exact hEmpty ▸ isClosed_empty
  have : Nontrivial R := not_not.mp hR
  have : StrongRankCondition R := commRing_strongRankCondition R
  let b₀ := Module.finBasis R G.C0
  let b₁ := Module.finBasis R G.C1
  let D := LinearMap.toMatrix b₀ b₁ G.d
  have hDimension (𝔭 : PrimeSpectrum R) :
      (D.map (algebraMap R 𝔭.asIdeal.ResidueField)).rank + G.fibreH0 𝔭 =
        Module.finrank R G.C0 := by
    let k := 𝔭.asIdeal.ResidueField
    let c₀ := Algebra.TensorProduct.basis k b₀
    let c₁ := Algebra.TensorProduct.basis k b₁
    have hRank := Matrix.rank_eq_finrank_range_toLin
      (LinearMap.toMatrix c₀ c₁ (G.d.baseChange k)) c₁ c₀
    rw [Matrix.toLin_toMatrix, LinearMap.toMatrix_baseChange] at hRank
    change (D.map (algebraMap R k)).rank = _ at hRank
    rw [hRank, fibreH0, LinearMap.finrank_range_add_finrank_ker, Module.finrank_baseChange]
  by_cases hn : n ≤ Module.finrank R G.C0
  · have hset : {𝔭 : PrimeSpectrum R | n ≤ G.fibreH0 𝔭} =
        {𝔭 : PrimeSpectrum R | Module.finrank R G.C0 - n + 1 ≤
          (D.map (algebraMap R 𝔭.asIdeal.ResidueField)).rank}ᶜ := by
      ext 𝔭
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      have := hDimension 𝔭
      omega
    rw [hset, StacksDraft.MinorRank.zeroLocus_compl_minorIdeal, compl_compl]
    exact PrimeSpectrum.isClosed_zeroLocus _
  · have hset : {𝔭 : PrimeSpectrum R | n ≤ G.fibreH0 𝔭} = ∅ := by
      ext 𝔭
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have := hDimension 𝔭
      omega
    rw [hset]
    exact isClosed_empty

end TwoTermComplex

/-- The locus where fibre zeroth cohomology has dimension at least `n` is closed. -/
theorem FibreH0Family.isClosed_setOf_le_h0 {T : Scheme.{u}} (F : FibreH0Family T) (n : ℕ) :
    IsClosed {t : T | n ≤ F.h0 t} := by
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun t ht => ?_)
  obtain ⟨U, hU, htU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top t)
  let L : Set U := hU.primeIdealOf ⁻¹' {p | n ≤ (F.G U hU).fibreH0 p}ᶜ
  have hL : IsOpen L :=
    ((F.G U hU).isClosed_le_fibreH0 n).isOpen_compl.preimage hU.isoSpec.hom.continuous
  refine ⟨Subtype.val '' L, ?_, U.isOpenEmbedding'.isOpenMap _ hL, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    change ¬ n ≤ F.h0 z
    rw [F.hglue U hU z]
    exact hz
  · refine ⟨⟨t, htU⟩, ?_, rfl⟩
    change ¬ n ≤ (F.G U hU).fibreH0 (hU.primeIdealOf ⟨t, htU⟩)
    rw [← F.hglue U hU ⟨t, htU⟩]
    exact ht

/-- Pull back the closed rank locus of a finite free model along the given point map. -/
theorem _root_.TwoChartCech.isClosed_setOf_le_finrank_ker_baseChange
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    [Module.Flat R C0] [Module.Flat R C1] (d : C0 →ₗ[R] C1)
    [Module.Finite R (LinearMap.ker d)] [Module.Finite R (C1 ⧸ LinearMap.range d)]
    {T : Scheme.{u}} (f : T ⟶ Spec (.of R)) (n : ℕ) :
    IsClosed {x : T | n ≤ Module.finrank (show PrimeSpectrum R from f.base x).asIdeal.ResidueField
      (LinearMap.ker (d.baseChange
        (show PrimeSpectrum R from f.base x).asIdeal.ResidueField))} := by
  obtain ⟨G, ι₀, ι₁, comm, hG⟩ := TwoChartCech.exists_twoTermComplex_kerMapBaseChange_bijective d
  let point : T → PrimeSpectrum R := fun x => f.base x
  have hp : IsClosed (point ⁻¹' {p : PrimeSpectrum R | n ≤ G.fibreH0 p}) :=
    (G.isClosed_le_fibreH0 n).preimage f.continuous
  convert hp using 1
  ext x
  let p := point x
  change n ≤ Module.finrank p.asIdeal.ResidueField (LinearMap.ker
    (d.baseChange p.asIdeal.ResidueField)) ↔
    n ≤ G.fibreH0 p
  have hdim : G.fibreH0 p =
      Module.finrank p.asIdeal.ResidueField (LinearMap.ker (d.baseChange p.asIdeal.ResidueField)) :=
    (LinearEquiv.ofBijective (TwoChartCech.kerMapBaseChange G.d d ι₀ ι₁ comm p.asIdeal.ResidueField)
      (hG p.asIdeal.ResidueField)).finrank_eq
  rw [hdim]

end CoherentBaseChange

attribute [-simp] CoherentBaseChange.FibreH0Family.mk.sizeOf_spec
  CoherentBaseChange.FibreH0Family.mk.injEq
