/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Regular.MapMemPolarDifferentials
public import Nyll.AlgebraicCurves.Differentials.Regular.FiniteFinrankPolarDifferentialsEq
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.FiniteFinrankRegularDifferentialsEqGenus
public import Nyll.AlgebraicCurves.FunctionFields.Constants.LinearIndependentConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerDifferentialMapInjective
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.CanonicalDivisorGenusRiemannRoch
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.StichtenothGenusExists
import Nyll.AlgebraicCurves.Cohomology.WeilDualityAdelicFunctionFieldRiemannRoch
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFEqConstantExtensionAlgClosed

/-! # Spanning polar differentials after extending constants -/

public section

namespace AlgebraicCurve



section

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    [IsCurveOver K F] [Algebra.EssFiniteType K F]
    [HasCanonicalDivisor (K := K) (F := F)] [∀ v : Place K F, v.DCoordGenerates]

omit [∀ (v : Place K F), v.DCoordGenerates] in
/-- The dimension formula with truncated subtraction inside the correction
term also covers the case of regular forms. -/
private theorem polar_rank (T : Finset (Place K F)) :
    Module.Finite K ↥(polarDifferentials K F T) ∧
      Module.finrank K ↥(polarDifferentials K F T) = genusFF K F + (T.card - 1) := by
  obtain ⟨fin, rank⟩ := PolarFinrank.rank_formula (K := K) (F := F) T
  refine ⟨fin, ?_⟩
  rw [rank, genus_eq_genusFF_of_essFiniteType]
  split
  · rename_i h
    have := Finset.card_pos.mpr h
    omega
  · rename_i h
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp only [Finset.card_empty, zero_tsub, add_zero]

omit [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F] in
/-- To allow infinitely many potential poles, cut the set back to the
pullback of the canonical divisor support of the individual form. -/
private theorem polar_finite_source {ι : Type*} {j : ι → Place K F}
    (inj : Function.Injective j) {S : Set ι} {η : Ω[F⁄K]} (ne : η ≠ 0)
    (hη : η ∈ polarDifferentials K F (j '' S)) :
    ∃ T : Finset ι, ↑T ⊆ S ∧ η ∈ polarDifferentials K F (j '' (T : Set ι)) := by
  classical
  let A := (canonicalDivisorOf ne).support
  have finite : (S ∩ (j ⁻¹' (A : Set (Place K F)))).Finite :=
    ((Finset.finite_toSet A).preimage inj.injOn).subset Set.inter_subset_right
  refine ⟨finite.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  refine ⟨Set.inter_subset_left, fun v => ⟨?_, fun _ =>
    hasSimplePoleAt_of_mem_polarDifferentials hη v⟩⟩
  intro outside
  by_cases hv : v ∈ A
  · apply (hη v).1
    rintro ⟨i, hi, rfl⟩
    exact outside ⟨i, ⟨hi, hv⟩, rfl⟩
  · have zero : v.ordDifferential η = 0 := Finsupp.notMem_support_iff.mp hv
    exact ⟨v.differentialCoeff η, v.integral_iff_order.mpr zero.ge,
      (v.differentialCoeff_smul_dCoord η).symm⟩

end

/-- Independence of forms is preserved under extension of constants.
Use the same line coordinate on the two sides of the injective differential map. -/
theorem linearIndependent_map_differentials
    {K F L G : Type*} [Field K] [Field F] [Field L] [Field G]
    [Algebra K F] [Algebra L G] [Algebra K L] [Algebra F G] [Algebra K G]
    [IsScalarTower K L G] [IsScalarTower K F G] [SMulCommClass L F G] [IsAlgClosed K]
    [IsCurveOver K F] [IsCurveOver L G]
    (fg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K {x}) F)
    (fg' : ∃ x : G, Transcendental L x ∧ FiniteDimensional (IntermediateField.adjoin L {x}) G)
    (gen : IntermediateField.adjoin L (Set.range (algebraMap F G)) = ⊤)
    {ι : Type*} {b : ι → Ω[F⁄K]} (hb : LinearIndependent K b) :
    LinearIndependent L (fun i => KaehlerDifferential.map K L F G (b i)) := by
  obtain ⟨ω, ne⟩ := exists_ne (0 : Ω[F⁄K])
  have expansion (i : ι) : ∃ c : F, c • ω = b i :=
    (finrank_eq_one_iff_of_ne_zero' ω ne).mp IsCurveOver.finrank_kaehler (b i)
  choose c coord using expansion
  have hc : LinearIndependent K c := by
    apply LinearIndependent.of_comp ((LinearMap.toSpanSingleton F Ω[F⁄K] ω).restrictScalars K)
    change LinearIndependent K (fun i => c i • ω)
    rw [show (fun i => c i • ω) = b from funext coord]
    exact hb
  have extended := linearIndependent_of_constantFieldExtension_of_isAlgClosed
    K F L G fg fg' gen hc
  let κ := KaehlerDifferential.map K L F G
  have image : κ ω ≠ 0 := fun eq => ne
    (kaehlerDifferential_map_injective_of_constantFieldExtension (K := K) gen
      (eq.trans κ.map_zero.symm))
  let scale := (LinearMap.toSpanSingleton G Ω[G⁄L] (κ ω)).restrictScalars L
  have mono : Function.Injective scale := by
    rw [injective_iff_map_eq_zero]
    intro a h
    exact (smul_eq_zero.mp (show a • κ ω = 0 from h)).resolve_right image
  have identity : (fun i => κ (b i)) = scale ∘ (fun i => algebraMap F G (c i)) := by
    funext i
    change κ (b i) = algebraMap F G (c i) • κ ω
    rw [← coord i, map_smul, algebraMap_smul]
  change LinearIndependent L (fun i => κ (b i))
  rw [identity]
  exact extended.map' scale (LinearMap.ker_eq_bot.mpr mono)

theorem mem_span_image_polarDifferentials_of_constantFieldExtension_of_isAlgClosed
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
      [SMulCommClass K' F F']
    [IsAlgClosed K] [IsAlgClosed K'] [IsCurveOver K F] [IsCurveOver K' F']
    [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K' F']
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    (hdK : ∀ v : Place K F, v.DCoordGenerates) (hdK' : ∀ w : Place K' F', w.DCoordGenerates)
    (S : Set (Place K F)) :
    ∀ η ∈ polarDifferentials K' F'
          {w : Place K' F' | ∃ v ∈ S, w.toValuationSubring.comap (algebraMap F F') =
            v.toValuationSubring},
        η ∈ Submodule.span K'
          (KaehlerDifferential.map K K' F F' '' (polarDifferentials K F S : Set (Ω[F⁄K]))) := by
  classical
  intro η hη
  by_cases hz : η = 0
  · rw [hz]
    exact Submodule.zero_mem _
  have : ∀ v : Place K F, v.DCoordGenerates := hdK
  have : ∀ w : Place K' F', w.DCoordGenerates := hdK'
  have : HasCanonicalDivisor (K := K) (F := F) := hasCanonicalDivisor_of_isCurveOver
  have : HasCanonicalDivisor (K := K') (F := F') := hasCanonicalDivisor_of_isCurveOver
  choose j liesAbove _ unique using fun v : Place K F =>
    Place.exists_comap_algebraMap_eq_of_constantFieldExtension_of_isAlgClosed
      K F K' F' hfg hfg' hgen v
  have inj : Function.Injective j := by
    intro v w eq
    apply Place.ext
    exact (liesAbove v).symm.trans ((congrArg
      (fun p : Place K' F' => p.toValuationSubring.comap (algebraMap F F')) eq).trans (liesAbove w))
  have lifted (U : Set (Place K F)) :
      {w : Place K' F' | ∃ v ∈ U, w.toValuationSubring.comap (algebraMap F F') =
        v.toValuationSubring} = j '' U := by
    ext w
    exact ⟨fun ⟨v, hv, eq⟩ => ⟨v, hv, (unique v w eq).symm⟩,
      fun ⟨v, hv, eq⟩ => ⟨v, hv, eq ▸ liesAbove v⟩⟩
  rw [lifted] at hη
  obtain ⟨T, sub, mem⟩ := polar_finite_source inj hz hη
  let P := polarDifferentials K F T
  let Q := polarDifferentials K' F' (T.image j)
  obtain ⟨fin, dim⟩ := polar_rank T
  obtain ⟨fin', dim'⟩ := polar_rank (T.image j)
  have : Module.Finite K P := fin
  have : Module.Finite K' Q := fin'
  let b := Module.finBasis K P
  let κ := KaehlerDifferential.map K K' F F'
  let u := fun i => κ (b i)
  have li : LinearIndependent K' u := linearIndependent_map_differentials hfg hfg' hgen
    (b.linearIndependent.map' P.subtype (Submodule.ker_subtype P))
  have basis_span : Submodule.span K' (Set.range u) = Q := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have inside := map_mem_polarDifferentials_of_constantFieldExtension_of_isAlgClosed
        K F K' F' hfg hfg' hgen hdK hdK' T (b i) (b i).property
      rw [lifted, ← Finset.coe_image] at inside
      exact inside
    · rw [finrank_span_eq_card li, Fintype.card_fin]
      change Module.finrank K ↥(polarDifferentials K F T) =
        Module.finrank K' ↥(polarDifferentials K' F' (T.image j))
      rw [dim, dim', Finset.card_image_of_injective T inj,
        genusFF_eq_of_constantFieldExtension_of_isAlgClosed K F K' F' hfg hfg' hgen]
  rw [← Finset.coe_image] at mem
  have in_span : η ∈ Submodule.span K' (Set.range u) := by
    rw [basis_span]
    exact mem
  refine Submodule.span_mono ?_ in_span
  rintro _ ⟨i, rfl⟩
  exact ⟨b i, polarDifferentials_mono sub (b i).property, rfl⟩

end AlgebraicCurve
