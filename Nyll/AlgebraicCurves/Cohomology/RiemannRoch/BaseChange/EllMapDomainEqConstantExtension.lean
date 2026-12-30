/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.FunctionFields.Constants.LinearIndependentConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.FunctionFields.Constants.MemSpanRangeAlgebraMapConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.SeparatingTranscendental
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.BaseChange.LSpaceMapDomainSubsetSpanImageLSpace

/-! # Rank of the extended section space

Identify the larger section space with the ambient span of the images of
a basis. Its rank then follows from linear disjointness.
-/

public section

namespace AlgebraicCurve

theorem ell_mapDomain_eq_of_constantFieldExtension_of_isAlgClosed
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K] [IsAlgClosed K']
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    [IsCurveOver K F] [IsCurveOver K' F']
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    (lift : Place K F → Place K' F')
    (hlift_ord : ∀ (P : Place K F) (f : F), (lift P).ord (algebraMap F F' f) = P.ord f)
    (hlift_inj : Function.Injective lift)
    (hlift_new : ∀ v' : Place K' F', (∀ v, lift v ≠ v') →
      ∀ v : Place K F, v'.toValuationSubring.comap (algebraMap F F') ≠ v.toValuationSubring)
    (D : Divisor K F) [FiniteDimensional K ↥(riemannRochSpace D)] :
    ell (K := K') (D.mapDomain lift) = ell (K := K) D := by
  classical
  let b := Module.finBasis K (riemannRochSpace D)
  let u := (IsScalarTower.toAlgHom K F F').toLinearMap.comp (LSpace D).subtype
  let y := fun i => u (b i)
  have indep : LinearIndependent K' y :=
    linearIndependent_of_constantFieldExtension_of_isAlgClosed K F K' F' hfg hfg' hgen
      (b.linearIndependent.map' (LSpace D).subtype (Submodule.ker_subtype _))
  have eq : LSpace (D.mapDomain lift) = Submodule.span K' (Set.range y) := by
    apply le_antisymm
    · intro z hz
      have inc : Submodule.span K' (algebraMap F F' '' (LSpace D : Set F)) ≤
          Submodule.span K' (Set.range y) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨f, hf, rfl⟩
        exact mem_span_mapped_basis (L := K') b u ⟨f, hf⟩
      exact inc (lSpace_mapDomain_subset_span_image_lSpace_of_constantFieldExtension_of_isAlgClosed
        K F K' F' hfg hfg' hgen lift hlift_ord hlift_inj hlift_new D hz)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      apply mem_riemannRochSpace_iff.mpr
      intro w
      change algebraMap F F' (b i).val = 0 ∨
        -(D.mapDomain lift) w ≤ w.ord (algebraMap F F' (b i).val)
      by_cases hw : w ∈ Set.range lift
      · obtain ⟨v, rfl⟩ := hw
        rw [hlift_ord, Finsupp.mapDomain_apply_of_injective hlift_inj]
        exact (mem_riemannRochSpace_iff.mp (b i).property v).imp_left
          (fun h => by rw [h, map_zero])
      · right
        rw [Finsupp.mapDomain_of_notMem_range D w hw, neg_zero]
        apply w.ord_nonneg_of_mem
        let R := w.toValuationSubring.comap (algebraMap F F')
        have constants (c : K) : algebraMap K F c ∈ R := by
          change algebraMap F F' (algebraMap K F c) ∈ w.toValuationSubring
          rw [← IsScalarTower.algebraMap_apply K F F', IsScalarTower.algebraMap_apply K K' F']
          exact w.algebraMap_mem' _
        obtain ⟨t, _, fin⟩ := hfg
        have top : R = ⊤ := by
          by_contra proper
          obtain ⟨v, ring⟩ :=
            Place.exists_of_valuationSubring_of_finiteDimensional t R constants proper
          exact hlift_new w (fun p ep => hw ⟨p, ep⟩) v ring.symm
        change (b i).val ∈ R
        rw [top]
        exact ValuationSubring.mem_top _
  unfold ell
  rw [eq, finrank_span_eq_card indep, Fintype.card_fin]

end AlgebraicCurve
