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
public import Nyll.AlgebraicCurves.FunctionFields.Constants.MemSpanRangeAlgebraMapConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MemRiemannRochSpaceSumBasisSmulAlgebraMapMemMapDomain
public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
public import Nyll.AlgebraicCurves.Places.ConstantExtension.ConstantFieldExtension
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.SeparatingTranscendental

/-! # Changing the order of the two scalar extensions

Expand the extension constants over the old constants. The resulting family
spans over the old function field, so its coordinates are already finitely
supported without a separate support calculation.
-/

public section

namespace AlgebraicCurve

theorem mem_span_mapped_basis {k L E V ι : Type*} [Field k] [Field L] [Field E]
    [Algebra k L] [Algebra L E] [Algebra k E] [IsScalarTower k L E]
    [AddCommGroup V] [Module k V] (b : Module.Basis ι k V) (u : V →ₗ[k] E) (x : V) :
    u x ∈ Submodule.span L (Set.range fun i => u (b i)) := by
  let P := Submodule.span L (Set.range fun i => u (b i))
  have le : Submodule.span k (Set.range b) ≤ (P.restrictScalars k).comap u := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (show u (b i) ∈ P from Submodule.subset_span ⟨i, rfl⟩)
  rw [b.span_eq] at le
  exact le (Submodule.mem_top (x := x))

theorem lSpace_mapDomain_subset_span_image_lSpace_of_constantFieldExtension_of_isAlgClosed
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K] [IsAlgClosed K'] [IsCurveOver K F] [IsCurveOver K' F']
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    (lift : Place K F → Place K' F')
    (hlift_ord : ∀ (P : Place K F) (f : F), (lift P).ord (algebraMap F F' f) = P.ord f)
    (hlift_inj : Function.Injective lift)
    (_hlift_new : ∀ v' : Place K' F', (∀ v, lift v ≠ v') →
      ∀ v : Place K F, v'.toValuationSubring.comap (algebraMap F F') ≠ v.toValuationSubring)
    (D : Divisor K F) {f' : F'}
    (hf' : f' ∈ LSpace (K := K') (Finsupp.mapDomain lift D)) :
    f' ∈ Submodule.span K' ((algebraMap F F') '' (LSpace (K := K) D : Set F)) := by
  classical
  let b := Module.Basis.ofVectorSpace K K'
  let e := fun i => algebraMap K' F' (b i)
  have regular (w : Place K' F')
      (h : ∀ v : Place K F, w.toValuationSubring.comap (algebraMap F F') ≠ v.toValuationSubring) :
      f' ∈ w.toValuationSubring := by
    have outside : w ∉ Set.range lift := by
      rintro ⟨v, rfl⟩
      apply h v
      ext x
      rw [ValuationSubring.mem_comap, Place.integral_iff_order, hlift_ord,
        Place.integral_iff_order]
    have bound := mem_lSpace_iff.mp hf' w
    rw [Finsupp.mapDomain_of_notMem_range D w outside, WithZero.exp_zero] at bound
    exact w.mem_iff_adicValuation_le_one.mpr bound
  have origin := mem_span_range_algebraMap_of_constantFieldExtension_of_isAlgClosed
    K F K' F' hfg hfg' hgen f' regular
  have expansion : f' ∈ Submodule.span F (Set.range e) := by
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp origin
    change (∑ t ∈ c.support, c t • algebraMap F F' t) ∈ Submodule.span F (Set.range e)
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [Algebra.smul_def, mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ t (mem_span_mapped_basis (L := F) b
      (IsScalarTower.toAlgHom K K' F').toLinearMap (c t))
  obtain ⟨g, repr⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp expansion
  have eq : (∑ i ∈ g.support, algebraMap K' F' (b i) * algebraMap F F' (g i)) = f' := by
    rw [← repr]
    change _ = ∑ i ∈ g.support, g i • e i
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (mul_comm _ _).trans (Algebra.smul_def (g i) (e i)).symm
  have coeff := mem_riemannRochSpace_of_sum_basis_smul_algebraMap_mem_mapDomain
    K F K' F' lift hlift_ord hlift_inj D b b.linearIndependent g (eq.symm ▸ hf')
  rw [← eq]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, coeff i, rfl⟩)

end AlgebraicCurve
