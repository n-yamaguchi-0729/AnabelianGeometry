/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Field.ULift

public import Nyll.AlgebraicCurves.FunctionFields.LinearAlgebra.LinearIndependentPowTranscendental
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.ConstantExtension.ComapAlgebraMapEqConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.SeparatingTranscendental
public import Nyll.AlgebraicCurves.Places.Orders.MemRangeAlgebraMapOrdEqZeroAlgClosed
public import Nyll.AlgebraicCurves.FunctionFields.Constants.LinearIndependentConstantExtensionAlgClosed
import Mathlib.RingTheory.Valuation.LocalSubring
public import StacksFrontier.RingTheory.GeometricallyNormal.TFAE

/-!
# Regularity at the new places detects the constant-field span

The tensor product is normal by geometric normality over a perfect field (Stacks 037Z).
It embeds in the extended curve field with that field as fraction field. By Stacks 090P,
an element outside its image would have a pole at a valuation ring containing both fields.
-/

public section

namespace AlgebraicCurve

open scoped TensorProduct

universe u v w

private theorem normal_after_scalar_extension (k L : Type u) (A : Type v)
    [Field k] [Field L] [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra k L] [Algebra k A] [PerfectField k] :
    IsNormalRing (L ⊗[k] A) := by
  obtain ⟨p, hp⟩ := ExpChar.exists k
  have : IsPerfectClosure (algebraMap k k) p :=
    inferInstanceAs (IsPRadical (RingHom.id k) p)
  have base : IsNormalRing (k ⊗[k] A) :=
    IsNormalRing.congr (Algebra.TensorProduct.lid k A).symm.toRingEquiv
      (IsNormalRing.of_isIntegrallyClosed A)
  have normal := ((Algebra.isNormalRing_tensorProduct_tfae k p A k).out 4 1).mp base
  exact normal L

/-- Normal domains over a perfect field stay normal after extension of the field. -/
theorem normal_tensor (k : Type u) (L : Type v) (A : Type w)
    [Field k] [Field L] [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra k L] [Algebra k A] [PerfectField k] :
    IsNormalRing (L ⊗[k] A) := by
  let k' := ULift.{max u v w} k
  let L' := ULift.{max u v w} L
  let A' := ULift.{max u v w} A
  let : Algebra k' L' := ULift.algebra' k L'
  let : Algebra k' A' := ULift.algebra' k A'
  have : PerfectField k' := PerfectField.of_ringEquiv (ULift.ringEquiv : k' ≃+* k).symm
  let e : ULift.{max u v w} (L ⊗[k] A) ≃ₐ[k] L' ⊗[k'] A' :=
    Algebra.TensorProduct.uliftEquiv k k L A
  have : IsDomain A' := Function.Injective.isDomain (ULift.ringEquiv : A' ≃+* A).toRingHom
    ULift.ringEquiv.injective
  have : IsIntegrallyClosed A' := IsIntegrallyClosed.of_equiv (ULift.ringEquiv : A' ≃+* A).symm
  exact IsNormalRing.congr (e.symm.toRingEquiv.trans ULift.ringEquiv)
    (normal_after_scalar_extension k' L' A')

theorem _root_.AlgebraicCurve.mem_span_range_algebraMap_of_constantFieldExtension_of_isAlgClosed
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
    (z : F')
    (hz : ∀ v' : Place K' F',
      (∀ v : Place K F, v'.toValuationSubring.comap (algebraMap F F') ≠ v.toValuationSubring) →
        z ∈ v'.toValuationSubring) :
    z ∈ Submodule.span K' (Set.range (algebraMap F F')) := by
  classical
  let μ : K' ⊗[K] F →ₐ[K'] F' := Algebra.TensorProduct.lift (Algebra.ofId K' F')
    (IsScalarTower.toAlgHom K F F') (fun _ _ => Commute.all _ _)
  have inj : Function.Injective μ :=
    constantExtensionMulMap_injective hfg (hfg'.imp fun _ h => h.1) hgen
  let R := μ.range.toSubring
  have : PerfectField K := IsAlgClosed.perfectField K
  have : IsIntegrallyClosed R :=
    (IsNormalRing.congr (AlgEquiv.ofInjective μ inj).toRingEquiv
      (normal_tensor K K' F)).isIntegrallyClosed
  have contains (f : F) : algebraMap F F' f ∈ μ.range := by
    refine ⟨(1 : K') ⊗ₜ[K] f, ?_⟩
    change algebraMap K' F' 1 * algebraMap F F' f = _
    rw [map_one, one_mul]
  have le : Algebra.adjoin K' (Set.range (algebraMap F F')) ≤ μ.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨f, rfl⟩
    exact contains f
  have : FaithfulSMul R F' :=
    (faithfulSMul_iff_algebraMap_injective R F').mpr Subtype.val_injective
  have : IsFractionRing R F' := by
    refine IsFractionRing.of_field R F' fun a => ?_
    have ha : a ∈ IntermediateField.adjoin K' (Set.range (algebraMap F F')) := by
      rw [hgen]
      exact IntermediateField.mem_top
    obtain ⟨u, hu, v, hv, h⟩ := IntermediateField.mem_adjoin_iff_div.mp ha
    exact ⟨⟨u, le hu⟩, ⟨v, le hv⟩, h⟩
  have : IsIntegrallyClosedIn R F' :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn F').mp inferInstance
  have regular : z ∈ R := by
    by_contra outside
    obtain ⟨V, hV, hzV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn outside
    have proper : V ≠ ⊤ := by
      intro he
      apply hzV
      rw [he]
      trivial
    obtain ⟨x, -, finite⟩ := hfg'
    obtain ⟨w, hw⟩ := Place.exists_of_valuationSubring_of_finiteDimensional x V
      (fun c => hV (μ.range.algebraMap_mem c)) proper
    rw [← hw] at hzV hV
    apply hzV
    apply hz w
    intro v eq
    apply v.ne_top'
    apply top_unique
    intro f _
    rw [← eq]
    exact hV (contains f)
  obtain ⟨t, ht⟩ := (show z ∈ μ.range from regular)
  rw [← ht]
  clear ht
  induction t using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | tmul c f =>
    change algebraMap K' F' c * algebraMap F F' f ∈ _
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨f, rfl⟩)

end AlgebraicCurve
