/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.ConstantExtension.ForgetConstantsRestrictEq
public import Nyll.AlgebraicCurves.Places.ConstantExtension.SumDegFiberConstantsEqDeg
public import Nyll.AlgebraicCurves.FunctionFields.LinearAlgebra.LinearIndependentAlgebraMap
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameMultiplicativeGroup.AwayUnramified
import all StacksFrontier.RingTheory.DiscreteValuationRing.Unramified

/-! # Sections after a separable algebraic extension of constants

For a place of the base, the image of the tensor product of its valuation ring
with a finite field of constants is the normalization. Thus every linear
functional sending constants to constants preserves the local lattice.
Use this criterion on coordinate forms in a finite layer containing the section.
-/

public section

namespace AlgebraicCurve

open AlgebraicCurves.Places.Proofs.Place_sum_deg_fiberConstants_eq_deg_of_isCurveOver.ProofAuxWs12
open AlgebraicGeometry.TameMultiplicativeGroup
open scoped TensorProduct

section

variable {K L F E : Type*} [Field K] [Field L] [Field F] [Field E]
  [Algebra K F] [Algebra K L] [Algebra K E] [Algebra L E] [Algebra F E]
  [IsScalarTower K F E] [IsScalarTower K L E]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [FiniteDimensional F E]
  [Algebra.IsSeparable F E]

private theorem integral_projection (v : Place K F)
    (gen : Algebra.adjoin F (Set.range (algebraMap L E)) = ⊤)
    (p : E →ₗ[F] F) (constants : ∀ c : L, p (algebraMap L E c) ∈ v.toValuationSubring)
    (y : E) (hy : ∀ w : Place K E, w.restrict F = v → y ∈ w.toValuationSubring) :
    p y ∈ v.toValuationSubring := by
  let R := v.toValuationSubring
  have : IsScalarTower R F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K R E :=
    IsScalarTower.of_algebraMap_eq fun a => IsScalarTower.algebraMap_apply K F E a
  have : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  let ψ := IsScalarTower.toAlgHom K L E
  let t := pointTensorLift (Rf := R) ψ
  have : Module.Finite R t.range :=
    Module.Finite.of_surjective t.rangeRestrict.toLinearMap t.rangeRestrict_surjective
  have : Algebra.FormallyUnramified R t.range :=
    Algebra.FormallyUnramified.of_surjective t.rangeRestrict t.rangeRestrict_surjective
  have : IsDedekindDomain t.range := IsDedekindDomain.of_formallyUnramified R t.range
  have : IsFractionRing t.range E := by
    apply IsDiscreteValuationRing.isFractionRing_of_adjoin_eq_top R F E
    apply top_unique
    rw [← IntermediateField.adjoin_eq_top_of_algebra F _ gen]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨c, rfl⟩
    exact ⟨1 ⊗ₜ[K] c, pointTensorLift_one_tmul ψ c⟩
  have : IsIntegralClosure t.range R E := inferInstance
  obtain ⟨c, hc⟩ := v.exists_integralClosureAt_of_forall_mem hy
  have iy : IsIntegral R y := hc ▸ c.property
  obtain ⟨z, hz⟩ := (IsIntegralClosure.isIntegral_iff (A := t.range)).mp iy
  obtain ⟨q, eq⟩ := z.property
  rw [← hz, show algebraMap t.range E z = t q from eq.symm]
  clear eq
  induction q using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | tmul a c =>
    rw [show a ⊗ₜ[K] c = a • (1 ⊗ₜ[K] c : R ⊗[K] L) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul,
      pointTensorLift_one_tmul]
    change p (a.val • algebraMap L E c) ∈ R
    rw [map_smul, smul_eq_mul]
    exact mul_mem a.property (constants c)

end

open Descent

theorem lSpace_pullbackConstants_eq_span_of_isConstantFieldExtension
    {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
    [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K'] [Algebra.IsIntegral F F']
    [AlgebraicCurve.HasPrincipalDivisors K' F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range)
    (D : AlgebraicCurve.Divisor K F) :
    AlgebraicCurve.LSpace (AlgebraicCurve.Divisor.pullbackConstants K' F' D) =
      Submodule.span K' (algebraMap F F' '' (AlgebraicCurve.LSpace D : Set F)) := by
  classical
  have index (w : Place K' F') : (w.forgetConstants (K := K)).ramificationIndex F = 1 :=
    Place.ramificationIndex_forgetConstants_eq_one_of_isConstantFieldExtension hgen hconst w
  apply le_antisymm
  · intro z hz
    obtain ⟨L, fin, inside⟩ := exists_fd_mem_FK (K := K) hgen z
    have : Algebra.IsSeparable K L := Algebra.isSeparable_tower_bot_of_isSeparable K L K'
    let E := FK F F' L
    let y : E := ⟨z, inside⟩
    have gen := adjoin_range_FK_eq_top (F := F) (F' := F') L
    have : Algebra.FiniteType F E := ConstFieldDeg.finiteType_of_adjoin_range_eq_top (K := K) gen
    have : FiniteDimensional F E := Algebra.IsIntegral.finite
    have : Algebra.IsSeparable F E := ConstFieldDeg.isSeparable_of_adjoin_range_eq_top (K := K) gen
    let b := Module.finBasis K L
    have li := linearIndependent_of_disjoint_images K L F E
      (disjoint_constant_images K F L E hconst).symm b.linearIndependent
    have card : Fintype.card (Fin (Module.finrank K L)) = Module.finrank F E :=
      (Fintype.card_fin _).trans (ConstFieldDeg.finrank_eq_finrank gen hconst).symm
    have : Nonempty (Fin (Module.finrank K L)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
    let B := basisOfLinearIndependentOfCardEqFinrank li card
    have onB : ⇑B = fun i => algebraMap L E (b i) :=
      coe_basisOfLinearIndependentOfCardEqFinrank li card
    have coordinate (i) : B.coord i y ∈ LSpace D := by
      apply mem_riemannRochSpace_iff.mpr
      intro v
      refine or_iff_not_imp_left.mpr fun nonzero => ?_
      obtain ⟨π, order⟩ := v.exists_ord_eq_one
      let a := π ^ (D v)
      have nz : a ≠ 0 := zpow_ne_zero _ (fun e => by rw [e, v.ord_zero] at order; omega)
      have va : v.ord a = D v := by rw [v.ord_zpow, order, mul_one]
      have regular (c : L) : B.coord i (algebraMap L E c) ∈ v.toValuationSubring := by
        have mem : c ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
        induction mem using Submodule.span_induction with
        | zero => rw [map_zero, map_zero]; exact zero_mem _
        | add _ _ _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
        | mem _ hc =>
          obtain ⟨j, rfl⟩ := hc
          rw [← congrFun onB j, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
          split
          · exact one_mem _
          · exact zero_mem _
        | smul r c _ hc =>
          rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K L E,
            IsScalarTower.algebraMap_apply K F E, ← Algebra.smul_def, map_smul, smul_eq_mul]
          exact mul_mem (v.algebraMap_mem' r) hc
      have localBound (w : Place K E) (hOver : w.restrict F = v) :
          a • y ∈ w.toValuationSubring := by
        obtain ⟨W, ew⟩ := Place.exists_forgetConstants_restrict_eq_of_isConstantFieldExtension
          hgen hconst w
        have base : W.restrictConstants F (K := K) = v := by
          rw [← hOver, ← ew]
          exact Place.ext rfl
        rw [← ew, Place.mem_restrict_iff]
        change E.val (a • y) ∈ W.toValuationSubring
        rw [map_smul, Algebra.smul_def]
        change algebraMap F F' a * z ∈ W.toValuationSubring
        rcases eq_or_ne z 0 with e | e
        · rw [e, mul_zero]; exact zero_mem _
        have lower := (mem_lSpace_iff_ord.mp hz).resolve_left e W
        rw [Divisor.pullbackConstants_apply, index, base, Nat.cast_one, one_mul] at lower
        rw [W.integral_iff_order, W.ord_mul ((_root_.map_ne_zero (algebraMap F F')).mpr nz) e,
          Place.ord_restrictConstants (K := K), index, base, va, Nat.cast_one, one_mul]
        omega
      have scaled := integral_projection v gen (B.coord i) regular (a • y) localBound
      rw [map_smul, smul_eq_mul, v.integral_iff_order, v.ord_mul nz nonzero, va] at scaled
      omega
    let inclusion := E.val
    have eq : z = ∑ i, inclusion (B.coord i y • B i) := by
      rw [← map_sum]
      simp only [Module.Basis.coord_apply, B.sum_repr]; rfl
    rw [eq]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, onB]
    change B.coord i y • algebraMap K' F' (b i).val ∈ _
    rw [Algebra.smul_def, mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, coordinate i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    apply mem_riemannRochSpace_iff.mpr
    intro w
    rw [Divisor.pullbackConstants_apply, Place.ord_restrictConstants (K := K),
      index, Nat.cast_one, one_mul, one_mul]
    exact (mem_riemannRochSpace_iff.mp hf _).imp_left (fun e => by rw [e, map_zero])

end AlgebraicCurve
