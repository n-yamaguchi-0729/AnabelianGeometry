/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.OpensProperToSpecPolynomial
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Models.Charts.FiniteComplIsOpen
public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
import Nyll.SchemeTheory.Morphisms.SmoothRelativeDimension
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import StacksFrontier.Topology.Dimension.DimensionLEOne
import StacksFrontier.AlgebraicGeometry.Perfect.SupportClosedSubset.EquationsBaseChange

/-! # Dominant polynomial coordinates on open curves

The transposed coefficient map is injective after evaluation at the generic
point. A dominant morphism cannot have a closed fibre equal to the whole
source. The Stacks dimension bound gives finiteness for all such fibres.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial TopologicalSpace

universe u

namespace AlgebraicCurve

theorem dominant_of_coordinate_injective {k : Type u} [Field k]
    {Y : Scheme.{u}} [NoetherianSpace Y] (a : k[X] →+* Γ(Y, ⊤)) (inj : Function.Injective a) :
    IsDominant (Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom a)) := by
  have : QuasiCompact Y.toSpecΓ := (quasiCompact_iff_compactSpace _).mpr inferInstance
  have : IsSchemeTheoreticallyDominant Y.toSpecΓ := ⟨Y.ker_toSpecΓ⟩
  have : IsDominant (Spec.map (CommRingCat.ofHom a)) := by
    rw [isDominant_iff]
    change DenseRange (PrimeSpectrum.comap a)
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical a).mpr
    rw [(RingHom.injective_iff_ker_eq_bot _).mp inj]
    exact bot_le
  infer_instance

theorem coordinate_injective {k : Type u} [Field k] {C : Scheme.{u}}
    (c : C ⟶ Spec (.of k)) [IsIntegral C] (U : C.Opens) [Nonempty U] (s : Γ(C, U))
    (hs : let := (baseToFunctionField c).toAlgebra
      Transcendental k (C.germToFunctionField U s)) :
    Function.Injective (eval₂RingHom (U.ι ≫ c).affineCoefficients.hom (U.topIso.inv s)) := by
  let _ := (baseToFunctionField c).toAlgebra
  let a := eval₂RingHom (U.ι ≫ c).affineCoefficients.hom (U.topIso.inv s)
  let j := (U.topIso.hom ≫ C.germToFunctionField U).hom
  have evaluation : j.comp a = (aeval (C.germToFunctionField U s) :
      k[X] →ₐ[k] C.functionField).toRingHom := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_
    · change j (eval₂ (U.ι ≫ c).affineCoefficients.hom (U.topIso.inv s) (Polynomial.C r)) =
        (aeval (C.germToFunctionField U s) : k[X] →ₐ[k] C.functionField) (Polynomial.C r)
      rw [eval₂_C, aeval_C]
      have res : (U.ι ≫ c).affineCoefficients ≫ U.topIso.hom ≫ C.germToFunctionField U =
          c.affineCoefficients ≫ C.germToFunctionField ⊤ := by
        change ((Scheme.ΓSpecIso _).inv ≫ (U.ι ≫ c).appTop) ≫ _ =
          ((Scheme.ΓSpecIso _).inv ≫ c.appTop) ≫ _
        simp only [Scheme.Hom.comp_appTop, Category.assoc]
        rw [← Category.assoc U.ι.appTop, Stacks.IdealSheaf.ι_appTop_comp_topIso_hom,
          Scheme.germToFunctionField, C.presheaf.germ_res]
      exact congrArg (fun (f : CommRingCat.of k ⟶ C.functionField) => f.hom r) res
    · change j (eval₂ (U.ι ≫ c).affineCoefficients.hom (U.topIso.inv s) X) =
        (aeval (C.germToFunctionField U s) :
        k[X] →ₐ[k] C.functionField) X
      rw [eval₂_X, aeval_X]
      change (U.topIso.inv ≫ U.topIso.hom ≫ C.germToFunctionField U).hom s = _
      rw [Iso.inv_hom_id_assoc]
  have inj : Function.Injective (j.comp a) := by
    rw [evaluation]
    exact transcendental_iff_injective.mp hs
  exact fun _ _ h => inj (congrArg j h)

end AlgebraicCurve

namespace AlgebraicGeometry.Scheme.Opens

variable {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k))

theorem finite_fibre_to_line {Y : Scheme.{u}} [IrreducibleSpace Y] [NoetherianSpace Y]
    (f : Y ⟶ Spec (.of k[X])) [IsDominant f] [LocallyOfFiniteType f]
    (dim : topologicalKrullDim Y ≤ 1) (p : Spec (.of k[X])) :
    (f.base ⁻¹' {p}).Finite := by
  by_cases hp : IsClosed ({p} : Set (Spec (.of k[X])))
  · apply Stacks.Topology.Dimension.finite_of_isClosed_of_ne_univ dim (hp.preimage f.continuous)
    intro full
    have all : Set.range f ⊆ {p} := by
      rintro _ ⟨x, rfl⟩
      exact (show x ∈ f.base ⁻¹' {p} by rw [full]; exact Set.mem_univ _)
    let η : PrimeSpectrum k[X] := ⟨⊥, Ideal.isPrime_bot⟩
    have eq : η = p := closure_minimal all hp (f.denseRange η)
    have hm := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hp
    exact Polynomial.not_isField k (Ring.isField_iff_maximal_bot.mpr
      (show η.asIdeal.IsMaximal from eq.symm ▸ hm))
  · refine (Set.finite_singleton (genericPoint Y)).subset ?_
    intro x hx
    change f x = p at hx
    by_contra diff
    have proper : closure ({x} : Set Y) ≠ Set.univ :=
      fun e => diff ((isGenericPoint_def.mpr e).eq (genericPoint_spec Y))
    have closed := Stacks.Topology.Dimension.isClosed_singleton_of_mem_of_ne_univ dim
      isClosed_closure proper (subset_closure (Set.mem_singleton x))
    apply hp
    rw [← hx]
    exact f.closedPoints_subset_preimage_closedPoints closed

theorem finite_preimage_singleton_toSpecPolynomial
    {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [SmoothOfRelativeDimension 1 c] [QuasiCompact c]
    (U : C.Opens) [Nonempty U] (s : Γ(C, U))
    (hs : let := (AlgebraicCurve.baseToFunctionField c).toAlgebra
      Transcendental k (C.germToFunctionField U s))
    (p : Spec (CommRingCat.of k[X])) :
    (((U : Scheme.{u}).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (Polynomial.eval₂RingHom ((U.ι ≫ c).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of
          k)).inv.hom)
        (U.topIso.inv s)))).base ⁻¹' {p}).Finite := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  have : IsNoetherian C := ⟨⟩
  have : NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  let a := eval₂RingHom (U.ι ≫ c).affineCoefficients.hom (U.topIso.inv s)
  let f := U.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom a)
  let π := Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X]))
  have : IsDominant f := AlgebraicCurve.dominant_of_coordinate_injective a
    (AlgebraicCurve.coordinate_injective c U s hs)
  have : LocallyOfFiniteType (f ≫ π) := by
    rw [show f ≫ π = U.ι ≫ c from coordinate_over c U s]
    infer_instance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f π
  exact finite_fibre_to_line f
    ((Topology.IsInducing.topologicalKrullDim_le U.ι.isOpenEmbedding.isInducing).trans
      (SmoothOfRelativeDimension.topologicalKrullDim_le c 1)) p

end AlgebraicGeometry.Scheme.Opens
