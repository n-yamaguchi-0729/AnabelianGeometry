/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.Topology.KrullDimension
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Set
public import Nyll.SchemeTheory.LocalGeometry.PointDimension
public import Nyll.SchemeTheory.LocalGeometry.ValuationModel
public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra
public import Nyll.SchemeTheory.Morphisms.SmoothRelativeDimension
public import Nyll.SchemeTheory.RingTheory.FieldExtensions.Transcendence
public import Nyll.ValuedFieldTheory.Valuation.ResidueTranscendence
public import StacksFrontier.AlgebraicGeometry.Divisors.Norm.NonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ResidueField
public import Nyll.SchemeTheory.Morphisms.AffineCompactification
public import Nyll.SchemeTheory.ProjectiveSpace.AwayRatio
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.RingTheory.Dimension.IdealHeightAddKrullDimensionQuotientEqKrullDimension
public import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
public import Nyll.SchemeTheory.Morphisms.AppLECongr
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.LocalRing
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import StacksFrontier.AlgebraicGeometry.Properties.AffineOpenSpectrum
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import StacksFrontier.RingTheory.KrullDimension.FiniteTypeOverField
import StacksFrontier.RingTheory.Spectrum.Prime.LocalDimension

/-!
# Local dimension of schemes of finite type

Use generic points of fibre components and the reduced closure of an image
to compare dimensions. The valuation model is supplied by ValuationModel.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology AlgebraicGeometry
open AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
open AbelianVarieties.NOSProofs.VarietyNormalization.AlgebraicGeometry.NormalizationOfVariety
  (chart_finiteType)

namespace AlgebraicGeometry

universe u

open IsLocalRing in
private theorem localDimensionBound (R S : Type u) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] :
    ringKrullDim S ≤ ringKrullDim R + ringKrullDim (ClosedFibre R S) := by
  have : (maximalIdeal S).LiesOver (maximalIdeal R) :=
    ⟨(maximalIdeal_comap (algebraMap R S)).symm⟩
  let π : S →+* ClosedFibre R S := Ideal.Quotient.mk _
  have mapped : (maximalIdeal S).map π = maximalIdeal (ClosedFibre R S) :=
    map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective
  have bound : ((maximalIdeal S).height : WithBot ℕ∞) ≤
      ↑((maximalIdeal R).height + ((maximalIdeal S).map π).height) :=
    WithBot.coe_le_coe.mpr
      (Ideal.height_le_height_add_of_liesOver (maximalIdeal R) (maximalIdeal S))
  rw [WithBot.coe_add, maximalIdeal_height_eq_ringKrullDim,
    maximalIdeal_height_eq_ringKrullDim, mapped, maximalIdeal_height_eq_ringKrullDim] at bound
  exact bound

private theorem dimensionBoundAtFibreComponent {X Y : Scheme.{u}} (g : X ⟶ Y)
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (x : X) :
    ∃ a : X, a ⤳ x ∧ g a = g x ∧ ringKrullDim (X.presheaf.stalk a) ≤ topologicalKrullDim Y := by
  let C : irreducibleComponents (g.fiber (g x)) :=
    ⟨irreducibleComponent (g.asFiber x), irreducibleComponent_mem_irreducibleComponents _⟩
  let q := genericPoints.ofComponent C
  let a := g.fiberι (g x) q.val
  have hbase : g a = g x := (g.fiberHomeo (g x) q.val).property
  refine ⟨a, ?_, hbase, ?_⟩
  · have hq : q.val ⤳ g.asFiber x :=
      (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent
    have spec := hq.map (g.fiberι (g x)).continuous
    rw [g.fiberι_asFiber x] at spec
    exact spec
  · let R := Y.presheaf.stalk (g a)
    let S := X.presheaf.stalk a
    let : Algebra ↥R ↥S := (g.stalkMap a).hom.toAlgebra
    have : IsLocalHom (algebraMap ↥R ↥S) := inferInstanceAs (IsLocalHom (g.stalkMap a).hom)
    have back : (g.fiberHomeo (g x)).symm ⟨a, hbase⟩ = q.val :=
      (g.fiberHomeo (g x)).symm_apply_apply q.val
    have zero : ringKrullDim (ClosedFibre ↥R ↥S) = 0 := by
      refine (ringKrullDim_eq_of_ringEquiv (quotientStalkEquivFiberStalk g a)).trans ?_
      rw [← ringKrullDim_stalk_fiberHomeo_symm g a (g x) hbase, back]
      exact ringKrullDim_stalk_eq_zero_of_mem_genericPoints _ q.val q.property
    refine (localDimensionBound ↥R ↥S).trans ?_
    rw [zero, add_zero, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    let e := (IsPreimmersion.isEmbedding (Y.fromSpecStalk (g a))).toHomeomorph
    exact (IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph).le.trans
      (topologicalKrullDim_subspace_le Y _)

open Scheme.IdealSheafData in
theorem exists_isIrreducible_topologicalKrullDim_le_add_of_apply_eq_of_isClosed_singleton
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType fX] [IrreducibleSpace ↥X]
    (fY : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType fY]
    (o : X ⟶ Y) (ho : o ≫ fY = fX) {y : ↥Y} (hy : IsClosed ({y} : Set ↥Y))
    {x : ↥X} (hx : o x = y) :
    ∃ Z : Set ↥X, x ∈ Z ∧ Z ⊆ o ⁻¹' {y} ∧ IsIrreducible Z ∧ IsClosed Z ∧
      topologicalKrullDim ↥X ≤
        topologicalKrullDim ↥Z + topologicalKrullDim ↥(closure (Set.range o)) := by
  let I := vanishingIdeal (⊤ : Closeds X)
  let D : Closeds Y := ⟨closure (Set.range o), isClosed_closure⟩
  let J := vanishingIdeal D
  let i := I.subschemeι
  let j := J.subschemeι
  have onto : Function.Surjective i :=
    Set.range_eq_univ.mp (range_subschemeι_vanishingIdeal (⊤ : Closeds X))
  let e := i.isClosedEmbedding.isEmbedding.toHomeomorphOfSurjective onto
  have : IsReduced I.subscheme := isReduced_subscheme_vanishingIdeal _
  have : IrreducibleSpace I.subscheme := e.irreducibleSpace_iff.mpr inferInstance
  have : IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have inside : Set.range (i ≫ o) ⊆ Set.range j := by
    rw [show Set.range j = (D : Set Y) from range_subschemeι_vanishingIdeal D]
    rintro _ ⟨z, rfl⟩
    exact subset_closure (s := Set.range o) ⟨i z, rfl⟩
  let g := IsClosedImmersion.liftOfReduced j (i ≫ o) inside
  have fac : g ≫ j = i ≫ o := IsClosedImmersion.liftOfReduced_fac _ _ inside
  have : LocallyOfFiniteType (g ≫ j ≫ fY) := by
    rw [← Category.assoc, fac, Category.assoc, ho]
    infer_instance
  have : IsLocallyNoetherian I.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (g ≫ j ≫ fY)
  have : IsLocallyNoetherian J.subscheme := LocallyOfFiniteType.isLocallyNoetherian (j ≫ fY)
  obtain ⟨b, hb⟩ := onto x
  obtain ⟨a, hab, ha, bound⟩ := dimensionBoundAtFibreComponent g b
  have through : o (e a) = y := by
    change (i ≫ o) a = y
    rw [← fac, Scheme.Hom.comp_apply, ha, ← Scheme.Hom.comp_apply, fac,
      Scheme.Hom.comp_apply, hb, hx]
  refine ⟨closure {e a}, ?_, ?_, isIrreducible_singleton.closure, isClosed_closure, ?_⟩
  · rw [← hb]
    exact specializes_iff_mem_closure.mp (hab.map e.continuous)
  · exact closure_minimal (Set.singleton_subset_iff.mpr through) (hy.preimage o.continuous)
  · have dJ : topologicalKrullDim J.subscheme = topologicalKrullDim ↥(closure (Set.range o)) := by
      have h := IsHomeomorph.topologicalKrullDim_eq _
        j.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph
      rw [show Set.range j = (D : Set Y) from range_subschemeι_vanishingIdeal D] at h
      exact h
    have dC := IsHomeomorph.topologicalKrullDim_eq _
      (e.image (closure ({a} : Set I.subscheme))).isHomeomorph
    rw [e.image_closure, Set.image_singleton] at dC
    rw [← IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph,
      ← ringKrullDim_stalk_add_topologicalKrullDim_closure_of_isIntegral (g ≫ j ≫ fY) a,
      dC, add_comm]
    exact add_le_add le_rfl (bound.trans dJ.le)

/-- Over an open flat map, the generic point of an irreducible fibre
has the same stalk dimension as the base point. -/
private theorem genericFibrePoint {X Y : Scheme.{u}} (g : X ⟶ Y) [Flat g]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (hg : IsOpenMap g) (w : Y)
    [IrreducibleSpace (g.fiber w)] :
    ∃ z : X, closure ({z} : Set X) = g ⁻¹' closure ({w} : Set Y) ∧ g z = w ∧
      ringKrullDim (X.presheaf.stalk z) = ringKrullDim (Y.presheaf.stalk w) := by
  let η := genericPoint (g.fiber w)
  let z := g.fiberι w η
  have hbase : g z = w := (g.fiberHomeo w η).property
  refine ⟨z, ?_, hbase, ?_⟩
  · rw [hg.preimage_closure_eq_closure_preimage g.continuous, ← g.range_fiberι]
    apply le_antisymm
    · exact closure_mono (Set.singleton_subset_iff.mpr ⟨η, rfl⟩)
    · refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨t, rfl⟩
      exact specializes_iff_mem_closure.mp
        ((genericPoint_specializes t).map (g.fiberι w).continuous)
  · have fibreDim : ringKrullDim ((g.fiber w).presheaf.stalk η) = 0 :=
      ringKrullDim_stalk_eq_zero_of_mem_genericPoints _ η
        (mem_genericPoints_of_isGenericPoint_univ (genericPoint_spec _))
    have back : (g.fiberHomeo w).symm ⟨z, hbase⟩ = η :=
      (g.fiberHomeo w).symm_apply_apply η
    rw [ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat g z,
      ← ringKrullDim_stalk_fiberHomeo_symm g z w hbase, back, fibreDim, add_zero, hbase]

theorem exists_closure_eq_preimage_closure_and_ringKrullDim_stalk_eq_of_flat
    {k : Type u} [Field k] {G P : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    (p : P ⟶ Spec (CommRingCat.of k))
    [GeometricallyIrreducible f] [LocallyOfFiniteType f] [LocallyOfFiniteType p] (w : P) :
    ∃ ζ : ↥(pullback f p),
      closure ({ζ} : Set ↥(pullback f p)) = (pullback.snd f p).base ⁻¹' closure ({w} : Set P) ∧
      (pullback.snd f p).base ζ = w ∧
      ringKrullDim ((pullback f p).presheaf.stalk ζ) = ringKrullDim (P.presheaf.stalk w) := by
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsLocallyNoetherian (pullback f p) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f p)
  exact genericFibrePoint (pullback.snd f p) (pullback.snd f p).isOpenMap w

end AlgebraicGeometry
