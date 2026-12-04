module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Models.SemilinearFunctionFieldIso
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryRangeSeparation
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.GeometricModelInertiaNaturality

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.LinearModelInertiaParameter
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.BoundaryPrimeParameterPointwise
public import Nyll.EtaleFundamentalGroups.Inertia.PrimeToRootsProcyclic
public import Nyll.EtaleFundamentalGroups.Inertia.PrimeToRootsTorsionFree

/-!
# Full abelian triviality fixes the actual boundary in every genus

The inertia-naturality theorem applies to an arbitrary curve function field. This consumer
uses that theorem with the actual full topological abelianization. A change of geometric
fiber comparison is inner, so triviality for the specified original comparison suffices for
the comparison supplied by inertia naturality. The existing abelian inertia-range
injectivity then fixes every original boundary place when there are at least three of them.

The final theorem constructs an extension of the original open-curve automorphism to its
actual compactification and proves that it fixes every boundary center. No conclusion about
identity in positive genus is asserted. The remaining positive-genus Jacobian/Tate
faithfulness step is separate.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale AlgebraicCurve SchemeTheory
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.Abelian
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral

variable
    {K F : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F)
    {U : Scheme} [IsIntegral U] [CompactSpace U]
    (j : U ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra F U.functionField]
    (hfield : algebraMap F U.functionField =
      (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra U.functionField Ω] [Algebra F Ω]
    [IsScalarTower F U.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure U.functionField Ω] [IsSepClosure F Ω]
    [∀ p : M.openBoundaryPlaces j, Algebra p.val.toValuationSubring Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower p.val.toValuationSubring F Ω]
    [Algebra K Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower K p.val.toValuationSubring Ω]
    (Q : ∀ p : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [∀ p, (Q p).IsMaximal]

local notation "xi" => U.genericExtensionMorphism Ω
local notation "G" => Aut (fiber xi)

omit [CompactSpace U] [IsSepClosed Ω] [IsSepClosure U.functionField Ω] in
private theorem fullAbelianAction_eq_id_apply_at
    (I : U ≅ U) (t₀ t : fiber (xi ≫ I.hom) ≅ fiber xi)
    (hAb : TopologicalAbelianization.map
        ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t₀)).comp
          (fundamentalGroupHom I.hom xi)) =
      ContinuousMonoidHom.id (TopologicalAbelianization G))
    (g : G) :
    TopologicalAbelianization.mk G
      (continuousConjAut t (fundamentalGroupHom I.hom xi g)) =
        TopologicalAbelianization.mk G g := by
  rw [continuousConjAut_eq_conj t₀ t]
  change TopologicalAbelianization.mk G
    (Aut.of (t₀.symm ≪≫ t) *
      continuousConjAut t₀ (fundamentalGroupHom I.hom xi g) *
        (Aut.of (t₀.symm ≪≫ t))⁻¹) = _
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  exact DFunLike.congr_fun hAb (TopologicalAbelianization.mk G g)

include hj hfield Q in
/-- Full abelian triviality fixes the actual boundary permutation of every compatible
compactification isomorphism, in arbitrary genus. -/
theorem boundaryPlaceEquiv_eq_self_of_fullAbelianAction_eq_id
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (I : U ≅ U) (t₀ : fiber (xi ≫ I.hom) ≅ fiber xi)
    (hAb : TopologicalAbelianization.map
        ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t₀)).comp
          (fundamentalGroupHom I.hom xi)) =
      ContinuousMonoidHom.id (TopologicalAbelianization G))
    (C : M.C ≅ M.C) (hC : C.hom ≫ M.toBase = M.toBase)
    (hcomm : I.hom ≫ j = j ≫ C.hom) (v : M.openBoundaryPlaces j) :
    boundaryPlaceEquivOfModelIso M M j j C I hcomm v = v := by
  have : Finite (M.openBoundaryPlaces j) := (M.openBoundaryPlaces_finite j).to_subtype
  obtain ⟨t, ht⟩ := exists_modelIso_boundaryInertia_fiber_transport
    M j hj hfield Q C hC I hcomm
  let w := boundaryPlaceEquivOfModelIso M M j j C I hcomm v
  let d : G →* G :=
    (continuousConjAut t).toMonoidHom.comp (fundamentalGroupHom I.hom xi).toMonoidHom
  let q : G →* TopologicalAbelianization G := TopologicalAbelianization.mk G
  have hmaps : q.comp d = q := MonoidHom.ext (fullAbelianAction_eq_id_apply_at I t₀ t hAb)
  let Iv : Subgroup G := genericPlaceInertia U v.val (Q v)
  let Iw : Subgroup G := genericPlaceInertia U w.val (Q w)
  have hRange : (Iv.map d).map q = Iw.map q := ht q v
  have himages : Iv.map q = Iw.map q :=
    (congrArg Iv.map hmaps.symm).trans ((Subgroup.map_map Iv q d).symm.trans hRange)
  have hplaces : v = w := by
    apply boundaryPlaceInertiaHom_range_injective M j hj hfield Q hthree
    exact (boundaryPlaceInertiaHom_range M j hj hfield Q v).trans
      (himages.trans (boundaryPlaceInertiaHom_range M j hj hfield Q w).symm)
  exact hplaces.symm

include hj hfield Q in
/-- The original open automorphism extends to an actual compactification
isomorphism fixing each boundary center. Neither extension nor boundary
fixedness is an additional hypothesis. -/
theorem exists_compactificationIso_fixing_boundary_of_fullAbelianAction_eq_id
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (I : U ≅ U) (hI : I.hom ≫ j ≫ M.toBase = j ≫ M.toBase)
    (t₀ : fiber (xi ≫ I.hom) ≅ fiber xi)
    (hAb : TopologicalAbelianization.map
        ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t₀)).comp
          (fundamentalGroupHom I.hom xi)) =
      ContinuousMonoidHom.id (TopologicalAbelianization G)) :
    ∃ C : M.C ≅ M.C,
      C.hom ≫ M.toBase = M.toBase ∧ I.hom ≫ j = j ≫ C.hom ∧
      ∀ v : M.openBoundaryPlaces j,
        C.hom (M.placeEquiv.symm v.val).val = (M.placeEquiv.symm v.val).val := by
  have : IsProper M.toBase := M.isProper
  have : SmoothOfRelativeDimension 1 M.toBase := M.smooth
  have hsem : I.hom ≫ (j ≫ M.toBase) ≫
      Spec.map (CommRingCat.ofHom (RingEquiv.refl K).toRingHom) = j ≫ M.toBase := by
    simpa only [RingEquiv.toRingHom_refl', CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
      using hI
  obtain ⟨C, hcomm, hC⟩ :=
    Scheme.exists_semilinear_compactificationIso M.toBase M.toBase j j I (RingEquiv.refl K) hsem
  have hlin : C.hom ≫ M.toBase = M.toBase := by
    simpa only [RingEquiv.toRingHom_refl', CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
      using hC
  refine ⟨C, hlin, hcomm.symm, ?_⟩
  intro v
  have hv := boundaryPlaceEquiv_eq_self_of_fullAbelianAction_eq_id
    M j hj hfield Q hthree I t₀ hAb C hlin hcomm.symm v
  have hc := boundaryPlaceEquivOfModelIso_center M M j j C I hcomm.symm v
  rw [hv] at hc
  exact hc.symm

include hj hfield Q in
/-- An open automorphism with trivial full geometric abelian action fixes
each omitted place. The coefficient-linear transport preserves inertia at
the same root parameter, including on curves with two omitted places. -/
theorem boundaryPlaceEquiv_eq_self_of_fullAbelianAction_eq_id_of_linearParameters
    [IsScalarTower K F Ω] [IsAlgClosure U.functionField Ω]
    (I : U ≅ U) (t₀ : fiber (xi ≫ I.hom) ≅ fiber xi)
    (hAb : TopologicalAbelianization.map
        ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t₀)).comp
          (fundamentalGroupHom I.hom xi)) =
      ContinuousMonoidHom.id (TopologicalAbelianization G))
    (C : M.C ≅ M.C) (hC : C.hom ≫ M.toBase = M.toBase)
    (hcomm : I.hom ≫ j = j ≫ C.hom) (v : M.openBoundaryPlaces j) :
    boundaryPlaceEquivOfModelIso M M j j C I hcomm v = v := by
  let : Finite (M.openBoundaryPlaces j) := (M.openBoundaryPlaces_finite j).to_subtype
  obtain ⟨a, ha, ht⟩ := exists_modelIso_boundaryInertiaLift_transport (Ω := Ω) (Λ := Ω)
    M M j j hj hj hfield hfield Q C hC I hcomm
  let t : fiber (xi ≫ I.hom) ≅ fiber xi :=
    eqToIso (congrArg fiber ha.symm) ≪≫
      (fiberSourceIso xi (Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op)).symm
  let w := boundaryPlaceEquivOfModelIso M M j j C I hcomm v
  obtain ⟨P, hP, hparam⟩ := ht v
  let : P.IsMaximal := hP
  obtain ⟨b, hb⟩ := primeToRoots_exists_ne_one K K
  apply boundaryPlaceInertiaHom_injective_at_parameter M j hj hfield Q b
    (primeToRoots_pow_ne_one K K hb (n := 2) (by decide))
  change boundaryPlaceInertiaHom M j hj hfield Q w b =
    boundaryPlaceInertiaHom M j hj hfield Q v b
  let z : G := boundaryPlaceInertiaLift M j hj hfield Q v b
  have hdest : boundaryPlaceInertiaHom M j hj hfield Q w b =
      TopologicalAbelianization.mk G (continuousConjAut t (fundamentalGroupHom I.hom xi z)) := by
    exact (boundaryPlaceInertiaHom_apply_of_maximal M j hj hfield Q w P
      (coordinateMap_surjective M j hj hfield) b).trans
        (congrArg (TopologicalAbelianization.mk G) (hparam b).symm)
  exact hdest.trans (fullAbelianAction_eq_id_apply_at I t₀ t hAb z)

end AnabelianGeometry.WeightFiltration
