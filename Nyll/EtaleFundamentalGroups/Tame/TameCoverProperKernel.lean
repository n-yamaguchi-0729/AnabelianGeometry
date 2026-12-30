/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.ConnectedCoverInertiaProperKernel
public import Nyll.EtaleFundamentalGroups.Inertia.OriginalBoundarySourcePlaceInertia
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildRestrictionKernel
public import Nyll.EtaleFundamentalGroups.Tame.FiniteTame
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverInjectivity

/-!
# The original wild kernel dies on the proper curve of every tame cover

Tameness puts the original wild kernel inside the actual pointed cover image.
For each original normalization prime, the actual source-place comparison
and connected-cover inertia intersection identify its restriction with upper
place inertia. The original proper compactification kills that full inertia.
The existing closed-normal-generator lemma therefore gives the actual kernel
inclusion needed to descend characteristic-primary proper character lifts.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve SchemeTheory
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory
open AnabelianGeometry.WeightFiltration EtaleFundamentalGroups.Inertia

namespace EtaleFundamentalGroups.Tame

attribute [local instance] Inertia.normalizationCommAlgGaloisAction
attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

local instance coverProperOpenDominant {X U : Scheme}
    [IsIntegral X] [IsIntegral U] (j : U ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩

/-- The full original boundary-wild kernel, restricted through the actual
pointed tame cover, is killed by its actual proper compactification map. -/
theorem connectedTameCover_boundaryWildKernel_le_proper_kernel
    {k : Type} [Field k] {X U : Scheme} [IsIntegral X] [IsIntegral U]
    [IsNormalIntegral U] [IsLocallyNoetherian U] [QuasiSeparatedSpace U]
    [Algebra k U.functionField]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j]
    (hbase : (U.fromSpecStalk (genericPoint U) ≫ j) ≫ c =
      Spec.map (CommRingCat.ofHom (algebraMap k U.functionField)))
    (W : FiniteEtale U) [IsConnected W] (htame : IsTame c j W) :
    let Ω := SeparableClosure U.functionField
    ∀ w : (fiber (U.genericExtensionMorphism Ω)).obj W,
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let K := U.functionField
    let L := W.left.functionField
    let : Algebra K L := finiteEtaleFunctionFieldAlgebra W
    let : FiniteDimensional K L :=
      finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : Algebra.IsSeparable K L :=
      isSeparable_functionField_of_finiteEtale_isConnected W
    let g := fiberObjEquivHom (U.genericExtensionMorphism Ω) W w
    let fField := finiteEtaleGenericHomFunctionFieldAlgHom W g
    let : Algebra L Ω := fField.toRingHom.toAlgebra
    let : IsScalarTower K L Ω := by
      apply IsScalarTower.of_algebraMap_eq'
      apply RingHom.ext
      intro z
      change algebraMap U.functionField Ω z =
        fField (algebraMap U.functionField W.left.functionField z)
      exact (fField.commutes z).symm
    let : IsSepClosure L Ω :=
      ⟨IsSepClosure.sep_closed K,
        Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    let jL := W.left.fromSpecStalk (genericPoint W.left)
    let hpoint : (ξ L Ω ≫ jL) ≫ W.hom = U.genericExtensionMorphism Ω :=
      finiteEtaleGenericHomFunctionFieldAlgHom_spec_comp W g
    let i := (pointedFundamentalGroupHom W.hom (ξ L Ω ≫ jL)
      (U.genericExtensionMorphism Ω) hpoint)
    let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' rfl
    ∀ {Y : Scheme} [IsIntegral Y] [IsNormalIntegral Y]
      (c' : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c'] [IsProper c']
      (j' : W.left ⟶ Y) [IsOpenImmersion j']
      (_hbase' : (jL ≫ j') ≫ c' = Spec.map (CommRingCat.ofHom (algebraMap k L))),
      (boundaryWildKernel k K Ω c j (U.fromSpecStalk (genericPoint U))).comap
          i.toMonoidHom ≤
        (fundamentalGroupHom j' (ξ L Ω ≫ jL)).toMonoidHom.ker := by
  intro Ω w hIntegral K L algKL finKL sepKL g fField algLΩ towerKLΩ sepClosureL jL hpoint i
    algkL towerkKL Y hY hYnormal c' hc' hproper j' hj' hbase'
  let p := U.fromSpecStalk (genericPoint U)
  let q := fundamentalGroupHom j' (ξ L Ω ≫ jL)
  have hi : Function.Injective i :=
    pointedFundamentalGroupHom_injective W (ξ L Ω ≫ jL)
      (U.genericExtensionMorphism Ω) hpoint
  have hN : boundaryWildKernel k K Ω c j p ≤ i.toMonoidHom.range := by
    rw [connectedCover_sameGenericLift_range Ω W w]
    intro γ hγ
    exact (trivialMonodromy_iff (fiber (U.genericExtensionMorphism Ω))
      (boundaryWildKernel k K Ω c j p) W).mp htame γ hγ w
  apply boundaryWildKernel_comap_le_ker_of_inertia_intersections k K Ω c j p i hi q hN
  intro x hx A algAF fracAF algAΩ towerAFΩ Q hQ
  have : Q.IsMaximal := hQ
  let : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
  have hsource :=
    exists_original_boundary_sourcePlace_inertia_image c j hbase (Ω := Ω) ⟨x, hx⟩
  obtain ⟨Qv, hQv, hmap⟩ := @hsource Q hQ
  rw [hmap]
  have hcover := connectedCover_actualPlaceInertia_le_proper_kernel Ω
    (closedPointSourcePlace c (p ≫ j) hbase ⟨x, hx⟩)
  have hcoverQ := @hcover Qv hQv
  exact hcoverQ W w c' j' hbase'

end EtaleFundamentalGroups.Tame
