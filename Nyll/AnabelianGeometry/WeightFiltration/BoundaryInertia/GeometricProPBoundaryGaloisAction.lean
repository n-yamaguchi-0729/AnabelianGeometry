/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AnabelianGeometry.WeightFiltration.AlignedBoundaryGeometricGaloisAction
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.GeometricProPAbelianGaloisAction

/-! # Actual geometric Galois transport of primary inertia ranges

The finite-constant coefficient alignment identifies the given arithmetic
labels with literal coefficient base change. Reducing the geometric boundary
range comparison to the pro-p abelianization preserves its point formula.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open SchemeTheory EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.ProC ProCGroups.Abelian
open AnabelianGeometry.GeometricFundamentalGroup NeronModelInfra

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

variable
    (k K : Type) [Field k] [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra k K] [IsSepClosure k K]
    {C U : Scheme} [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) (i : U ⟶ C)


variable
    [IsIntegral (Limits.pullback (specMap k K) (i ≫ c))] [CompactSpace ↑(Limits.pullback (specMap
      k K) (i ≫ c))]
    {F : Type} [Field F] [Algebra K F]
    (M : CurveModel K F)
    (eC : M.C ≅ pullback c (specMap k K))
    (heC : eC.hom ≫ pullback.snd c (specMap k K) = M.toBase)
    (j : (Limits.pullback (specMap k K) (i ≫ c)) ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hproj : j ≫ eC.hom ≫ pullback.fst c (specMap k K) = pullback.snd (specMap k K) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k K) (i ≫ c))
    [Algebra F (Limits.pullback (specMap k K) (i ≫ c)).functionField]
    (hfield : algebraMap F (Limits.pullback (specMap k K) (i ≫ c)).functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra (Limits.pullback (specMap k K) (i ≫ c)).functionField Ω]
      [Algebra F Ω]
    [IsScalarTower F (Limits.pullback (specMap k K) (i ≫ c)).functionField Ω]
    [IsSepClosed Ω] [IsSepClosure (Limits.pullback (specMap k K) (i ≫ c)).functionField Ω]
      [IsSepClosure F Ω]
    [∀ p : M.openBoundaryPlaces j, Algebra p.val.toValuationSubring Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower p.val.toValuationSubring F Ω]
    [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower K p.val.toValuationSubring Ω]
    (Q : ∀ p : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [∀ p, (Q p).IsMaximal]

include eC heC hproj hbase hj hfield in
/-- The original Galois action on primary inertia applies the coefficient
automorphism to each root parameter. -/
theorem boundary_geometric_proP_root_action_of_alignedComparison
    (p : ℕ) [Fact p.Prime] :
    let η := Spec.map (CommRingCat.ofHom (algebraMap (Limits.pullback (specMap k K) (i ≫
      c)).functionField Ω))
    let xi := η ≫ (Limits.pullback (specMap k K) (i ≫ c)).fromSpecStalk (genericPoint
      (↑(Limits.pullback (specMap k K) (i ≫ c)) : Type))
    ∀ (_hcoef : xi ≫ pullback.fst (specMap k K) (i ≫ c) = ξ K Ω)
      (hactualBase : (xi ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c) = ξ k Ω)
      (_halign : fieldFiberExtensionIso k K Ω ≪≫
        (eqToIso (congrArg fiber hactualBase)).symm =
          ((nonempty_fiber_iso
            ((xi ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c))
            (ξ k K)).some).symm),
    let G := Aut (fiber xi)
    let π := ContinuousMonoidHom.quotientMk
      (proCResidualCore (FiniteGroupClass.pGroup p) G)
    ∀ σ : K ≃ₐ[k] K,
      ∃ (θ : M.C ≅ M.C) (g : SemilinearAut K F),
        θ.hom ≫ eC.hom ≫ pullback.fst c (specMap k K) =
          eC.hom ≫ pullback.fst c (specMap k K) ∧
        θ.hom ≫ M.toBase = M.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) ∧
        SemilinearAut.baseAut g = σ.toRingEquiv ∧
        (∀ x y : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase,
          y.val ≫ θ.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.val →
            M.pointEquivPlace y = g • M.pointEquivPlace x) ∧
        ∃ hS : ∀ p : Place K F,
          p ∈ M.openBoundaryPlaces j ↔ g • p ∈ M.openBoundaryPlaces j,
        ∀ (v : M.openBoundaryPlaces j) (t : (primeToRootsSystem K K).inverseLimit),
          geometricProPAbelianGaloisAction k K U (i ≫ c) xi p σ
              (TopologicalAbelianization.map π (boundaryPlaceInertiaHom M j hj hfield Q v t)) =
            TopologicalAbelianization.map π (boundaryPlaceInertiaHom M j hj hfield Q
              ⟨g • v.val, (hS v.val).mp v.property⟩
              (primeToRootsCoefficientMap K K σ.toRingHom t)) := by
  intro η xi hcoef hactualBase halign G π σ
  obtain ⟨θ, g, hθproj, hθbase, hgbase, hgpoint, hS, hroot⟩ :=
    boundary_geometric_root_action_of_alignedComparison
      k K c i M eC heC j hj hproj hbase hfield Q hcoef hactualBase halign σ
  refine ⟨θ, g, hθproj, hθbase, hgbase, hgpoint, hS, ?_⟩
  intro v t
  rw [geometricProPAbelianGaloisAction_map, hroot v t]

include eC heC hproj hbase hj hfield in
/-- With the original coefficient comparison aligned, the literal geometric
Galois action on boundary points is the action on actual primary inertia ranges. -/
theorem boundary_geometric_proP_range_action_of_alignedComparison
    (p : ℕ) [Fact p.Prime] :
    let η := Spec.map (CommRingCat.ofHom (algebraMap (Limits.pullback (specMap k K) (i ≫
      c)).functionField Ω))
    let xi := η ≫ (Limits.pullback (specMap k K) (i ≫ c)).fromSpecStalk (genericPoint
      (↑(Limits.pullback (specMap k K) (i ≫ c)) : Type))
    ∀ (_hcoef : xi ≫ pullback.fst (specMap k K) (i ≫ c) = ξ K Ω)
      (hactualBase : (xi ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c) = ξ k Ω)
      (_halign : fieldFiberExtensionIso k K Ω ≪≫
        (eqToIso (congrArg fiber hactualBase)).symm =
          ((nonempty_fiber_iso
            ((xi ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c))
            (ξ k K)).some).symm),
    let G := Aut (fiber xi)
    let π := ContinuousMonoidHom.quotientMk
      (proCResidualCore (FiniteGroupClass.pGroup p) G)
    let r := fun v : M.openBoundaryPlaces j =>
      (genericPlaceInertia (pullback (specMap k K) (i ≫ c)) v.val (Q v)).map
        ((TopologicalAbelianization.mkₜ _).comp π).toMonoidHom
    ∀ σ : K ≃ₐ[k] K,
      ∃ (θ : M.C ≅ M.C) (g : SemilinearAut K F),
        θ.hom ≫ eC.hom ≫ pullback.fst c (specMap k K) =
          eC.hom ≫ pullback.fst c (specMap k K) ∧
        θ.hom ≫ M.toBase = M.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) ∧
        SemilinearAut.baseAut g = σ.toRingEquiv ∧
        (∀ x y : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase,
          y.val ≫ θ.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.val →
            M.pointEquivPlace y = g • M.pointEquivPlace x) ∧
        ∃ hS : ∀ p : Place K F,
          p ∈ M.openBoundaryPlaces j ↔ g • p ∈ M.openBoundaryPlaces j,
        ∀ v : M.openBoundaryPlaces j,
          (r v).map (geometricProPAbelianGaloisAction k K U (i ≫ c) xi p σ).toMonoidHom =
            r ⟨g • v.val, (hS v.val).mp v.property⟩ := by
  intro η xi hcoef hactualBase halign G π r σ
  obtain ⟨θ, g, hθproj, hθbase, hgbase, hgpoint, hS, hr⟩ :=
    boundary_geometric_range_action_of_alignedComparison
      k K c i M eC heC j hj hproj hbase hfield Q hcoef hactualBase halign σ
  refine ⟨θ, g, hθproj, hθbase, hgbase, hgpoint, hS, ?_⟩
  let A := TopologicalAbelianization.map π
  let ρ := geometricAbelianGaloisAction k K U (i ≫ c) xi σ
  let ρp := geometricProPAbelianGaloisAction k K U (i ≫ c) xi p σ
  let B := fun v : M.openBoundaryPlaces j =>
    (boundaryPlaceInertiaHom M j hj hfield Q v).toMonoidHom.range
  have hB (v : M.openBoundaryPlaces j) : (B v).map A.toMonoidHom = r v := by
    change ((boundaryPlaceInertiaHom M j hj hfield Q v).toMonoidHom.range).map
      A.toMonoidHom = r v
    rw [boundaryPlaceInertiaHom_range M j hj hfield Q v, Subgroup.map_map]
    rfl
  have hcomm : ρp.toMonoidHom.comp A.toMonoidHom = A.toMonoidHom.comp ρ.toMonoidHom :=
    MonoidHom.ext (geometricProPAbelianGaloisAction_map k K U (i ≫ c) xi p σ)
  intro v
  let w : M.openBoundaryPlaces j := ⟨g • v.val, (hS v.val).mp v.property⟩
  change (r v).map ρp.toMonoidHom = r w
  calc
    (r v).map ρp.toMonoidHom = ((B v).map A.toMonoidHom).map ρp.toMonoidHom :=
      congrArg (fun H => H.map ρp.toMonoidHom) (hB v).symm
    _ = (B v).map (ρp.toMonoidHom.comp A.toMonoidHom) :=
      Subgroup.map_map (B v) ρp.toMonoidHom A.toMonoidHom
    _ = (B v).map (A.toMonoidHom.comp ρ.toMonoidHom) :=
      congrArg (fun t => (B v).map t) hcomm
    _ = ((B v).map ρ.toMonoidHom).map A.toMonoidHom :=
      (Subgroup.map_map (B v) A.toMonoidHom ρ.toMonoidHom).symm
    _ = (B w).map A.toMonoidHom := congrArg (fun H => H.map A.toMonoidHom) (hr v)
    _ = r w := hB w

end AnabelianGeometry.WeightFiltration
