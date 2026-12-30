/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusOriginalBase
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalModelClosedCuspDecomposition
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperAbelianFaithfulness

/-!
# Geometric abelian faithfulness for hyperbolic curves in characteristic zero

A change of geometric base point permits the use of the geometric generic
point for the inertia argument. For genus at least two the proper curve
argument works directly at the original point. Hence only the hyperbolicity
inequality remains, and the source and target points can be chosen freely.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

/-- Triviality of the full abelian action can be transported between arbitrary
geometric base points of a connected scheme. -/
theorem exists_fullAbelianAction_eq_id_of_changeBasePoint
    {X : Scheme} [ConnectedSpace X]
    {Ω κ : Type} [Field Ω] [IsSepClosed Ω] [Field κ] [IsSepClosed κ]
    (f : X ⟶ X) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of κ) ⟶ X)
    (t : fiber (x ≫ f) ≅ fiber x)
    (hAb : TopologicalAbelianization.map
        ((ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
          (fundamentalGroupHom f x)) =
      ContinuousMonoidHom.id (TopologicalAbelianization π₁ᵉᵗ(x))) :
    ∃ c : fiber (y ≫ f) ≅ fiber y,
      TopologicalAbelianization.map
          ((ContinuousMonoidHom.ofClass (continuousConjAut c)).comp
            (fundamentalGroupHom f y)) =
        ContinuousMonoidHom.id (TopologicalAbelianization π₁ᵉᵗ(y)) := by
  obtain ⟨s⟩ := nonempty_fiber_iso x y
  let r : fiber (x ≫ f) ≅ fiber (y ≫ f) :=
    (pullbackFiberIso f x).symm ≪≫
      Functor.isoWhiskerLeft (FiniteEtale.pullback f) s ≪≫ pullbackFiberIso f y
  let c := r.symm ≪≫ t ≪≫ s
  have hc : r ≪≫ c = t ≪≫ s := by
    dsimp only [c]
    rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  refine ⟨c, ?_⟩
  apply TopologicalAbelianization.hom_ext
  intro b
  obtain ⟨a, rfl⟩ := s.conjAut.surjective b
  have hr : r.conjAut (fundamentalGroupHom f x a) =
      fundamentalGroupHom f y (s.conjAut a) :=
    fundamentalGroupHom_conjAut f x y s a
  change TopologicalAbelianization.mk π₁ᵉᵗ(y)
    (c.conjAut (fundamentalGroupHom f y (s.conjAut a))) =
      TopologicalAbelianization.mk π₁ᵉᵗ(y) (s.conjAut a)
  rw [← hr, ← Iso.trans_conjAut, hc, Iso.trans_conjAut]
  have ha : TopologicalAbelianization.mk π₁ᵉᵗ(x)
      (t.conjAut (fundamentalGroupHom f x a)) =
      TopologicalAbelianization.mk π₁ᵉᵗ(x) a :=
    DFunLike.congr_fun hAb (TopologicalAbelianization.mk π₁ᵉᵗ(x) a)
  exact congrArg (TopologicalAbelianization.map
    (ContinuousMonoidHom.ofClass (continuousConjAut s))) ha

variable {K F : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [Field F] [Algebra K F] [IsCurveOver K F]
  (M : CurveModel K F) {U : Scheme} (j : U ⟶ M.C) [IsOpenImmersion j]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
  (hHyper : 0 < 2 * (genusFF K F : ℤ) + (Nat.card (M.openBoundaryPlaces j) : ℤ) - 2)

include hHyper

/-- The full abelian action at any geometric point of a hyperbolic curve
detects the identity automorphism, including when the boundary is empty. -/
theorem openCurveIso_eq_refl_of_fullAbelianAction_eq_id_of_hyperbolic
    (I : U ≅ U) (hI : I.hom ≫ j ≫ M.toBase = j ≫ M.toBase)
    (t : fiber (x ≫ I.hom) ≅ fiber x)
    (hAb : TopologicalAbelianization.map
        ((ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
          (fundamentalGroupHom I.hom x)) =
      ContinuousMonoidHom.id (TopologicalAbelianization π₁ᵉᵗ(x))) :
    I = Iso.refl U := by
  by_cases hg : 2 ≤ genusFF K F
  · exact openCurveIso_eq_refl_of_two_le_genus_of_fullAbelianAction_eq_id
      M hg j x I hI t hAb
  have : Nonempty U := ⟨x (IsLocalRing.closedPoint Ω)⟩
  have : IsIntegral U := isIntegral_of_isOpenImmersion j
  have : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  have : CompactSpace M.C := QuasiCompact.compactSpace_of_compactSpace M.toBase
  have : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace j
  have : GeometricallyIntegral M.toBase := geometricallyIntegral_of_isAlgClosed M.toBase
  have : Nonempty (M.openBoundaryPlaces j) :=
    (Nat.card_pos_iff.mp (show 0 < Nat.card (M.openBoundaryPlaces j) by omega)).1
  have hNum : 0 < 2 * (geometricGenus K M.toBase : ℤ) +
      (Nat.card (M.openBoundaryPlaces j) : ℤ) - 2 := by
    let : Algebra K M.C.functionField := M.functionFieldAlgebra
    have hEq : geometricGenus K M.toBase = genusFF K F :=
      (geometricGenus_eq_nativeFunctionField K M.toBase).trans
        (genusFF_eq_of_algEquiv M.ffAlgEquiv).symm
    rw [hEq]
    exact hHyper
  suffices generic : ∀ (κ : Type) [Field κ] [Algebra U.functionField κ]
      [IsAlgClosure U.functionField κ], I = Iso.refl U from
    generic (AlgebraicClosure U.functionField)
  intro κ hκ hUκ hClosure
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed U.functionField
  let e := M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion
  let : Algebra F U.functionField := e.toRingHom.toAlgebra
  let : Algebra F κ := ((algebraMap U.functionField κ).comp e.toRingHom).toAlgebra
  have : IsScalarTower F U.functionField κ := IsScalarTower.of_algebraMap_eq' rfl
  have : CharZero F := Algebra.charZero_of_charZero (R := K) (A := F)
  have : CharZero U.functionField :=
    Algebra.charZero_of_charZero (R := F) (A := U.functionField)
  have : IsAlgClosure F κ := modelFieldChart_isAlgClosure e
  have : IsSepClosure F κ := inferInstance
  have : IsSepClosure U.functionField κ := inferInstance
  let : Algebra K κ := ((algebraMap F κ).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K F κ := IsScalarTower.of_algebraMap_eq' rfl
  let (v : M.openBoundaryPlaces j) : Algebra v.val.toValuationSubring κ :=
    ((algebraMap F κ).comp (algebraMap v.val.toValuationSubring F)).toAlgebra
  have (v : M.openBoundaryPlaces j) : IsScalarTower v.val.toValuationSubring F κ :=
    IsScalarTower.of_algebraMap_eq' rfl
  have (v : M.openBoundaryPlaces j) : IsScalarTower K v.val.toValuationSubring κ :=
    IsScalarTower.to₁₂₄ K v.val.toValuationSubring F κ
  choose Q hQ using fun v : M.openBoundaryPlaces j => by
    have : Nontrivial (normalizationCommAlgCat v.val.toValuationSubring κ) :=
      (inferInstance : Nontrivial (integralClosure v.val.toValuationSubring κ))
    exact Ideal.exists_maximal (normalizationCommAlgCat v.val.toValuationSubring κ)
  have (v : M.openBoundaryPlaces j) : (Q v).IsMaximal := hQ v
  obtain ⟨s, hs⟩ := exists_fullAbelianAction_eq_id_of_changeBasePoint
    I.hom x (U.genericExtensionMorphism κ) t hAb
  exact openCurveIso_eq_of_fullAbelianAction_eq_of_affineHyperbolic
    M j j.denseRange_of_isOpenImmersion rfl Q hNum (j ≫ M.toBase)
      (U.genericExtensionMorphism κ) I (Iso.refl U) hI (Category.id_comp _)
      s (eqToIso (congrArg fiber (Category.comp_id _)))
      (hs.trans (fullAbelianMap_id _ _).symm)

/-- The full abelian action distinguishes any two coefficient-linear
isomorphisms from a hyperbolic curve. The target base point is arbitrary. -/
theorem openCurveIso_eq_of_fullAbelianAction_eq_of_hyperbolic
    {V : Scheme} (g : V ⟶ Spec (.of K)) {Λ : Type} [Field Λ] [IsSepClosed Λ]
    (y : Spec (.of Λ) ⟶ V)
    (α β : U ≅ V) (hα : α.hom ≫ g = j ≫ M.toBase)
    (hβ : β.hom ≫ g = j ≫ M.toBase)
    (tα : fiber (x ≫ α.hom) ≅ fiber y) (tβ : fiber (x ≫ β.hom) ≅ fiber y)
    (heq : TopologicalAbelianization.map
        ((ContinuousMonoidHom.ofClass (continuousConjAut tα)).comp
          (fundamentalGroupHom α.hom x)) =
      TopologicalAbelianization.map
        ((ContinuousMonoidHom.ofClass (continuousConjAut tβ)).comp
          (fundamentalGroupHom β.hom x))) :
    α = β := by
  have : Nonempty U := ⟨x (IsLocalRing.closedPoint Ω)⟩
  have : IsIntegral U := isIntegral_of_isOpenImmersion j
  exact openCurveIso_eq_of_automorphism_faithful (j ≫ M.toBase) x
    (openCurveIso_eq_refl_of_fullAbelianAction_eq_id_of_hyperbolic M j x hHyper)
    g y α β hα hβ tα tβ heq

end AnabelianGeometry.WeightFiltration
