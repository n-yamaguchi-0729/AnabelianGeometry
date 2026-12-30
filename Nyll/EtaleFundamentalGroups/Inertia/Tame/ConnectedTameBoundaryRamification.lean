/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.Tame.TameBoundaryRamification
public import Nyll.EtaleFundamentalGroups.Tame.TameGaloisDomination
public import Nyll.AlgebraicCurves.Models.Ramification.NormalizationIndexDescent
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteEtaleFunctionFieldTower

/-!
# Actual boundary indices for every connected tame cover

A tame Galois domination retains the original wild kernel. The original normalization index
of the specified connected cover divides an index of that domination. Thus the native tame
condition supplies prime-to-p indices without requiring the original cover to be Galois.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry SchemeTheory TopologicalSpace
open CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups.Tame

local instance connectedOpenDominant {X U : Scheme} [IsIntegral X] [IsIntegral U]
    (j : U ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

/-- The original boundary normalization of any connected tame cover has
prime-to-characteristic indices; Galois domination and index divisibility are supplied. -/
theorem connected_original_boundary_ramification_coprime_of_isTame
    {k : Type} [Field k] {X U : Scheme}
    [IsIntegral X] [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j]
    (W : FiniteEtale U) [IsConnected W] (htame : IsTame c j W)
    (x : X) (hx : IsClosed ({x} : Set X)) (hboundary : x ∉ Set.range j)
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    let _ : IsDominant j :=
      ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩
    let _ : IsDominant (U.fromSpecStalk (genericPoint U)) :=
      AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint U
    let A := X.presheaf.stalk x
    let _ : Algebra A U.functionField :=
      genericFieldSourceStalkAlgebra (L := U.functionField) (U.fromSpecStalk (genericPoint U) ≫ j) x
    let _ : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let _ : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let _ : Algebra A W.left.functionField :=
      ((algebraMap U.functionField W.left.functionField).comp
        (algebraMap A U.functionField)).toAlgebra
    ∀ (q : Ideal (integralClosure A W.left.functionField)) [q.IsMaximal],
      p.Coprime (q.ramificationIdx A) := by
  intro domJ domSource A alg hIntegral algW algAW q hq
  have : IsDiscreteValuationRing A :=
    SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x hx
  have : IsFractionRing A U.functionField :=
    genericFieldSourceStalk_isFractionRing (L := U.functionField)
      (U.fromSpecStalk (genericPoint U) ≫ j) x
  obtain ⟨D, hD, htameD, ⟨f⟩⟩ := exists_tame_galois_domination c j W htame
  have : IsGalois D := hD
  have : IsIntegral D.left := isIntegral_left_of_isConnected_finiteEtale D
  have : IsNormalIntegral W.left := isNormalIntegral_left_of_isConnected_finiteEtale W
  have : ConnectedSpace (FiniteEtale.mk f.left).left :=
    inferInstanceAs (ConnectedSpace D.left)
  have : IsConnected (FiniteEtale.mk f.left) :=
    FiniteEtale.isConnected_of_connectedSpace_left (FiniteEtale.mk f.left)
  let : Algebra U.functionField D.left.functionField := finiteEtaleFunctionFieldAlgebra D
  let : Algebra W.left.functionField D.left.functionField :=
    finiteEtaleFunctionFieldAlgebra (FiniteEtale.mk f.left)
  let : Algebra A D.left.functionField :=
    ((algebraMap U.functionField D.left.functionField).comp
      (algebraMap A U.functionField)).toAlgebra
  have : IsScalarTower A U.functionField W.left.functionField :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A U.functionField D.left.functionField :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower U.functionField W.left.functionField D.left.functionField :=
    finiteEtaleFunctionFieldAlgebra_isScalarTower D W f
  have : IsScalarTower A W.left.functionField D.left.functionField :=
    IsScalarTower.to₁₃₄ A U.functionField W.left.functionField D.left.functionField
  have : FiniteDimensional U.functionField W.left.functionField :=
    finiteDimensional_functionField_of_finiteEtale_isConnected W
  have : FiniteDimensional U.functionField D.left.functionField :=
    finiteDimensional_functionField_of_finiteEtale_isConnected D
  have : Algebra.IsSeparable U.functionField W.left.functionField :=
    isSeparable_functionField_of_finiteEtale_isConnected W
  have : Algebra.IsSeparable U.functionField D.left.functionField :=
    isSeparable_functionField_of_finiteEtale_isConnected D
  exact coprime_normalization_ramification_descends
    A U.functionField W.left.functionField D.left.functionField p
    (original_boundary_ramification_coprime_of_isTame c j D htameD x hx hboundary p) q

end EtaleFundamentalGroups.Tame
