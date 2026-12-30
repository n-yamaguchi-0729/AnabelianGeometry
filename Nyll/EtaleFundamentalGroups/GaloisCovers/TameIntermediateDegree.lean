/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Tame.FiniteTame
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenCoverInvariants
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap

/-!
# Tameness and strict degree growth in the original intermediate tower

Tameness descends along the actual quotient map by surjectivity on the original geometric
fiber. The strict degree comparison is the tower formula on the original three function
fields, with its scalar tower proved from the original scheme square.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups.Tame

/-- A connected quotient of an actual tame cover is tame for the same
original compactification and geometric generic fiber. -/
theorem isTame_of_hom_from_isTame
    {K : Type} [Field K] {Y X : Scheme} [IsIntegral Y] [IsIntegral X]
    (c : Y ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c]
    (j : X ⟶ Y) [IsOpenImmersion j]
    (A B : FiniteEtale X) [IsConnected A] [IsConnected B]
    (f : A ⟶ B) (hA : IsTame c j A) : IsTame c j B := by
  apply (isTame_iff c j B).mpr
  intro x hx hb g hg b
  let Ω := SeparableClosure X.functionField
  let geom := X.genericExtensionMorphism Ω
  let F : FiniteEtale X ⥤ FintypeCat := FiniteEtale.fiber (X := X) geom
  obtain ⟨a, rfl⟩ := surjective_of_nonempty_fiber_of_isConnected F f b
  let g' : Aut F := g
  change g' • F.map f a = F.map f a
  rw [mulAction_naturality]
  exact congrArg (F.map f) ((isTame_iff c j A).mp hA x hx hb g hg a)

end EtaleFundamentalGroups.Tame

namespace EtaleFundamentalGroups

/-- A nontrivial relative Galois deck transformation makes the degree of the
original upper cover strictly larger than that of its actual intermediate. -/
theorem functionField_degree_lt_of_nontrivial_intermediate_deck
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (A B : FiniteEtale X) [IsConnected A] [IsConnected B] [ConnectedSpace B.left]
    (f : A ⟶ B) [IsGalois (C := FiniteEtale B.left) (FiniteEtale.mk f.left)]
    (σ : Aut (FiniteEtale.mk f.left)) (hσ : σ ≠ 1) :
    let _ : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
    let _ : IsIntegral B.left := isIntegral_left_of_isConnected_finiteEtale B
    let _ : Algebra X.functionField A.left.functionField := finiteEtaleFunctionFieldAlgebra A
    let _ : Algebra X.functionField B.left.functionField := finiteEtaleFunctionFieldAlgebra B
    Module.finrank X.functionField B.left.functionField <
      Module.finrank X.functionField A.left.functionField := by
  intro hA hB algA algB
  have : IsNormalIntegral B.left := isNormalIntegral_left_of_isConnected_finiteEtale B
  have : IsLocallyNoetherian B.left := isLocallyNoetherian_left_finiteEtale B
  have : IsIntegral ((Functor.id Scheme).obj A.left) := hA
  have : IsIntegral ((Functor.id Scheme).obj B.left) := hB
  have : IsIntegral ((Functor.fromPUnit X).obj A.right) := inferInstanceAs (IsIntegral X)
  have : IsIntegral ((Functor.fromPUnit X).obj B.right) := inferInstanceAs (IsIntegral X)
  let R := FiniteEtale.mk f.left
  let : Algebra B.left.functionField A.left.functionField := finiteEtaleFunctionFieldAlgebra R
  have : FiniteDimensional X.functionField A.left.functionField :=
    finiteDimensional_functionField_of_finiteEtale_isConnected A
  have : FiniteDimensional X.functionField B.left.functionField :=
    finiteDimensional_functionField_of_finiteEtale_isConnected B
  have : FiniteDimensional B.left.functionField A.left.functionField :=
    finiteDimensional_functionField_of_finiteEtale_isConnected R
  have : IsScalarTower X.functionField B.left.functionField A.left.functionField := by
    apply IsScalarTower.of_algebraMap_eq'
    have : IsDominant f.left := ⟨finiteEtale_hom_denseRange_of_isConnected R⟩
    have : IsDominant B.hom := ⟨finiteEtale_hom_denseRange_of_isConnected B⟩
    have : IsDominant A.hom := ⟨finiteEtale_hom_denseRange_of_isConnected A⟩
    change AlgebraicGeometry.functionFieldMap A.hom =
      (AlgebraicGeometry.functionFieldMap f.left).comp (AlgebraicGeometry.functionFieldMap B.hom)
    suffices h : CommRingCat.ofHom (AlgebraicGeometry.functionFieldMap A.hom) =
        CommRingCat.ofHom (AlgebraicGeometry.functionFieldMap B.hom) ≫
          CommRingCat.ofHom (AlgebraicGeometry.functionFieldMap f.left) from
      congrArg CommRingCat.Hom.hom h
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk (genericPoint X))).mp
    rw [Spec.map_comp, Category.assoc,
      functionFieldMap_fromSpecStalk (X := B.left) (Y := X) B.hom,
      ← Category.assoc, functionFieldMap_fromSpecStalk (X := A.left) (Y := B.left) f.left,
      functionFieldMap_fromSpecStalk (X := A.left) (Y := X) A.hom, Category.assoc]
    exact congrArg (A.left.fromSpecStalk (genericPoint A.left) ≫ ·)
      (MorphismProperty.Over.w f).symm
  have hmul := Module.finrank_mul_finrank
    X.functionField B.left.functionField A.left.functionField
  have hpos := Module.finrank_pos (R := X.functionField) (M := B.left.functionField)
  have hrel := one_lt_functionField_degree_of_nontrivial_galois_deck R σ hσ
  change 1 < Module.finrank B.left.functionField A.left.functionField at hrel
  nlinarith

end EtaleFundamentalGroups
