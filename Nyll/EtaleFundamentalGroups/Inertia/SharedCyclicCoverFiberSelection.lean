module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.MatchedFiberCoverGroupTransport
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteDivisorialFiniteQuotientCompatibility

/-! # The finite fiber element of a literal common-field cover point -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups.Inertia

universe u

/-- Reading the actual finite-fiber element from a literal generic lift
recovers the same lift and the very same ambient field embedding. -/
theorem exists_finiteEtaleFiberPoint_of_genericExtension
    {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra X.functionField Ω]
    (W : FiniteEtale X) [IsConnected W] :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    ∀ [Algebra W.left.functionField Ω],
      W.left.genericExtensionMorphism Ω ≫ W.hom = X.genericExtensionMorphism Ω →
      ∃ z : (fiber (X.genericExtensionMorphism Ω)).obj W,
        actualFiberPointLift (X.genericExtensionMorphism Ω) W z =
          W.left.genericExtensionMorphism Ω ∧
        (finiteEtaleFiberPointFunctionFieldAlgHom W z).toRingHom =
          algebraMap W.left.functionField Ω := by
  intro WIntegral fieldAlgebra ambient h
  let x := X.genericExtensionMorphism Ω
  let v := W.left.genericExtensionMorphism Ω
  let e := fiberObjEquivHom x W
  let g : Over.mk x ⟶ W.toComma := Over.homMk v h
  let z := e.symm g
  have hz : actualFiberPointLift x W z = v := by
    exact congrArg (fun i : Over.mk x ⟶ W.toComma => i.left) (e.apply_symm_apply g)
  refine ⟨z, hz, ?_⟩
  have hs := finiteEtaleGenericHomFunctionFieldAlgHom_spec W (e z)
  have hp : Spec.map (CommRingCat.ofHom
      (finiteEtaleFiberPointFunctionFieldAlgHom W z).toRingHom) ≫
        W.left.fromSpecStalk (genericPoint W.left) = v :=
    hs.trans ((Category.id_comp _).trans hz)
  have he : CommRingCat.ofHom (finiteEtaleFiberPointFunctionFieldAlgHom W z).toRingHom =
      CommRingCat.ofHom (algebraMap W.left.functionField Ω) := by
    apply Spec.map_injective
    exact (cancel_mono (W.left.fromSpecStalk (genericPoint W.left))).mp hp
  exact congrArg CommRingCat.Hom.hom he

end EtaleFundamentalGroups.Inertia
