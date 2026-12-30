module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.NamedModelPointedInertia

/-! # The covering-field algebra of the same original pointed lift -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups EtaleFundamentalGroups.Inertia

namespace AlgebraicGeometry.FiniteEtale

/-- Equality with the prescribed generic lift records the identical
ambient algebra on the actual covering function field. -/
theorem actualFiberPointAlgebra_eq_of_genericExtension
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    (Ω : Type) [Field Ω] [IsSepClosed Ω] [Algebra U.functionField Ω]
    (W : FiniteEtale U) [IsConnected W]
    (z : (fiber (U.genericExtensionMorphism Ω)).obj W) :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    ∀ [a : Algebra W.left.functionField Ω],
      actualFiberPointLift (U.genericExtensionMorphism Ω) W z = W.left.genericExtensionMorphism Ω →
      (finiteEtaleFiberPointFunctionFieldAlgHom W z).toRingHom.toAlgebra = a := by
  intro intW algW a hz
  let j := (finiteEtaleFiberPointFunctionFieldAlgHom W z).toRingHom
  let η := W.left.fromSpecStalk (genericPoint W.left)
  have hp : Spec.map (CommRingCat.ofHom j) ≫ η =
      Spec.map (CommRingCat.ofHom (algebraMap W.left.functionField Ω)) ≫ η :=
    (actualFiberPointLift_eq_genericExtension_of_embedding Ω W z).trans hz
  have hf := congrArg CommRingCat.Hom.hom
    (Spec.map_injective ((cancel_mono η).mp hp))
  exact (congrArg RingHom.toAlgebra hf).trans toAlgebra_algebraMap

end AlgebraicGeometry.FiniteEtale
