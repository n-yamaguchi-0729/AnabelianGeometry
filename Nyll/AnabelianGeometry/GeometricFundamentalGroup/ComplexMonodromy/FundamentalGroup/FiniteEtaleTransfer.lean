/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCover
public import Nyll.ProCGroups.FiniteGeneration.OpenSubgroups

/-!
# Topological finite generation on connected finite étale covers

Changing the geometric point gives a topological group isomorphism. At
compatible points the group of the cover is the stabilizer of a point
of a finite discrete fiber, hence an open subgroup.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.FiniteGeneration
open scoped FintypeCatDiscrete

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

universe u

variable {U V : Scheme.{u}} [ConnectedSpace V]
  {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']

/-- Topological finite generation of the étale fundamental group is
independent of the chosen geometric point. -/
theorem topologicallyFinitelyGenerated_fundamentalGroup_of_changeBasePoint
    (x : Spec (.of Ω) ⟶ V) (y : Spec (.of Ω') ⟶ V)
    (h : TopologicallyFinitelyGenerated π₁ᵉᵗ(x)) :
    TopologicallyFinitelyGenerated π₁ᵉᵗ(y) := by
  obtain ⟨t⟩ := nonempty_fiber_iso x y
  let e := fundamentalGroupIsoOfFiberIso x y t
  exact topologicallyFinitelyGenerated_of_continuousSurjective
    e.toContinuousMonoidHom e.surjective h

/-- The group of a finite étale cover at a lifted point is an open subgroup
of the group of the base. Thus it inherits topological finite generation. -/
theorem topologicallyFinitelyGenerated_fundamentalGroup_of_lift
    (A : FiniteEtale V) (x : Spec (.of Ω) ⟶ A.left)
    (h : TopologicallyFinitelyGenerated π₁ᵉᵗ(x ≫ A.hom)) :
    TopologicallyFinitelyGenerated π₁ᵉᵗ(x) := by
  let y := liftedFiberPointOverComposite A x
  let H : OpenSubgroup π₁ᵉᵗ(x ≫ A.hom) :=
    ⟨MulAction.stabilizer _ y, stabilizer_isOpen _ y⟩
  let e := fundamentalGroupEquivStabilizerOfLiftOverComposite A x
  exact topologicallyFinitelyGenerated_of_continuousSurjective
    e.symm.toContinuousMonoidHom e.symm.surjective
    (topologicallyFinitelyGenerated_openSubgroup h H)

/-- Transfer topological finite generation up a finite étale morphism.
The two base points need not map to one another. -/
theorem topologicallyFinitelyGenerated_fundamentalGroup_of_finiteEtale
    (f : U ⟶ V) [IsFiniteEtale f]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Ω') ⟶ V)
    (h : TopologicallyFinitelyGenerated π₁ᵉᵗ(y)) :
    TopologicallyFinitelyGenerated π₁ᵉᵗ(x) :=
  topologicallyFinitelyGenerated_fundamentalGroup_of_lift (FiniteEtale.mk f) x
    (topologicallyFinitelyGenerated_fundamentalGroup_of_changeBasePoint y (x ≫ f) h)

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
