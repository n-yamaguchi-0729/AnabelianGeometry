/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Points.Covering
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Points.Descent
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Transitions.Generators
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.GaloisAlgebra.FixedRing

/-!
# Generators for the Galois group of an affine cover

Transition elements for a finite convex cover suffice. They have no
more invariants than the whole group, as the invariant functions give
continuous algebraic functions on the punctured plane.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open Polynomial Set
open scoped Point

variable {K B : Type*} [Field K] [CommRing B] [Algebra K ℂ] [Algebra K B]
  [Algebra K[X] B] [IsScalarTower K K[X] B]
  [IsDomain B] [IsNoetherianRing B]
  (G : Type*) [Group G] [MulSemiringAction G B] [SMulCommClass G K B]
  [hG : IsGaloisGroup G K[X] B] [Algebra.IsIntegral K[X] B] [IsAlgClosed K] [Finite G]

include hG in
/-- A bound for the number of generators which is independent of the
degree of the cover and depends only on the removed points. -/
theorem exists_generators_of_etale_away
    (hi : Function.Injective (algebraMap K[X] B)) (r : K[X]) (hr : r ≠ 0)
    (het : (Localization.awayMap (algebraMap K[X] B) r).Etale) :
    ∃ t : Finset G, t.card ≤ (4 ^ (r.rootSet ℂ).ncard) ^ 2 ∧
      Subgroup.closure (t : Set G) = ⊤ := by
  have := hG.commutes
  have := hG.isInvariant
  have hcov := Point.isCoveringMapOn_parameter G hi r het
  have hr' : {z : ℂ | aeval z r = 0} = r.rootSet ℂ :=
    Set.ext fun _ => (mem_rootSet_of_ne hr).symm
  rw [hr'] at hcov
  obtain ⟨t, a, ht, ha, hf⟩ :=
    exists_transition_generators (G := G) (r.rootSet_finite ℂ) hcov
      (Point.parameter_surjective hi) Point.parameter_smul (Point.exists_smul_eq G)
  exact ⟨t, ht, subgroup_eq_top_of_fixed_le_range (R := K[X]) _
    (Point.mem_range_of_invariant _ (r.rootSet_finite ℂ) a ha hf)⟩

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
