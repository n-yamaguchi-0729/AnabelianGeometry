/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.SmoothCurve
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.ComplexEmbedding
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Geometric finite generation over finitely generated fields

In characteristic zero the chosen separable closure is algebraically
closed and admits a complex embedding. The resulting generator property
of the geometric fiber does not depend on the embedding.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open ProCGroups.FiniteGeneration

universe u

/-- The geometric fundamental group of a geometrically connected
smooth curve over a finitely generated extension of ℚ is topologically
finitely generated. -/
theorem topologicallyFinitelyGenerated_geometricFiber_of_fg
    (k L : Type u) [Field k] [Field L] [Algebra k L] [IsSepClosure k L]
    [Field.FG k] [CharZero k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f) :
    TopologicallyFinitelyGenerated (Aut (fiber xi)) := by
  have : IsSepClosed L := IsSepClosure.sep_closed k
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : IsAlgClosed L := inferInstance
  obtain ⟨e⟩ := nonempty_complex_embedding_of_fg_algebraic k L
  let : Algebra L ℂ := e.toAlgebra
  exact topologicallyFinitelyGenerated_smoothCurve
    (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k L))) f) xi

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
