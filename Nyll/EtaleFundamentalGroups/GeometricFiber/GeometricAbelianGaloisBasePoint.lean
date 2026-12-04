/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricFiberMarkedTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence

/-! # Repointing the actual geometric abelian Galois action -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian

universe u

namespace AlgebraicGeometry.FiniteEtale

/-- A geometric fibre path between points with the same coefficient point
induces an abelianization equivalence over the original Galois action. -/
theorem geometricAbelianGaloisAction_congr_sameCoefficient
    (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] (f : X ⟶ Spec (.of k))
    [ConnectedSpace (Limits.pullback (Spec.algebraMap k K) f : Scheme)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x y : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k K) f)
    (hxy : x ≫ Limits.pullback.fst (Spec.algebraMap k K) f =
      y ≫ Limits.pullback.fst (Spec.algebraMap k K) f)
    (t : fiber x ≅ fiber y) (σ : Gal(K/k)) (z : TopologicalAbelianization (π₁ᵉᵗ(x))) :
    TopologicalAbelianization.congr (continuousConjAut t)
      (geometricAbelianGaloisAction k K X f x σ z) =
    geometricAbelianGaloisAction k K X f y σ
      (TopologicalAbelianization.congr (continuousConjAut t) z) := by
  let p := Limits.pullback.snd (Spec.algebraMap k K) f
  let T := fiberIsoPushAlong p x y t
  obtain ⟨e, he, hEq⟩ := exists_geometricEquiv_equivariant_of_arithmeticEquiv k K X X f f x y
    (continuousConjAut T) (fiberIsoPushAlong_coefficientProjection_over_base k K f x y t hxy)
  have heq : e = continuousConjAut t := by
    apply DFunLike.ext
    intro g
    apply (arithmetic_exactSequence_of_isSepClosure k K X f y).1
    exact (he g).trans (fundamentalGroupHom_conjAut p x y t g)
  exact heq ▸ hEq σ z

end AlgebraicGeometry.FiniteEtale
