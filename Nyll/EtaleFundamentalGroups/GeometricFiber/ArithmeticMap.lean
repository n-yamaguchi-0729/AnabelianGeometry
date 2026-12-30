/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticComposite

/-!
# Arithmetic Map

Identifying the field fundamental group with its absolute Galois group
preserves the kernel of the arithmetic map.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory Limits CategoryTheory.PreGaloisCategory
namespace AlgebraicGeometry.FiniteEtale

/-- Identifying the field fundamental group with its absolute Galois group
preserves the kernel of the arithmetic map. -/
theorem arithmeticFundamentalGroupHom_ker
    (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X) :
    (arithmeticFundamentalGroupHom k K f xi).toMonoidHom.ker =
      (fundamentalGroupHom f xi).toMonoidHom.ker := by
  let : IsSepClosed K := IsSepClosure.sep_closed k
  let e : (K ≃ₐ[k] K) ≃ₜ* Aut (fib k K) :=
    { toHomeomorph := toAutHomeo (fib k K) (K ≃ₐ[k] K)
      map_mul' := (toAut (fib k K) (K ≃ₐ[k] K)).map_mul }
  let t : fiber (xi ≫ f) ≅ fib k K :=
    (nonempty_fiber_iso (xi ≫ f) (ξ k K)).some
  ext a
  change e.symm ((continuousConjAut t) (fundamentalGroupHom f xi a)) = 1 ↔
    fundamentalGroupHom f xi a = 1
  rw [← map_one e.symm, e.symm.injective.eq_iff,
    ← map_one (continuousConjAut t), (continuousConjAut t).injective.eq_iff]

end AlgebraicGeometry.FiniteEtale
