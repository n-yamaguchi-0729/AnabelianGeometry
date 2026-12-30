/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Tame.FundamentalGroup

/-!
# The actual tame restriction for an empty boundary

Every original finite etale cover is tame when the open immersion is surjective. Thus the
canonical restriction on fibre automorphisms is an isomorphism in every characteristic, with
no chosen abstract comparison.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups.Tame

universe u

variable {k : Type u} [Field k] {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j] (hj : Function.Surjective j)

include hj in
/-- An empty actual boundary makes every original finite etale cover tame. -/
theorem isTame_of_surjective_open (W : FiniteEtale U) : IsTame c j W := by
  apply (isTame_iff c j W).mpr
  intro x _hx hboundary
  exact False.elim (hboundary (hj x))

include hj in
/-- Restriction to actual tame covers is bijective when the boundary is empty. -/
theorem tameProjection_bijective_of_surjective_open
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U) :
    Function.Bijective (tameProjection c j x) := by
  refine ⟨?_, tameProjection_surjective c j x⟩
  intro γ δ h
  apply Aut.ext
  apply Iso.ext
  ext W a
  let V : FiniteTame c j := ⟨W, isTame_of_surjective_open c j hj W⟩
  exact congrArg (fun q : π₁ᵗ(c, j, x) => q.asIso.hom.app V a) h

/-- The actual etale-to-tame restriction is a topological isomorphism for
an empty original boundary, in every characteristic. -/
noncomputable def tameProjectionEquivOfSurjectiveOpen
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U) :
    π₁ᵉᵗ(x) ≃ₜ* π₁ᵗ(c, j, x) :=
  ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
    (tameProjection c j x).toMonoidHom (tameProjection c j x).continuous_toFun
    (tameProjection_bijective_of_surjective_open c j hj x)

/-- The comparison is the original tame projection on every representative. -/
@[simp] theorem tameProjectionEquivOfSurjectiveOpen_apply
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ U) (γ : π₁ᵉᵗ(x)) :
    tameProjectionEquivOfSurjectiveOpen c j hj x γ = tameProjection c j x γ := rfl

end EtaleFundamentalGroups.Tame
