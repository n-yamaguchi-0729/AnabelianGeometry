/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Tame.FundamentalGroup
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildCoverCharacters

/-!
# Original finite characters on tame subgroup preimages

Every pro-ell character of the original etale preimage kills the actual tame projection
kernel when ell is invertible in the base field. The statement allows coefficient groups in
a different universe.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory ProCGroups ProCGroups.ProC

namespace EtaleFundamentalGroups.Tame

universe u v

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

/-- Allowed-prime characters of every original closed subgroup preimage kill the
actual tame projection kernel, in every characteristic and coefficient universe. -/
theorem tamePreimage_character_kernel_of_isUnit
    {k : Type u} [Field k] {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k))
    (B : Subgroup (π₁ᵗ(c, j, U.genericExtensionMorphism (SeparableClosure U.functionField))))
    (hB : IsClosed (B : Set (π₁ᵗ(c, j,
      U.genericExtensionMorphism (SeparableClosure U.functionField)))))
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (hH : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup ℓ) H)
    (χ : B.comap (tameProjection c j
      (U.genericExtensionMorphism (SeparableClosure U.functionField))).toMonoidHom →ₜ* H) :
    (ContinuousMonoidHom.restrictPreimage
      (tameProjection c j
        (U.genericExtensionMorphism (SeparableClosure U.functionField))) B).toMonoidHom.ker
      ≤ χ.toMonoidHom.ker := by
  let Ω := SeparableClosure U.functionField
  let η := U.genericExtensionMorphism Ω
  let f := tameProjection c j η
  let P := B.comap f.toMonoidHom
  rcases CharP.exists' k with hzero | ⟨r, hr, hchar⟩
  · let : CharZero k := hzero
    intro b hb
    have heq : b.val = 1 := (tameProjection_bijective_of_charZero c j η).injective
      ((congrArg Subtype.val hb).trans (map_one f).symm)
    have hb1 : b = 1 := Subtype.ext heq
    rw [hb1]
    exact χ.map_one
  · let : Fact r.Prime := hr
    let : CharP k r := hchar
    have hrℓ : r ≠ ℓ := by
      intro heq
      apply hℓ.ne_zero
      rw [← heq]
      exact CharP.cast_eq_zero k r
    let N := boundaryWildKernel k U.functionField Ω c j (U.fromSpecStalk (genericPoint U))
    have hN : N = f.toMonoidHom.ker := (tameProjection_ker c j).symm
    have hNP : N ≤ P := by
      intro g hg
      change f g ∈ B
      have heq : f g = 1 := by
        change g ∈ f.toMonoidHom.ker
        rw [← hN]
        exact hg
      rw [heq]
      exact B.one_mem
    intro b hb
    have hbN : b.val ∈ N := by
      rw [hN]
      exact congrArg Subtype.val hb
    exact boundaryWild_subgroup_character_eq_one k U.functionField Ω c j
      (U.fromSpecStalk (genericPoint U)) r ℓ hrℓ P
      (hB.preimage f.continuous_toFun) hNP hH χ b hbN

end EtaleFundamentalGroups.Tame
