module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.TameAbelianProPComparison

/-!
# Abelian pro-ell comparison for the original tame covering subgroup

The original restriction map on the full inverse image of a closed tame subgroup induces an
equivalence on maximal abelian pro-ell quotients. The existing wild-subgroup character
theorem supplies the kernel calculation. No comparison of the entire covering fundamental
group is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace EtaleFundamentalGroups.Tame

universe u

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type u} [Field k] {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j]

local notation "Ωη" => SeparableClosure U.functionField
local notation "η" => Spec.map (CommRingCat.ofHom (algebraMap U.functionField Ωη)) ≫
  U.fromSpecStalk (genericPoint U)

/-- A closed subgroup of the actual tame group and its full preimage have the
same actual abelian pro-ell quotient in positive characteristic away from ell. -/
theorem tamePreimageProjection_ker_le_abelianProP
    (r ℓ : ℕ) [Fact r.Prime] [Fact ℓ.Prime] [CharP k r] (hrℓ : r ≠ ℓ)
    (B : Subgroup (π₁ᵗ(c, j, η))) (hB : IsClosed (B : Set (π₁ᵗ(c, j, η)))) :
    (ContinuousMonoidHom.restrictPreimage (tameProjection c j η) B).toMonoidHom.ker ≤
      AbelianProPQuotient.kernel ℓ (B.comap (tameProjection c j η).toMonoidHom) := by
  let f := tameProjection c j η
  let P := B.comap f.toMonoidHom
  have hP : IsClosed (P : Set (π₁ᵉᵗ(η))) := hB.preimage f.continuous_toFun
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP.isCompact
  intro b hb
  let N := boundaryWildKernel k U.functionField Ωη c j (U.fromSpecStalk (genericPoint U))
  have hN : N = f.toMonoidHom.ker := (tameProjection_ker c j).symm
  have hNP : N ≤ P := by
    intro g hg
    change f g ∈ B
    have hg' : f g = 1 := by
      change g ∈ f.toMonoidHom.ker
      rw [← hN]
      exact hg
    rw [hg']
    exact B.one_mem
  have hbN : b.val ∈ N := by
    rw [hN]
    exact congrArg Subtype.val hb
  exact boundaryWild_subgroup_character_eq_one k U.functionField Ωη c j
    (U.fromSpecStalk (genericPoint U)) r ℓ hrℓ P hP hNP
    (AbelianProPQuotient.hasOpenNormalBasisInClass ℓ P)
    (AbelianProPQuotient.mk ℓ P) b hbN

/-- The covering-subgroup comparison works in every characteristic when the coefficient prime is
invertible. -/
theorem tamePreimageProjection_ker_le_abelianProP_of_isUnit
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k))
    (B : Subgroup (π₁ᵗ(c, j, η))) (hB : IsClosed (B : Set (π₁ᵗ(c, j, η)))) :
    (ContinuousMonoidHom.restrictPreimage (tameProjection c j η) B).toMonoidHom.ker ≤
      AbelianProPQuotient.kernel ℓ (B.comap (tameProjection c j η).toMonoidHom) := by
  rcases CharP.exists' k with hzero | ⟨r, hr, hchar⟩
  · let : CharZero k := hzero
    let f := tameProjection c j η
    let P := B.comap f.toMonoidHom
    have : CompactSpace P :=
      isCompact_iff_compactSpace.mp (hB.preimage f.continuous_toFun).isCompact
    intro b hb
    have heq : b.val = 1 := (tameProjection_bijective_of_charZero c j η).injective
      ((congrArg Subtype.val hb).trans (map_one f).symm)
    have hb1 : b = 1 := Subtype.ext heq
    rw [hb1]
    exact (AbelianProPQuotient.kernel ℓ P).one_mem
  · let : Fact r.Prime := hr
    let : CharP k r := hchar
    have hrℓ : r ≠ ℓ := by
      intro heq
      apply hℓ.ne_zero
      rw [← heq]
      exact CharP.cast_eq_zero k r
    exact tamePreimageProjection_ker_le_abelianProP c j r ℓ hrℓ B hB

/-- The original restriction to a closed tame covering subgroup induces the
canonical abelian pro-ell equivalence in every allowed characteristic. -/
def tamePreimageAbelianProPEquivOfIsUnit
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k))
    (B : Subgroup (π₁ᵗ(c, j, η))) (hB : IsClosed (B : Set (π₁ᵗ(c, j, η)))) :
    AbelianProPQuotient ℓ (B.comap (tameProjection c j η).toMonoidHom) ≃ₜ*
      AbelianProPQuotient ℓ B := by
  let f := tameProjection c j η
  let P := B.comap f.toMonoidHom
  have : CompactSpace P :=
    isCompact_iff_compactSpace.mp (hB.preimage f.continuous_toFun).isCompact
  exact AbelianProPQuotient.equivOfSurjectiveKernelLe ℓ
    (ContinuousMonoidHom.restrictPreimage f B)
    (ContinuousMonoidHom.restrictPreimage_surjective f (tameProjection_surjective c j η) B)
    (tamePreimageProjection_ker_le_abelianProP_of_isUnit c j ℓ hℓ B hB)

end EtaleFundamentalGroups.Tame
