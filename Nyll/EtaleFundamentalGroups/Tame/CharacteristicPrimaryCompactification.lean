/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Tame.TamePrimaryCharacterDescent
public import Nyll.ProCGroups.Abelian.MaximalAbelianProP
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-! # The characteristic-primary abelian quotient of a tame curve -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace EtaleFundamentalGroups.Tame

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  (M : CurveModel K F) {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
  (p : ℕ) [Fact p.Prime] [CharP K p]

/-- In characteristic p, the actual compactification projection gives a
bijection on maximal abelian pro-p quotients. Every finite p-group
character of the tame group factors through this same projection. -/
theorem tameCompactification_abelianProP_bijective [IsNormalIntegral M.C] :
    Function.Bijective (AbelianProPQuotient.map p (tameCompactificationProjection M.toBase j)) := by
  let x := X.genericExtensionMorphism (SeparableClosure X.functionField)
  let G := π₁ᵗ(M.toBase, j, x)
  let H := π₁ᵉᵗ(x ≫ j)
  let f : G →ₜ* H := tameCompactificationProjection M.toBase j
  let g := AbelianProPQuotient.map p f
  have : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  have hf : Function.Surjective f := tameCompactificationProjection_surjective M.toBase j
  change Function.Bijective g
  constructor
  · apply (injective_iff_map_eq_one g).mpr
    intro a ha
    by_contra hne
    let A := AbelianProPQuotient p G
    have hA := AbelianProPQuotient.hasOpenNormalBasisInClass p G
    obtain ⟨U, hU⟩ := hA.exists_openNormalSubgroupInClass_not_mem hne
    let B := A ⧸ (U.val : Subgroup A)
    let : CommGroup B := inferInstanceAs (CommGroup (A ⧸ (U.val : Subgroup A)))
    let : Finite B := U.property.1
    let q : A →ₜ* B := U.val.quotientProj
    let χ := q.comp (AbelianProPQuotient.mk p G)
    obtain ⟨ψ, hψ⟩ := exists_primary_tame_character_descent M j p U.property.2 χ
    have hBp : (FiniteGroupClass.pGroup p).pred B := U.property
    have hB : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) B :=
      HasOpenNormalBasisInClass.of_finite_discrete
        (FiniteGroupClass.pGroup_formation p).quotientClosed hBp
    let ψ' : AbelianProPQuotient p H →ₜ* B := AbelianProPQuotient.lift p ψ hB
    obtain ⟨u, rfl⟩ := AbelianProPQuotient.surjective_mk p G a
    have he : ψ' (g (AbelianProPQuotient.mk p G u)) =
        q (AbelianProPQuotient.mk p G u) := by
      change ψ' (AbelianProPQuotient.mk p H (f u)) = χ u
      exact DFunLike.congr_fun hψ u
    rw [ha, map_one] at he
    exact hU ((OpenNormalSubgroup.mem_ker_quotientProj (U := U.val)).mp he.symm)
  · intro a
    obtain ⟨v, rfl⟩ := AbelianProPQuotient.surjective_mk p H a
    obtain ⟨u, rfl⟩ := hf v
    exact ⟨AbelianProPQuotient.mk p G u, AbelianProPQuotient.map_apply_mk p f u⟩

/-- The characteristic-primary comparison is the continuous isomorphism
induced by the original open immersion into the compactification. -/
noncomputable def tameCharacteristicPrimaryCompactificationEquiv [IsNormalIntegral M.C] :
    AbelianProPQuotient p (π₁ᵗ(M.toBase, j,
      X.genericExtensionMorphism (SeparableClosure X.functionField))) ≃ₜ*
    AbelianProPQuotient p
      (π₁ᵉᵗ(X.genericExtensionMorphism (SeparableClosure X.functionField) ≫ j)) :=
  let f := AbelianProPQuotient.map p (tameCompactificationProjection M.toBase j)
  ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous
    (tameCompactification_abelianProP_bijective M j p)

@[simp] theorem tameCharacteristicPrimaryCompactificationEquiv_apply_mk [IsNormalIntegral M.C]
    (u : π₁ᵗ(M.toBase, j, X.genericExtensionMorphism (SeparableClosure X.functionField))) :
    tameCharacteristicPrimaryCompactificationEquiv M j p (AbelianProPQuotient.mk p _ u) =
      AbelianProPQuotient.mk p _ (tameCompactificationProjection M.toBase j u) := rfl

end EtaleFundamentalGroups.Tame
