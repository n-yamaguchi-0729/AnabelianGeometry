module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.TameArithmeticGeometricCharacters

/-!
# Evaluation of geometric tame primary characters

The character comparison evaluates on the original geometric points and
their images in the primary tame arithmetic kernel.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.FiniteEtale
open EtaleCohomology.Classical EtaleFundamentalGroups
open EtaleFundamentalGroups.Cohomology EtaleFundamentalGroups.Tame ProCGroups ProCGroups.Abelian
open TopologicalSpace

namespace AnabelianGeometry.WeightFiltration

section TameFrobenius

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
  [CompactSpace U] [QuasiSeparatedSpace U]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  [ConnectedSpace ↑(pullback (Spec.algebraMap k κ) (j ≫ c))]
  (xi : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k κ) (j ≫ c))

local notation "b" => Spec.algebraMap k κ
local notation "x₀" => xi ≫ pullback.snd b (j ≫ c)
local notation "πt" => tameArithmeticProjection k κ c j x₀

/-- Character evaluation retains the original geometric representative. -/
theorem geometricCharacterEquiv_eval
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : k)) (d : π₁ᵉᵗ(xi))
    (a : rationalEllAdicCohomology p (pullback b (j ≫ c)) 1) :
    let D := (πt).toMonoidHom.ker
    let _moduleD := padicCharacterModule p D
    primaryCharacterEvaluation p (AbelianProPQuotient.mk p D
      (geometricTameArithmeticProjection k κ c j xi d))
        (geometricCharacterEquiv k κ c j xi p hp a) =
      ((rationalEllAdicH1CharacterEquiv xi p a).toMul d).toAdd := by
  intro D _moduleD
  let s := pullbackSymmetry b (j ≫ c)
  let hrev : ConnectedSpace ↑(pullback (j ≫ c) b) :=
    s.hom.homeomorph.connectedSpace_iff.mp inferInstance
  let S := rationalEllAdicH1Iso xi p s
  let z := AbelianProPQuotient.mk p D (geometricTameArithmeticProjection k κ c j xi d)
  let E := tameArithmeticRationalCharacterEquiv k κ c j xi p hp
  have ha : geometricCharacterEquiv k κ c j xi p hp a = E (S.symm a) :=
    geometricCharacterEquiv_apply k κ c j xi p hp a
  have hv := tameArithmeticRationalCharacterEquiv_eval_mk k κ c j xi p hp d (S.symm a)
  have hs (v : rationalEllAdicCohomology p (pullback b (j ≫ c)) 1) :
      S (S.symm v) = v := S.apply_symm_apply v
  exact (congrArg (primaryCharacterEvaluation p z) ha).trans (hv.trans
    (congrArg (fun v => ((rationalEllAdicH1CharacterEquiv xi p v).toMul d).toAdd) (hs a)))

end TameFrobenius

end AnabelianGeometry.WeightFiltration
