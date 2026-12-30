/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Tame.FiniteTame
public import Nyll.EtaleFundamentalGroups.GaloisCategories.NormalDomination

/-!
# Original tame Galois domination

The normal core of the original fiber stabilizer retains the original boundary-wild kernel.
Its pointed Galois realization is therefore an actual tame Galois cover mapping to the
specified connected tame cover.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups.Tame

universe u

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

/-- Every original connected tame cover is dominated by an original Galois
finite etale cover that is tame for the same compactification. -/
theorem exists_tame_galois_domination
    {k : Type u} [Field k] {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j]
    (W : FiniteEtale U) [IsConnected W] (hW : IsTame c j W) :
    ∃ (D : FiniteEtale U) (_ : IsGalois D) (_ : IsTame c j D), Nonempty (D ⟶ W) := by
  let Ω := SeparableClosure U.functionField
  let η : Spec (.of Ω) ⟶ U := U.genericExtensionMorphism Ω
  let F : FiniteEtale U ⥤ FintypeCat := fiber (X := U) η
  let N : Subgroup (Aut F) :=
    boundaryWildKernel k U.functionField Ω c j (U.fromSpecStalk (genericPoint U))
  let : N.Normal := boundaryWildKernel_normal k U.functionField Ω c j
    (U.fromSpecStalk (genericPoint U))
  let x : F.obj W := Classical.choice inferInstance
  have hNW : N ≤ MulAction.stabilizer (Aut F) x := by
    intro g hg
    exact (trivialMonodromy_iff F N W).mp hW g hg x
  obtain ⟨D, hD, y, f, _, hND, _⟩ :=
    exists_pointed_galois_domination_preserving_normal F W x N hNW
  have : IsGalois D := hD
  have htameD : IsTame c j D := by
    apply (trivialMonodromy_iff F N D).mpr
    intro g hg z
    change g ∈ MulAction.stabilizer (Aut F) z
    rw [← stabilizer_eq_of_isGalois F D y z]
    exact hND hg
  exact ⟨D, hD, htameD, ⟨f⟩⟩

end EtaleFundamentalGroups.Tame
