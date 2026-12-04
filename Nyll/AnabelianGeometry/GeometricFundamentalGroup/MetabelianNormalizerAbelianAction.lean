/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.GeometricProPAbelianGaloisAction

/-! # The arithmetic normalizer preserves the actual abelian inertia image -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.GeometricFundamentalGroup

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance compactNormalizerGaloisKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    (X : Scheme) [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k))
    [ConnectedSpace (Limits.pullback (specMap k κ) f : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ Limits.pullback (specMap k κ) f) (p : ℕ) [Fact p.Prime]

/-- An arithmetic element normalizing the image of a geometric subgroup
preserves its image in the actual geometric pro-p abelianization. -/
theorem geometricProPAbelianGaloisAction_map_eq_of_normalizes
    (I : Subgroup (MaxSolvQuot (Aut (fiber xi) ⧸
      proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber xi))) 2)) :
    let q := arithmeticFundamentalGroupHom k κ f
      (xi ≫ Limits.pullback.snd (specMap k κ) f)
    let r := arithmeticProPMetabelianProjection p q
    let E := geometricProPMetabelianKernelEquiv k κ X f xi p
    let inc := r.toMonoidHom.ker.subtype.comp E.toMonoidHom
    let J := I.map inc
    ∀ (γ : ArithmeticProPMetabelianQuotient p q)
      (_hγ : γ ∈ Subgroup.normalizer (J : Set (ArithmeticProPMetabelianQuotient p q))),
    let B := I.map (metabelianAbelianProjection _).toMonoidHom
    B.map (geometricProPAbelianGaloisAction k κ X f xi p (r γ)).toMonoidHom = B := by
  intro q r E inc J γ hγ B
  let c := geometricProPMetabelianConjugation k κ X f xi p γ
  let a := (MulAut.conj γ).toMonoidHom
  have hinc : inc.comp c.toMonoidHom = a.comp inc := by
    apply MonoidHom.ext
    intro z
    exact geometricProPMetabelianConjugation_apply k κ X f xi p γ z
  have hconj : J.map a = J := Subgroup.mem_normalizer_iff_map_conj_eq.mp hγ
  have hI : I.map c.toMonoidHom = I := by
    apply Subgroup.map_injective (f := inc)
      (Subtype.val_injective.comp E.injective)
    calc
      (I.map c.toMonoidHom).map inc = I.map (inc.comp c.toMonoidHom) :=
        Subgroup.map_map I inc c.toMonoidHom
      _ = I.map (a.comp inc) := congrArg (fun m => I.map m) hinc
      _ = J.map a := (Subgroup.map_map I a inc).symm
      _ = I.map inc := hconj
  let m := (metabelianAbelianProjection (Aut (fiber xi) ⧸
    proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber xi)))).toMonoidHom
  let ρ := (geometricProPAbelianGaloisAction k κ X f xi p (r γ)).toMonoidHom
  have hρ : ρ.comp m = m.comp c.toMonoidHom :=
    MonoidHom.ext (geometricProPAbelianGaloisAction_projection k κ X f xi p γ)
  calc
    B.map ρ = I.map (ρ.comp m) := Subgroup.map_map I ρ m
    _ = I.map (m.comp c.toMonoidHom) := congrArg (fun t => I.map t) hρ
    _ = (I.map c.toMonoidHom).map m := (Subgroup.map_map I m c.toMonoidHom).symm
    _ = B := congrArg (fun t => t.map m) hI

end AnabelianGeometry.GeometricFundamentalGroup
