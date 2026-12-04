/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackEquivalence
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.EmptyBoundaryTameComparison
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection

/-! # Actual proper residue kernel coordinates in every characteristic -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups.Tame
open ProCGroups

namespace AnabelianGeometry.WeightFiltration

universe u

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

/-- The geometric group of the completed closed proper fibre is the
arithmetic kernel of the original proper residue curve, with the actual
pointed projection on representatives. -/
theorem exists_properResidueTameKernelCoordinates
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ]
    [IsSepClosed κ]
    {B V : Scheme.{u}} [IsIntegral B] [CompactSpace B] [QuasiSeparatedSpace B]
    [ConnectedSpace V]
    (c : B ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] :
    let f := (𝟙 B) ≫ c
    let β := Spec.algebraMap k κ
    let W := pullback β f
    let v := pullback.snd β f
    ∀ [ConnectedSpace W] (J : V ≅ W) {Λ : Type u} [Field Λ] [IsSepClosed Λ]
      (y : Spec (.of Λ) ⟶ V),
    let w := y ≫ J.hom
    let π := tameArithmeticProjection k κ c (𝟙 B) (w ≫ v)
    let g := (tameProjection c (𝟙 B) (w ≫ v)).comp
      ((fundamentalGroupHom v w).comp (fundamentalGroupHom J.hom y))
    ∃ d : π₁ᵉᵗ(y) ≃ₜ* π.ker, ∀ x, (d x).val = g x := by
  intro f β W v hW J Λ hΛ hSep y w π g
  let F := MorphismProperty.Over.pullbackIso (@IsFiniteEtale : MorphismProperty Scheme.{u}) ⊤ J.symm
  let : (FiniteEtale.pullback J.hom).IsEquivalence := F.isEquivalence_functor
  let a := fundamentalGroupEquivOfPullbackEquivalence J.hom y
  let b := geometricFundamentalGroupKernelEquiv k κ B f w
  let p := arithmeticFundamentalGroupHom k κ f (w ≫ v)
  let t := tameProjectionEquivOfSurjectiveOpen c (𝟙 B)
    (fun x => ⟨x, rfl⟩) (w ≫ v)
  have ht (z : π₁ᵉᵗ(w ≫ v)) : π (t z) = p z :=
    tameArithmeticProjection_apply_projection k κ c (𝟙 B) (w ≫ v) z
  let e := kernelContinuousMulEquiv t p.toMonoidHom π.toMonoidHom ht
  exact ⟨a.trans (b.trans e), fun _ => rfl⟩

end AnabelianGeometry.WeightFiltration
