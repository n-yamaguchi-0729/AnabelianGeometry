/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativeMonodromyComposition
public import Nyll.EtaleFundamentalGroups.Tame.FundamentalGroup
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalFundamentalGroup
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Mathlib.GroupTheory.PGroup

/-!
# The original finite cover of an actual primary tame character

The literal character kernel determines an actual connected Galois finite etale cover. It is
tame for the original compactification and its actual deck group is primary. The original
pointed covering map has exactly that kernel as image. This is the finite-cover input for
characteristic-primary descent to the proper compactification.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory ProCGroups

namespace EtaleFundamentalGroups.Tame

universe u v

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

/-- Every finite primary character of the actual tame group is represented
by its original tame Galois cover, with its literal pointed kernel and primary deck group. -/
theorem exists_tame_primary_cover_of_character
    {k : Type u} [Field k] {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j]
    {B : Type v} [Group B] [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    (p : ℕ) (hB : IsPGroup p B)
    (χ : π₁ᵗ(c, j, U.genericExtensionMorphism (SeparableClosure U.functionField)) →ₜ* B) :
    let η := U.genericExtensionMorphism (SeparableClosure U.functionField)
    ∃ (W : FiniteEtale U) (_ : IsGalois W) (_ : IsTame c j W)
      (_ : IsPGroup p (Aut W)) (x : Spec (.of (SeparableClosure U.functionField)) ⟶ W.left)
      (hx : x ≫ W.hom = η),
      (pointedFundamentalGroupHom W.hom x η hx).toMonoidHom.range =
        (χ.comp (tameProjection c j η)).toMonoidHom.ker := by
  intro η
  let f := tameProjection c j η
  let φ := χ.comp f
  let N := ProCGroups.ProC.OpenNormalSubgroup.ker φ
  obtain ⟨W, hW, x, hx, e, hcard, he⟩ :=
    exists_galoisCover_lift_fundamentalGroup_equiv_openNormal_compatible η N
  have : IsGalois W := hW
  let i := pointedFundamentalGroupHom W.hom x η hx
  have hei : ∀ a, (e a).val = i a := fun a =>
    (he a).trans (pointedFundamentalGroupHom_apply W.hom x η hx a).symm
  have hrange : i.toMonoidHom.range = φ.toMonoidHom.ker := by
    ext g
    constructor
    · rintro ⟨a, rfl⟩
      change i a ∈ φ.toMonoidHom.ker
      have hmem : (e a).val ∈ φ.toMonoidHom.ker := (e a).property
      exact (hei a) ▸ hmem
    · intro hg
      obtain ⟨a, ha⟩ := e.surjective (⟨g, hg⟩ : N)
      exact ⟨a, (hei a).symm.trans (congrArg Subtype.val ha)⟩
  let F : FiniteEtale U ⥤ FintypeCat := fiber (X := U) η
  let z := (fiberObjEquivHom η W).symm (Over.homMk x hx)
  have hdiv : Nat.card (Aut W) ∣ Nat.card B := by
    rw [Nat.card_congr (evaluationEquivOfIsGalois F W z), hcard]
    change φ.toMonoidHom.ker.index ∣ Nat.card B
    rw [Subgroup.index_ker]
    exact φ.toMonoidHom.range.card_subgroup_dvd_card
  obtain ⟨n, hn⟩ := hB.exists_card_dvd_pow
  have hP : IsPGroup p (Aut W) := IsPGroup.of_card_dvd_pow (hdiv.trans hn)
  have hmono : trivialMonodromy F f.toMonoidHom.ker W := by
    apply trivialMonodromy_of_normal_le_stabilizer F f.toMonoidHom.ker W z
    rw [← pointedFundamentalGroupHom_range_eq_stabilizer W x η hx, hrange]
    intro g hg
    have hg' : f g = 1 := hg
    change χ (f g) = 1
    rw [hg']
    exact χ.map_one
  have htame : IsTame c j W := by
    change trivialMonodromy (fiber η)
      (boundaryWildKernel k U.functionField (SeparableClosure U.functionField)
        c j (U.fromSpecStalk (genericPoint U))) W
    rw [← tameProjection_ker c j]
    exact hmono
  exact ⟨W, hW, htame, hP, x, hx, hrange⟩

end EtaleFundamentalGroups.Tame
