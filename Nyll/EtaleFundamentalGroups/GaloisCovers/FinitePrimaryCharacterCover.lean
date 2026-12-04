/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativeMonodromyComposition
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalFundamentalGroup
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Mathlib.GroupTheory.PGroup

/-!
# The actual primary Galois cover representing a finite character

This variant applies to every original geometric point of every connected scheme, including
a nonnormal intermediate cover in the tame tower. The original pointed covering subgroup is
exactly the character kernel.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale ProCGroups

namespace EtaleFundamentalGroups

universe u v

/-- A finite primary character is represented by its actual pointed Galois
cover, with its exact kernel and a primary actual deck group. -/
theorem exists_primary_cover_of_finite_character
    {X : Scheme.{u}} [ConnectedSpace X]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (η : Spec (.of Ω) ⟶ X)
    {B : Type v} [Group B] [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    (p : ℕ) (hB : IsPGroup p B) (χ : π₁ᵉᵗ(η) →ₜ* B) :
    ∃ (W : FiniteEtale X) (_ : IsGalois W) (_ : IsPGroup p (Aut W))
      (x : Spec (.of Ω) ⟶ W.left) (hx : x ≫ W.hom = η),
      (pointedFundamentalGroupHom W.hom x η hx).toMonoidHom.range =
        χ.toMonoidHom.ker := by
  let N := ProCGroups.ProC.OpenNormalSubgroup.ker χ
  obtain ⟨W, hW, x, hx, e, hcard, he⟩ :=
    exists_galoisCover_lift_fundamentalGroup_equiv_openNormal_compatible η N
  have : IsGalois W := hW
  let i := pointedFundamentalGroupHom W.hom x η hx
  have hei : ∀ a, (e a).val = i a := fun a =>
    (he a).trans (pointedFundamentalGroupHom_apply W.hom x η hx a).symm
  have hrange : i.toMonoidHom.range = χ.toMonoidHom.ker := by
    ext g
    constructor
    · rintro ⟨a, rfl⟩
      change i a ∈ χ.toMonoidHom.ker
      have hmem : (e a).val ∈ χ.toMonoidHom.ker := (e a).property
      exact (hei a) ▸ hmem
    · intro hg
      obtain ⟨a, ha⟩ := e.surjective (⟨g, hg⟩ : N)
      exact ⟨a, (hei a).symm.trans (congrArg Subtype.val ha)⟩
  let z := (fiberObjEquivHom η W).symm (Over.homMk x hx)
  have hdiv : Nat.card (Aut W) ∣ Nat.card B := by
    rw [Nat.card_congr (evaluationEquivOfIsGalois (fiber η) W z), hcard]
    change χ.toMonoidHom.ker.index ∣ Nat.card B
    rw [Subgroup.index_ker]
    exact χ.toMonoidHom.range.card_subgroup_dvd_card
  obtain ⟨n, hn⟩ := hB.exists_card_dvd_pow
  exact ⟨W, hW, IsPGroup.of_card_dvd_pow (hdiv.trans hn), x, hx, hrange⟩

end EtaleFundamentalGroups
