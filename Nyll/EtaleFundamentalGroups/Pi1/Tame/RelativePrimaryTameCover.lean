/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.FinitePrimaryCharacterCover
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.FundamentalGroup
public import Nyll.ProCGroups.Topologies.QuotientMaps

/-!
# Actual tame total covers of characters on an original covering subgroup

A primary character on a subgroup of the original tame group produces an actual relative
primary Galois cover. Its literal total cover is tame by original pointed monodromy
composition. This is the relative finite-cover input for the characteristic-primary
open-subgroup argument.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale ProCGroups

namespace EtaleFundamentalGroups.Tame

universe u v

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant

/-- Characters of an original tame covering subgroup are represented by
relative primary covers whose literal total cover is originally tame. -/
theorem exists_relative_primary_cover_with_tame_total
    {K : Type u} [Field K] {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (c : Y ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c]
    (j : X ⟶ Y) [IsOpenImmersion j]
    (H : Subgroup (Aut (tameFiber c j
      (X.genericExtensionMorphism (SeparableClosure X.functionField)))))
    (B : FiniteEtale X) [IsConnected B] [ConnectedSpace B.left]
    (y : Spec (.of (SeparableClosure X.functionField)) ⟶ B.left)
    (hy : y ≫ B.hom = X.genericExtensionMorphism (SeparableClosure X.functionField))
    (e : Aut (fiber y) ≃ₜ* H.comap (tameProjection c j
      (X.genericExtensionMorphism (SeparableClosure X.functionField))).toMonoidHom)
    (he : ∀ b, (e b).val = pointedFundamentalGroupHom B.hom y _ hy b)
    {D : Type v} [Group D] [TopologicalSpace D] [DiscreteTopology D] [Finite D]
    (p : ℕ) (hD : IsPGroup p D) (χ : H →ₜ* D) :
    let η := X.genericExtensionMorphism (SeparableClosure X.functionField)
    let f := tameProjection c j η
    let q := (ContinuousMonoidHom.restrictPreimage f H).comp
      (e : Aut (fiber y) →ₜ* H.comap f.toMonoidHom)
    ∃ (A : FiniteEtale B.left) (_ : IsGalois A) (_ : IsPGroup p (Aut A))
      (x : Spec (.of (SeparableClosure X.functionField)) ⟶ A.left)
      (hx : x ≫ A.hom = y),
      (pointedFundamentalGroupHom A.hom x y hx).toMonoidHom.range =
        (χ.comp q).toMonoidHom.ker ∧
      let _ : IsFiniteEtale A.hom := A.prop
      let _ : IsFiniteEtale B.hom := B.prop
      IsTame c j (FiniteEtale.mk (A.hom ≫ B.hom)) := by
  intro η f q
  let i := pointedFundamentalGroupHom B.hom y η hy
  have hBmono : trivialMonodromy (fiber η) f.toMonoidHom.ker B := by
    let z := (fiberObjEquivHom η B).symm (Over.homMk y hy)
    apply trivialMonodromy_of_normal_le_stabilizer (fiber η) f.toMonoidHom.ker B z
    intro g hg
    rw [← pointedFundamentalGroupHom_range_eq_stabilizer B y η hy]
    have hgH : g ∈ H.comap f.toMonoidHom := by
      change f g ∈ H
      have hg' : f g = 1 := hg
      rw [hg']
      exact H.one_mem
    obtain ⟨b, hb⟩ := e.surjective ⟨g, hgH⟩
    exact ⟨b, (he b).symm.trans (congrArg Subtype.val hb)⟩
  obtain ⟨A, hA, hP, x, hx, hrange⟩ :=
    exists_primary_cover_of_finite_character y p hD (χ.comp q)
  have : IsGalois A := hA
  have : ConnectedSpace A.left := connectedSpace_left_of_isConnected A
  have hrel : trivialMonodromy (fiber y) (f.toMonoidHom.ker.comap i.toMonoidHom) A := by
    let a := (fiberObjEquivHom y A).symm (Over.homMk x hx)
    apply trivialMonodromy_of_normal_le_stabilizer (fiber y)
      (f.toMonoidHom.ker.comap i.toMonoidHom) A a
    rw [← pointedFundamentalGroupHom_range_eq_stabilizer A x y hx, hrange]
    intro b hb
    have hbq : q b = 1 := by
      apply Subtype.ext
      change f (e b).val = 1
      rw [he]
      exact hb
    change χ (q b) = 1
    rw [hbq, map_one]
  refine ⟨A, hA, hP, x, hx, hrange, ?_⟩
  intro instA instB
  change trivialMonodromy (fiber η)
    (boundaryWildKernel K X.functionField (SeparableClosure X.functionField)
      c j (X.fromSpecStalk (genericPoint X))) (FiniteEtale.mk (A.hom ≫ B.hom))
  rw [← tameProjection_ker c j]
  exact trivialMonodromy_total_of_relative B A x y η hx hy
    f.toMonoidHom.ker hBmono hrel

end EtaleFundamentalGroups.Tame
