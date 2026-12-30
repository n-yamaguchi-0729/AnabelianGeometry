/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianActionDeterminedByCover
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.GeometricAbelianProjectionSquare

/-! # Full abelian agreement after descent through finite étale covers -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- With torsion-free target, equality on representatives of a finite étale
cover at a chosen path implies equality on the entire geometric abelianization. -/
theorem abelianHom_eq_of_agreeOn_liftedCoverPath
    {X : Scheme} [ConnectedSpace X] (C : FiniteEtale X)
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ C.left) (x : Spec (.of Λ) ⟶ X)
    (t : fiber (y ≫ C.hom) ≅ fiber x)
    {A : Type*} [CommGroup A] [TopologicalSpace A] [IsMulTorsionFree A]
    (f g : TopologicalAbelianization π₁ᵉᵗ(x) →ₜ* A)
    (h : f.comp (geometricAbelianMap y x C.hom t) =
      g.comp (geometricAbelianMap y x C.hom t)) : f = g := by
  let b := TopologicalAbelianization.congr (continuousConjAut t)
  let b₀ := ContinuousMonoidHom.ofClass b
  have heq : f.comp b₀ = g.comp b₀ := by
    apply abelianHom_eq_of_agreeOn_liftedCover C y
    intro u
    exact DFunLike.congr_fun h (TopologicalAbelianization.mk π₁ᵉᵗ(y) u)
  apply DFunLike.ext
  intro z
  obtain ⟨v, rfl⟩ := b.surjective z
  exact DFunLike.congr_fun heq v

/-- A commuting square on geometric abelianizations along the original
finite covers identifies the complete action of the descended isomorphism. -/
theorem geometricAbelianMap_eq_of_descendedCoverSquare
    {X Y : Scheme} [ConnectedSpace X]
    (A : FiniteEtale X) (B : FiniteEtale Y)
    {Ω Λ Ξ Θ : Type} [Field Ω] [Field Λ] [Field Ξ] [Field Θ] [IsSepClosed Ξ]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)
    (z : Spec (.of Ξ) ⟶ A.left) (w : Spec (.of Θ) ⟶ B.left)
    [IsMulTorsionFree (TopologicalAbelianization π₁ᵉᵗ(y))]
    (I : A.left ≅ B.left) (J : X ≅ Y) (hJ : A.hom ≫ J.hom = I.hom ≫ B.hom)
    (s : fiber (z ≫ A.hom) ≅ fiber x) (t : fiber (w ≫ B.hom) ≅ fiber y)
    (u : fiber (z ≫ I.hom) ≅ fiber w) (v : fiber (x ≫ J.hom) ≅ fiber y)
    (F : TopologicalAbelianization π₁ᵉᵗ(x) →ₜ* TopologicalAbelianization π₁ᵉᵗ(y))
    (h : (geometricAbelianMap w y B.hom t).comp (geometricAbelianMap z w I.hom u) =
      F.comp (geometricAbelianMap z x A.hom s)) :
    geometricAbelianMap x y J.hom v = F := by
  apply abelianHom_eq_of_agreeOn_liftedCoverPath A z x s
  refine Eq.trans (DFunLike.ext _ _ fun c => ?_) h
  exact (geometricAbelianMap_commuting_square A.hom B.hom I.hom J.hom hJ
    z w x y s t u v c).symm

end AnabelianGeometry.ArithmeticIsomorphisms
