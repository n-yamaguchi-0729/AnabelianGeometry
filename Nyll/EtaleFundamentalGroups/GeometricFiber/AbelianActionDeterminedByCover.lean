/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCover
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianActionTransport
public import Mathlib.GroupTheory.Index

/-! # Agreement of geometric abelian actions on a finite étale cover -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

/-- Two maps into a torsion-free abelian group agree if their
values agree on the actual group of a finite étale cover at its lifted point. -/
theorem abelianHom_eq_of_agreeOn_liftedCover
    {X : Scheme} [ConnectedSpace X] (C : FiniteEtale X)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ C.left)
    {A : Type*} [CommGroup A] [TopologicalSpace A] [IsMulTorsionFree A] :
    let x := y ≫ C.hom
    ∀ (f g : TopologicalAbelianization (π₁ᵉᵗ(x)) →ₜ* A),
      (∀ w : π₁ᵉᵗ(y),
        f (TopologicalAbelianization.mk _ (fundamentalGroupHom C.hom y w)) =
          g (TopologicalAbelianization.mk _ (fundamentalGroupHom C.hom y w))) →
      f = g := by
  intro x f g h
  let H : OpenSubgroup (π₁ᵉᵗ(x)) :=
    ⟨MulAction.stabilizer (π₁ᵉᵗ(x)) (liftedFiberPoint C y),
      stabilizer_isOpen (π₁ᵉᵗ(x)) (liftedFiberPoint C y)⟩
  let e := fundamentalGroupEquivStabilizerOfLift C y
  let : Finite (π₁ᵉᵗ(x) ⧸ H.toSubgroup) := Finite.of_equiv _
    (MulAction.orbitEquivQuotientStabilizer (π₁ᵉᵗ(x)) (liftedFiberPoint C y))
  have hIndex := Subgroup.index_ne_zero_of_finite (H := H.toSubgroup)
  apply TopologicalAbelianization.hom_ext
  intro w
  obtain ⟨n, hn, _, hw⟩ := H.toSubgroup.exists_pow_mem_of_index_ne_zero hIndex w
  obtain ⟨v, hv⟩ := e.surjective ⟨w ^ n, hw⟩
  have hv' : fundamentalGroupHom C.hom y v = w ^ n :=
    (fundamentalGroupEquivStabilizerOfLift_coe C y v).symm.trans (congrArg Subtype.val hv)
  have ht : f (TopologicalAbelianization.mk _ w) ^ n =
      g (TopologicalAbelianization.mk _ w) ^ n := by
    simpa only [hv', map_pow] using h v
  exact eq_of_pow_eq_pow_of_commute hn.ne' (Commute.all _ _) ht

end AlgebraicGeometry.FiniteEtale
