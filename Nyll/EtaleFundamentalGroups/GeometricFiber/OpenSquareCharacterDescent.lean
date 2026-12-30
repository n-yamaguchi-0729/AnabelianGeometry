/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.ExtendedQuotientKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverImage
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-!
# Character descent along the original finite etale compactification square

An open square with the exact original boundary is a pullback. If its compactified map is
finite etale, the original pointed covering subgroup contains the kernel of the
compactification map on fundamental groups. This gives continuous descent of every character
represented by that original cover. No replacement field or arbitrary quotient is involved.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups

universe u v

/-- The actual boundary equality identifies the original open square with
the finite etale pullback, including its original structural map. -/
def openSquareFiniteEtalePullbackIso
    {X U Y : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (W : FiniteEtale U) (d : Y ⟶ X) [IsFiniteEtale d]
    (k : W.left ⟶ Y) [IsOpenImmersion k]
    (hsquare : k ≫ d = W.hom ≫ j)
    (hb : ∀ y : Y, y ∉ Set.range k ↔ d y ∉ Set.range j) :
    (FiniteEtale.pullback j).obj (FiniteEtale.mk d) ≅ W := by
  classical
  have hrange : d ⁻¹ᵁ j.opensRange = k.opensRange := by
    ext y
    exact not_iff_not.mp (hb y).symm
  let h := (IsOpenImmersion.isPullback W.hom k j d hsquare hrange).flip
  let e : W ≅ (FiniteEtale.pullback j).obj (FiniteEtale.mk d) :=
    MorphismProperty.Over.isoMk h.isoPullback h.isoPullback_hom_snd
  exact e.symm

/-- An original character whose pointed cover extends by the actual etale
open square kills the literal compactification kernel. -/
theorem character_kernel_contains_compactification_kernel_of_etale_square
    {X U Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace U]
    (j : U ⟶ X) [IsOpenImmersion j]
    (W : FiniteEtale U) [IsGalois W]
    (d : Y ⟶ X) [IsFiniteEtale d]
    (k : W.left ⟶ Y) [IsOpenImmersion k]
    (hsquare : k ≫ d = W.hom ≫ j)
    (hb : ∀ y : Y, y ∉ Set.range k ↔ d y ∉ Set.range j)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (η : Spec (.of Ω) ⟶ U) (x : Spec (.of Ω) ⟶ W.left)
    (hx : x ≫ W.hom = η)
    {B : Type v} [Group B] [TopologicalSpace B] (χ : π₁ᵉᵗ(η) →ₜ* B)
    (hχ : (pointedFundamentalGroupHom W.hom x η hx).toMonoidHom.range =
      χ.toMonoidHom.ker) :
    (fundamentalGroupHom j η).toMonoidHom.ker ≤ χ.toMonoidHom.ker := by
  let z := (fiberObjEquivHom η W).symm (Over.homMk x hx)
  rw [← hχ, pointedFundamentalGroupHom_range_eq_stabilizer W x η hx]
  intro a ha
  exact autHomOfCompIso_kernel_fixed_of_obj_iso
    (FiniteEtale.pullback j) (pullbackFiberIso j η) (FiniteEtale.mk d) W
    (openSquareFiniteEtalePullbackIso j W d k hsquare hb) a ha z

/-- Descent is continuous for the same actual compactification map. -/
theorem exists_character_descent_of_compactification_kernel
    {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    [IsIntegral U] (j : U ⟶ X) [IsOpenImmersion j]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (η : Spec (.of Ω) ⟶ U)
    {B : Type v} [Group B] [TopologicalSpace B] (χ : π₁ᵉᵗ(η) →ₜ* B)
    (hker : (fundamentalGroupHom j η).toMonoidHom.ker ≤ χ.toMonoidHom.ker) :
    ∃ ψ : π₁ᵉᵗ(η ≫ j) →ₜ* B, ψ.comp (fundamentalGroupHom j η) = χ := by
  let f := fundamentalGroupHom j η
  have hf : Function.Surjective f := fundamentalGroupHom_surjective_of_isOpenImmersion j η
  let ψ : π₁ᵉᵗ(η ≫ j) →* B :=
    f.toMonoidHom.liftOfSurjective hf ⟨χ.toMonoidHom, hker⟩
  have hψ : ψ.comp f.toMonoidHom = χ.toMonoidHom := by
    apply MonoidHom.ext
    intro a
    exact MonoidHom.liftOfRightInverse_comp_apply
      (f := f.toMonoidHom) (f_inv := Function.surjInv hf)
      (Function.rightInverse_surjInv hf) ⟨χ.toMonoidHom, hker⟩ a
  have hcont : Continuous ψ := by
    apply (Topology.IsQuotientMap.of_surjective_continuous
      hf f.continuous_toFun).continuous_iff.mpr
    convert χ.continuous_toFun using 1
    funext a
    exact DFunLike.congr_fun hψ a
  refine ⟨⟨ψ, hcont⟩, ?_⟩
  apply ContinuousMonoidHom.ext
  intro a
  exact DFunLike.congr_fun hψ a

end EtaleFundamentalGroups
