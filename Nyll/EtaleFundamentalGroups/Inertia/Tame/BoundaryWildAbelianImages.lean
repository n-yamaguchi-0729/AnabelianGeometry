/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildRayComparison
public import Nyll.ProCGroups.Abelian.FirstQuotientRamification
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayArtinRamification
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion

/-!
# Native boundary-wild images in the original fundamental-group abelianization

The actual generic map and its induced abelian map carry the same native
wild inertia elements to the same original representatives. Consequently,
the original wild image at a closed point is the actual depth-one Artin
image transported through the original abelian generic map.

The image of the original closed normal boundary-wild kernel is exactly
the closure of these actual abelian images. Its description is indexed by
actual boundary places and requires no matching of all auxiliary
normalization primes between two curves.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve SchemeTheory LocalClassFieldTheory TopologicalSpace

namespace EtaleFundamentalGroups.Tame

attribute [local instance] AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

section NativeGenerators

variable (k F Ω : Type u) [Field k] [Field F] [Field Ω]
  [Algebra F Ω] [IsSepClosure F Ω] [IsSepClosed Ω]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]
  (p : Spec (.of F) ⟶ U) [IsDominant p] [IsPreimmersion p]

local notation "Π" => π₁ᵉᵗ(ξ F Ω ≫ p)
local notation "Ab" => ProCGroups.Abelian.TopologicalAbelianization.mk

/-- The image of the actual closed normal boundary-wild kernel in the
original abelian fundamental group is the closed span of its original
pointwise wild images. Compactness supplies closedness of the image. -/
theorem boundaryWildKernel_abelian_generators :
    (boundaryWildKernel k F Ω c j p).map (Ab Π) =
      (⨆ (x : X) (hx : IsClosed ({x} : Set X)) (_ : x ∉ Set.range j),
        (normalizationWildImageAt k F Ω c j p x hx).map (Ab Π)).topologicalClosure := by
  have hspan :
      Subgroup.normalClosure
        (Ab Π '' boundaryWildGenerators k F Ω c j p) =
      ⨆ (x : X) (hx : IsClosed ({x} : Set X)) (_ : x ∉ Set.range j),
        (normalizationWildImageAt k F Ω c j p x hx).map (Ab Π) := by
    apply le_antisymm
    · apply Subgroup.normalClosure_le_normal
      rintro a ⟨γ, ⟨x, hx, hboundary, hγ⟩, rfl⟩
      have hle : (normalizationWildImageAt k F Ω c j p x hx).map (Ab Π) ≤
          ⨆ (y : X) (hy : IsClosed ({y} : Set X)) (_ : y ∉ Set.range j),
            (normalizationWildImageAt k F Ω c j p y hy).map (Ab Π) :=
        le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le hboundary le_rfl))
      exact hle ⟨γ, hγ, rfl⟩
    · apply iSup_le
      intro x
      apply iSup_le
      intro hx
      apply iSup_le
      intro hboundary
      rintro a ⟨γ, hγ, rfl⟩
      exact Subgroup.subset_normalClosure ⟨γ, ⟨x, hx, hboundary, hγ⟩, rfl⟩
  rw [boundaryWildKernel,
    ProCGroups.Abelian.map_closedNormalClosure_of_surjective
      (ProCGroups.Abelian.TopologicalAbelianization.mkₜ Π)
      (ProCGroups.Abelian.TopologicalAbelianization.surjective_mk Π)]
  exact congrArg Subgroup.topologicalClosure hspan

end NativeGenerators

section SuppliedSource

variable {k F : Type u} [Field k] [Finite k] [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F] [HasPrincipalDivisors k F]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]
  (p : Spec (.of F) ⟶ U) [IsDominant p] [IsPreimmersion p]
  (hp : (p ≫ j) ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k F)))

local notation "Ω" => SeparableClosure F
local notation "Π" => π₁ᵉᵗ(ξ F (SeparableClosure F) ≫ p)
local notation "Ab" => ProCGroups.Abelian.TopologicalAbelianization.mk

/-- The original pointwise wild image, after original fundamental-group
abelianization, is the actual local principal-unit image carried through
the actual induced generic abelian map. -/
theorem normalizationWildImageAt_abelian_localUnits (x : closedPoints X) :
    (normalizationWildImageAt k F Ω c j p x.val
      (mem_closedPoints_iff.mp x.property)).map (Ab Π) =
      (FunctionField.RayClass.placeArtinUnitImage
        (Inertia.closedPointSourcePlace c (p ≫ j) hp x) 1).map
          (ProCGroups.Abelian.TopologicalAbelianization.map
            (fieldSourceAbsoluteGaloisHom F Ω p)).toMonoidHom := by
  rw [← absoluteNormalizationWildImageAt_map k F Ω c j p x.val
    (mem_closedPoints_iff.mp x.property)]
  calc
    ((absoluteNormalizationWildImageAt k F Ω c j p x.val
      (mem_closedPoints_iff.mp x.property)).map
        (fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom).map (Ab Π) =
      ((absoluteNormalizationWildImageAt k F Ω c j p x.val
        (mem_closedPoints_iff.mp x.property)).map (Ab (Gal(SeparableClosure F/F)))).map
          (ProCGroups.Abelian.TopologicalAbelianization.map
            (fieldSourceAbsoluteGaloisHom F Ω p)).toMonoidHom := by
      simp only [Subgroup.map_map, ProCGroups.Abelian.TopologicalAbelianization.map_comp_mk]
    _ = (FunctionField.RayClass.placeArtinUnitImage
        (Inertia.closedPointSourcePlace c (p ≫ j) hp x) 1).map
          (ProCGroups.Abelian.TopologicalAbelianization.map
            (fieldSourceAbsoluteGaloisHom F Ω p)).toMonoidHom := by
      rw [absoluteNormalizationWildImageAt_map_localUnits c j p hp x]

end SuppliedSource

section GenericOpen

variable {k F : Type u} [Field k] [Finite k] [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F] [HasPrincipalDivisors k F]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]
  (p : Spec (.of F) ⟶ U) [IsDominant p] [IsPreimmersion p]
  (hp : p ≫ (j ≫ c) = Spec.map (CommRingCat.ofHom (algebraMap k F)))

local notation "Ω" => SeparableClosure F
local notation "Π" => π₁ᵉᵗ(ξ F Ω ≫ p)
local notation "Ab" => ProCGroups.Abelian.TopologicalAbelianization.mk

/-- The abelian boundary-wild kernel for an actual generic field source
is the closed span of the corresponding native principal-unit images. -/
theorem genericBoundaryWildKernel_abelian_localUnits :
    (boundaryWildKernel k F Ω c j p).map (Ab Π) =
      (⨆ (x : closedPoints X) (_ : x.val ∉ Set.range j),
        (FunctionField.RayClass.placeArtinUnitImage
          (Inertia.genericSourcePlaceEquiv c j p hp x) 1).map
            (ProCGroups.Abelian.TopologicalAbelianization.map
              (fieldSourceAbsoluteGaloisHom F Ω p)).toMonoidHom).topologicalClosure := by
  have hp' : (p ≫ j) ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k F)) :=
    (Category.assoc p j c).trans hp
  rw [boundaryWildKernel_abelian_generators]
  apply congrArg Subgroup.topologicalClosure
  apply le_antisymm
  · apply iSup_le
    intro x
    apply iSup_le
    intro hx
    apply iSup_le
    intro hboundary
    let x' : closedPoints X := ⟨x, mem_closedPoints_iff.mpr hx⟩
    have himage := normalizationWildImageAt_abelian_localUnits c j p hp' x'
    change (normalizationWildImageAt k F Ω c j p x hx).map (Ab Π) =
      (FunctionField.RayClass.placeArtinUnitImage
        (Inertia.genericSourcePlaceEquiv c j p hp x') 1).map
          (ProCGroups.Abelian.TopologicalAbelianization.map
            (fieldSourceAbsoluteGaloisHom F Ω p)).toMonoidHom at himage
    rw [himage]
    exact le_iSup_of_le x' (le_iSup_of_le hboundary le_rfl)
  · apply iSup_le
    intro x
    apply iSup_le
    intro hboundary
    have himage := normalizationWildImageAt_abelian_localUnits c j p hp' x
    change (normalizationWildImageAt k F Ω c j p x.val
      (mem_closedPoints_iff.mp x.property)).map (Ab Π) =
      (FunctionField.RayClass.placeArtinUnitImage
        (Inertia.genericSourcePlaceEquiv c j p hp x) 1).map
          (ProCGroups.Abelian.TopologicalAbelianization.map
            (fieldSourceAbsoluteGaloisHom F Ω p)).toMonoidHom at himage
    rw [← himage]
    exact le_iSup_of_le x.val
      (le_iSup_of_le (mem_closedPoints_iff.mp x.property) (le_iSup_of_le hboundary le_rfl))

end GenericOpen

section CanonicalOpen

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type u} [Field k] [Finite k]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]

local notation "F" => U.functionField
local notation "Ω" => SeparableClosure U.functionField
local notation "p" => U.fromSpecStalk (genericPoint U)
local notation "Π" => π₁ᵉᵗ(ξ F Ω ≫ p)
local notation "Ab" => ProCGroups.Abelian.TopologicalAbelianization.mk

/-- The actual abelian boundary-wild kernel is generated by one intrinsic
depth-one image for each actual boundary place, transported by the
original generic abelian map. The auxiliary normalization primes have
disappeared through their proved identical abelian images. -/
theorem boundaryWildKernel_abelian_localUnits :
    let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) U.functionField]
      [IsScalarTower k (RatFunc k) U.functionField]
      [FunctionField k U.functionField] [HasPrincipalDivisors k U.functionField],
    (boundaryWildKernel k F Ω c j p).map (Ab Π) =
      (⨆ (x : closedPoints X) (_ : x.val ∉ Set.range j),
        (FunctionField.RayClass.placeArtinUnitImage (Inertia.openSourcePlaceEquiv c j x) 1).map
          (ProCGroups.Abelian.TopologicalAbelianization.map
            (fieldSourceAbsoluteGaloisHom F Ω p)).toMonoidHom).topologicalClosure := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors
  exact genericBoundaryWildKernel_abelian_localUnits c j p
    (fromSpecStalk_genericPoint_comp_base (j ≫ c))

end CanonicalOpen

end EtaleFundamentalGroups.Tame
