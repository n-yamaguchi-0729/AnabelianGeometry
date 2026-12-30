/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Inertia.RationalBoundaryInertiaDirections
public import Nyll.AnabelianGeometry.FiniteField.Frobenius.MarkedGeometricFrobeniusValues
public import Nyll.AnabelianGeometry.FiniteField.CuspCosetGeometry
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Intrinsic rational cusp cosets and the original marked map

The maximal infinite subgroup cosets in the unlabelled geometric
Frobenius-value set are exactly the cosets attached to the actual rational
boundary points. This classification uses the native finite presentation,
full-inertia infinitude, and finite intersections proved from class field
theory; none of those geometric properties is an input hypothesis.

The abelianization of the same first map induced by the original marked
mixed map preserves maximality. It therefore matches a unique actual
rational boundary point, preserving both its entire Frobenius coset and
its full inertia direction. No independently chosen group map or cusp
correspondence is introduced.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

open CuspCosetGeometry

section Classification

variable (k κ Ω : Type u) [Field k] [Fintype k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral U] [IsNormalIntegral U]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "B" =>
  TopologicalAbelianization (ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
    π)))
local notation "RB" => RationalBoundaryPointOfOpen k c j

/-- The actual rational cusp cosets are characterized intrinsically as
the maximal infinite subgroup cosets in the original geometric value set. -/
theorem isMaximalInfiniteCoset_geometric_iff_rationalBoundary
    (a : B) (H : Subgroup B) :
    IsMaximalInfiniteCoset (geometricAbelianizedFrobeniusValues k κ Ω c j) a H ↔
      ∃ P : RB, coset a H =
        coset (rationalFirstCoverAbelianFrobenius k κ Ω c j P.val)
          (rationalFirstCoverAbelianInertia k κ Ω c j P.val) := by
  have : Finite RB := rationalBoundaryPointOfOpen_finite k c j
  let b : RB → B := fun P => rationalFirstCoverAbelianFrobenius k κ Ω c j P.val
  let I : RB → Subgroup B := fun P => rationalFirstCoverAbelianInertia k κ Ω c j P.val
  let T := interiorAbelianizedFrobeniusValues k κ Ω c j
  have hT : T.Finite := interiorAbelianizedFrobeniusValues_finite k κ Ω c j
  obtain ⟨hinf, hsep⟩ := rationalBoundaryAbelianInertia_separation k κ Ω c j
  have hpres : geometricAbelianizedFrobeniusValues k κ Ω c j =
      T ∪ ⋃ P, coset (b P) (I P) :=
    geometricAbelianizedFrobeniusValues_finite_coset_presentation k κ Ω c j
  constructor
  · rintro ⟨hH, hsub, hmax⟩
    rw [hpres] at hsub hmax
    exact (maximal_infinite_coset_iff b I hsep hinf T hT a H hH hsub).mp hmax
  · rintro ⟨P, hP⟩
    have hdir : H = I P := direction_eq_of_coset_eq hP
    have hH : (H : Set B).Infinite := by
      rw [hdir]
      exact hinf P
    have hsub : coset a H ⊆ T ∪ ⋃ Q, coset (b Q) (I Q) := by
      intro x hx
      exact Or.inr (Set.mem_iUnion.mpr ⟨P, hP ▸ hx⟩)
    have hmax := (maximal_infinite_coset_iff b I hsep hinf T hT a H hH hsub).mpr ⟨P, hP⟩
    refine ⟨hH, hpres.symm ▸ hsub, ?_⟩
    intro d J hJ hle hJsub
    exact hmax d J hJ hle (hpres ▸ hJsub)

end Classification

section MarkedMap

variable (k κ Ω₁ Ω₂ : Type u) [Field k] [Fintype k] [Field κ] [Field Ω₁] [Field Ω₂]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  {C₁ C₂ U₁ U₂ : Scheme.{u}}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral C₂] [IsNormalIntegral C₂]
  [IsAffine U₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁] [IsSepClosed Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂] [IsSepClosed Ω₂]
  (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)

local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
  (U₂.genericExtensionMorphism Ω₂)

variable
  (e : ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism Ω₁)).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism Ω₂)).toMonoidHom.ker)
  (he : ∀ x, arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism Ω₂)) (e x) =
    arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism Ω₁)) x)

local notation "e₁" => firstEquivOfMarked sigma π₁ π₂ e he
local notation "E" => TopologicalAbelianization.congr e₁

include hpSigma hpq in
omit [GeometricallyIntegral c₁] [GeometricallyIntegral c₂] in
/-- The same marked mixed map matches a unique actual rational cusp.
Both the full Frobenius coset and its full inertia direction are carried
by the abelianization of that same induced first-quotient map. -/
theorem exists_unique_rationalBoundary_coset_image_of_markedSigma
    (P : RationalBoundaryPointOfOpen k c₁ j₁) :
    ∃! Q : RationalBoundaryPointOfOpen k c₂ j₂,
      (E '' coset (rationalFirstCoverAbelianFrobenius k κ Ω₁ c₁ j₁ P.val)
        (rationalFirstCoverAbelianInertia k κ Ω₁ c₁ j₁ P.val) =
          coset (rationalFirstCoverAbelianFrobenius k κ Ω₂ c₂ j₂ Q.val)
            (rationalFirstCoverAbelianInertia k κ Ω₂ c₂ j₂ Q.val)) ∧
      (rationalFirstCoverAbelianInertia k κ Ω₁ c₁ j₁ P.val).map (E).toMonoidHom =
        rationalFirstCoverAbelianInertia k κ Ω₂ c₂ j₂ Q.val := by
  let b := rationalFirstCoverAbelianFrobenius k κ Ω₁ c₁ j₁ P.val
  let H := rationalFirstCoverAbelianInertia k κ Ω₁ c₁ j₁ P.val
  have hmax : IsMaximalInfiniteCoset
      (geometricAbelianizedFrobeniusValues k κ Ω₁ c₁ j₁) b H :=
    (isMaximalInfiniteCoset_geometric_iff_rationalBoundary k κ Ω₁ c₁ j₁ b H).mpr ⟨P, rfl⟩
  have himage : IsMaximalInfiniteCoset
      (E '' geometricAbelianizedFrobeniusValues k κ Ω₁ c₁ j₁)
      (E b) (H.map (E).toMonoidHom) := hmax.map (E).toMulEquiv
  have hsets := image_geometricAbelianizedFrobeniusValues_of_markedSigma
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he
  rw [hsets] at himage
  obtain ⟨Q, hQ⟩ :=
    (isMaximalInfiniteCoset_geometric_iff_rationalBoundary k κ Ω₂ c₂ j₂
      (E b) (H.map (E).toMonoidHom)).mp himage
  have hcoset : E '' coset b H =
      coset (rationalFirstCoverAbelianFrobenius k κ Ω₂ c₂ j₂ Q.val)
        (rationalFirstCoverAbelianInertia k κ Ω₂ c₂ j₂ Q.val) :=
    (image_coset (E).toMulEquiv b H).trans hQ
  have hdir : H.map (E).toMonoidHom =
      rationalFirstCoverAbelianInertia k κ Ω₂ c₂ j₂ Q.val := direction_eq_of_coset_eq hQ
  refine ⟨Q, ⟨hcoset, hdir⟩, ?_⟩
  intro R hR
  exact rationalBoundaryAbelianInertia_injective k κ Ω₂ c₂ j₂ (hR.2.symm.trans hdir)

end MarkedMap

end AnabelianGeometry.FiniteField
