/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.GenericSourceFieldPresentation
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.SuppliedFirstCoverConjugacy
public import Nyll.EtaleFundamentalGroups.Inertia.InteriorDecompositionAbelianDetection
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

/-! # Interior decomposition detection in the actual supplied separable closure -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale TopologicalSpace
open AlgebraicCurve SchemeTheory
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  {X U : Scheme} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]

local notation "F" => U.functionField
local notation "Ω₀" => SeparableClosure U.functionField
local notation "π₀" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω₀)
local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "P₀" => ArithmeticFirstQuotient
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₀))
local notation "P" => ArithmeticFirstQuotient
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π))

private theorem genericFirst_abelianEquiv_eq_of_interior_decomposition
    {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (ρ : Q →ₜ* Gal(κ/k)) (e f : P₀ ≃ₜ* Q)
    (he : ∀ g, ρ (e g) = arithmeticFirstProjection π₀ g)
    (hf : ∀ g, ρ (f g) = arithmeticFirstProjection π₀ g)
    (hconj : ∀ x : FirstCoverNormalizationPoint j Ω₀ π₀,
      IsClosed ({firstCoverNormalizationBase j Ω₀ π₀ x} : Set X) →
      firstCoverNormalizationBase j Ω₀ π₀ x ∈ Set.range j →
      ∃ b : Q, ((MulAction.stabilizer P₀ x).map e.toMonoidHom).map (MulAut.conj b).toMonoidHom =
        (MulAction.stabilizer P₀ x).map f.toMonoidHom) :
    TopologicalAbelianization.congr e = TopologicalAbelianization.congr f := by
  have : SmoothOfRelativeDimension 1 (j ≫ c) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (j ≫ c))
  let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
  let p := U.fromSpecStalk (genericPoint U)
  have hp := fromSpecStalk_genericPoint_comp_base (j ≫ c)
  let S := CurveModel.genericFieldSourceRatFuncAlgebra (j ≫ c) p hp
  let _ : Algebra (RatFunc k) F := S.val
  have : IsScalarTower k (RatFunc k) F := S.property.1
  have : FunctionField k F := S.property.2.1
  have : HasPrincipalDivisors k F :=
    CurveModel.genericFieldSource_hasPrincipalDivisors (j ≫ c) p hp
  exact firstCover_abelianEquiv_eq_of_interior_decomposition k κ c j ρ e f he hf hconj

/-- A change of source by a continuous group isomorphism does not affect
detection of equality on the abelianization. -/
theorem abelianized_equiv_eq_of_trans
    {G : Type*} {H : Type*} {Q : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (α : G ≃ₜ* H) (e f : H ≃ₜ* Q)
    (h : TopologicalAbelianization.congr (α.trans e) =
      TopologicalAbelianization.congr (α.trans f)) :
    TopologicalAbelianization.congr e = TopologicalAbelianization.congr f := by
  apply ContinuousMulEquiv.ext
  intro z
  obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk H z
  obtain ⟨x, rfl⟩ := α.surjective g
  exact DFunLike.congr_fun h (TopologicalAbelianization.mk G x)

/-- Interior decomposition conjugacy detects the full arithmetic abelianization
for the original generic group in an arbitrary supplied separable closure. -/
theorem suppliedFirst_abelianEquiv_eq_of_interior_decomposition
    {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (ρ : Q →ₜ* Gal(κ/k)) (e f : P ≃ₜ* Q)
    (he : ∀ g, ρ (e g) = arithmeticFirstProjection π g)
    (hf : ∀ g, ρ (f g) = arithmeticFirstProjection π g)
    (hconj : ∀ x : FirstCoverNormalizationPoint j Ω π,
      IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X) →
      firstCoverNormalizationBase j Ω π x ∈ Set.range j →
      ∃ b : Q, ((MulAction.stabilizer P x).map e.toMonoidHom).map (MulAut.conj b).toMonoidHom =
        (MulAction.stabilizer P x).map f.toMonoidHom) :
    TopologicalAbelianization.congr e = TopologicalAbelianization.congr f := by
  obtain ⟨α, A, hα, hA, hD⟩ := exists_firstCoverClosureComparison k κ Ω c j
  apply abelianized_equiv_eq_of_trans α
  apply genericFirst_abelianEquiv_eq_of_interior_decomposition k κ c j ρ (α.trans e) (α.trans f)
    (fun g => (he (α g)).trans (hα g)) (fun g => (hf (α g)).trans (hα g))
  intro x hx hi
  obtain ⟨b, hb⟩ := hconj (A x) (by rw [hA]; exact hx) (by rw [hA]; exact hi)
  refine ⟨b, ?_⟩
  rw [← hD x] at hb
  have hmap (u : P ≃ₜ* Q) : ((MulAction.stabilizer P₀ x).map α.toMonoidHom).map
      u.toMonoidHom = (MulAction.stabilizer P₀ x).map (α.trans u).toMonoidHom :=
    Subgroup.map_map _ _ _
  rw [hmap e, hmap f] at hb
  exact hb

end AnabelianGeometry.FiniteField
