/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.AnabelianGeometry.FiniteField.PointSections.ProperFirstOrbitDetection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.MatchedFiberArithmeticCoverTransport
public import Nyll.EtaleFundamentalGroups.Inertia.OpenProperNormalizationAction
public import Nyll.EtaleFundamentalGroups.Tame.TameCompactificationProjection
public import Nyll.ProCGroups.Abelian.ArithmeticMixedFirstMap
public import Nyll.SchemeTheory.Normalization.OpenGenericExtension

/-! # The tame first quotient detects the original geometric orbits in positive genus -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

universe u

variable (k κ : Type u) [Field k] [Field κ]
  [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ]
  {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X] [IsIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]

local notation "Ω" => SeparableClosure U.functionField
local notation "η" => U.genericExtensionMorphism Ω
local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) η
local notation "ρ" => tameArithmeticProjection k κ c j η
local notation "P" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π))
local notation "T" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom ρ))
local notation "q" => firstMapOverBase π ρ (tameProjection c j η)
  (tameArithmeticProjection_apply_projection k κ c j η)

/-- The original pointed map to the compactification factors through the
tame first quotient with the given base point on the ambient curve. -/
theorem exists_tameFirst_proper_projection
    (y : Spec (.of Ω) ⟶ X) (h : η ≫ j = y) :
    let πX := arithmeticFundamentalGroupHom k κ (𝟙 X ≫ c) y
    ∃ r : T →* ArithmeticFirstQuotient πX.toMonoidHom.ker,
      ∀ δ, r (q (arithmeticFirstMk (π).toMonoidHom.ker δ)) =
        arithmeticFirstMk πX.toMonoidHom.ker (pointedFundamentalGroupHom j η y h δ) := by
  subst y
  intro πX
  have hmark (t : π₁ᵗ(c, j, η)) : πX (tameCompactificationProjection c j t) = ρ t := by
    obtain ⟨δ, rfl⟩ := tameProjection_surjective c j η t
    dsimp only [πX]
    rw [tameCompactificationProjection_apply_projection, tameArithmeticProjection_apply_projection,
      Category.id_comp]
    exact arithmeticFundamentalGroupHom_pointed_comp k κ j c η (η ≫ j) rfl δ
  refine ⟨(firstMapOverBase ρ πX (tameCompactificationProjection c j) hmark).toMonoidHom, ?_⟩
  intro δ
  exact congrArg (arithmeticFirstMk πX.toMonoidHom.ker)
    (tameCompactificationProjection_apply_projection c j δ)

variable [Finite k] [IsSepClosed κ] [IsAlgClosed κ] [IsNormalIntegral U]
  [IsProper c] [GeometricallyIntegral c]

/-- A closed normalization point on a curve of positive genus is determined
up to geometric displacement by its decomposition image in the tame first
quotient. This works even with one puncture and at boundary points. -/
theorem exists_geometric_displacement_of_tameFirst_decomposition_eq
    (hg : 0 < SmoothProperCurve.geometricGenus k c)
    (x y : FirstCoverNormalizationPoint j Ω π)
    (hx : IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X))
    (hy : IsClosed ({firstCoverNormalizationBase j Ω π y} : Set X))
    (hD : (MulAction.stabilizer P x).map (q).toMonoidHom =
      (MulAction.stabilizer P y).map (q).toMonoidHom) :
    ∃ b : (arithmeticFirstProjection π).toMonoidHom.ker, b.val • x = y := by
  let e := j.functionFieldRingEquivOfIsOpenImmersion
  let _ : Algebra X.functionField U.functionField := e.toRingHom.toAlgebra
  let _ : Algebra X.functionField Ω :=
    ((algebraMap U.functionField Ω).comp e.toRingHom).toAlgebra
  have : IsScalarTower X.functionField U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : IsSepClosure X.functionField Ω := openImmersion_isSepClosure j Ω
  have h : η ≫ j = X.genericExtensionMorphism Ω :=
    (genericExtensionMorphism_eq_comp_openImmersion j Ω).symm
  obtain ⟨r, hr⟩ := exists_tameFirst_proper_projection k κ c j (X.genericExtensionMorphism Ω) h
  apply (firstCoverGeometricNormalizationOrbit_eq_iff j Ω π x y).mp
  apply geometricOrbit_eq_of_proper_first_stabilizers k κ Ω c j hg e.surjective h
    (r.comp (q).toMonoidHom) hr x y hx hy
  rw [← Subgroup.map_map, ← Subgroup.map_map, hD]

end AnabelianGeometry.FiniteField
