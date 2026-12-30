/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.RationalConfigurations.BareRationalCuspDecompositionProjection
public import Nyll.AnabelianGeometry.CuspidalInertia.ArithmeticMetabelianCuspAction
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedBoundaryCorrespondence

/-!
# Arithmetic normalization of split cyclic characters

Geometric character comparison determines the arithmetic comparison once the
model characters are both trivial at corresponding split decomposition
subgroups. The original decomposition projects onto the entire Galois group.
-/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace
open ProCGroups ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

/-- A split cusp determines the arithmetic component of geometrically matching
characters, independently of the conjugator of the cusp decomposition. -/
theorem bare_rationalConfiguration_markedCyclicCharacter_eq
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k)))
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime]
    (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell ≃ₜ*
      rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell)
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s))
    (w : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ t))
    (a : rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell)
    {C E : Type*} [CommGroup C] [CommGroup E]
    (χ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell →* C)
    (ψ : rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell →* E)
    (u : C ≃* E) :
    let q := rationalConfigurationRetainedProjection k κ s Ω₁ ell
    let qout₁ := arithmeticProPMetabelianMk ell
      (rationalConfigurationArithmeticProjection k κ s Ω₁)
    let qout₂ := arithmeticProPMetabelianMk ell
      (rationalConfigurationArithmeticProjection k κ t Ω₂)
    let D₁ := rationalConfigurationChosenDecomposition k κ s Ω₁ v
    let D₂ := rationalConfigurationChosenDecomposition k κ t Ω₂ w
    ((D₁.map qout₁.toMonoidHom).map Φ.toMonoidHom =
        (D₂.map qout₂.toMonoidHom).map (MulAut.conj a).toMonoidHom) →
      (∀ d ∈ D₁, χ (qout₁ d) = 1) →
      (∀ d ∈ D₂, ψ (qout₂ d) = 1) →
      (∀ x ∈ q.toMonoidHom.ker, ψ (Φ x) = u (χ x)) →
      ∀ x, ψ (Φ x) = u (χ x) := by
  intro q qout₁ qout₂ D₁ D₂ hD hχ hψ hgeom x
  obtain ⟨d, hd⟩ :=
    rationalConfigurationChosenDecomposition_arithmetic_surjective k κ s Ω₁ v (q x)
  let y := qout₁ d.val
  have hy : q y = q x :=
    (arithmeticProPMetabelianProjection_mk ell
      (rationalConfigurationArithmeticProjection k κ s Ω₁) d.val).trans hd
  have hχy : χ y = 1 := hχ d.val d.property
  have hψy : ψ (Φ y) = 1 := by
    have hmem : Φ y ∈ (D₁.map qout₁.toMonoidHom).map Φ.toMonoidHom :=
      ⟨y, ⟨d.val, d.property, rfl⟩, rfl⟩
    obtain ⟨z, ⟨e, he, rfl⟩, hz⟩ := hD ▸ hmem
    rw [← hz]
    change ψ (a * qout₂ e * a⁻¹) = 1
    simp only [map_mul, map_inv, hψ e he, mul_one, mul_inv_cancel]
  have hxy : x * y⁻¹ ∈ q.toMonoidHom.ker := by
    change q (x * y⁻¹) = 1
    simp only [map_mul, map_inv, hy, mul_inv_cancel]
  calc
    ψ (Φ x) = ψ (Φ ((x * y⁻¹) * y)) := by rw [inv_mul_cancel_right]
    _ = ψ (Φ (x * y⁻¹)) := by simp only [map_mul, hψy, mul_one]
    _ = u (χ (x * y⁻¹)) := hgeom _ hxy
    _ = u (χ x) := by simp only [map_mul, map_inv, hχy, inv_one, mul_one]

end AnabelianGeometry.WeightFiltration
