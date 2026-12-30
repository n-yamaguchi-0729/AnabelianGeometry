/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Local.Order

/-!
# Local orders, global sections and pullback of differentials

Use a single local parameter for the two order APIs. The two coefficient
functions specialize the same scalar selection rule.
-/

@[expose] public section

noncomputable section

open KaehlerDifferential

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place

variable (v : Place K F)

/-- Chosen uniformizer for computing differential orders. -/
def orderUniformizer : F := v.uniformizer

/-- Scalar coefficient relative to the differential of the parameter. -/
def diffCoeff (t : F) (ω : Ω[F⁄K]) : F :=
  lineScalar F (D K F t) ω

theorem diffCoeff_smul_D {t : F} {ω : Ω[F⁄K]} (h : ∃ g : F, ω = g • D K F t) :
    diffCoeff t ω • D K F t = ω := by
  unfold diffCoeff lineScalar
  split
  · exact h.choose_spec.symm
  · contradiction

theorem diffCoeff_of_not_exists {t : F} {ω : Ω[F⁄K]} (h : ¬ ∃ g : F, ω = g • D K F t) :
    diffCoeff t ω = 0 := by
  unfold diffCoeff lineScalar
  split
  · contradiction
  · rfl

/-- Order of a differential in the uniformizer coordinate. -/
def ordDiff (ω : Ω[F⁄K]) : ℤ :=
  v.ord (diffCoeff v.orderUniformizer ω)

theorem ordDiff_coincides (ω : Ω[F⁄K]) : v.ordDiff ω = v.ordDifferential ω := rfl

theorem ordDiff_def (ω : Ω[F⁄K]) : v.ordDiff ω = v.ord (diffCoeff v.orderUniformizer ω) :=
  rfl

end Place

/-- Simultaneous nonnegativity in the local order description. -/
def integralSectionSet (K F : Type*) [Field K] [Field F] [Algebra K F] : Set Ω[F⁄K] :=
  {ω | ∀ v : Place K F, 0 ≤ v.ordDiff ω}

variable (K F) in
/-- Regularity of a differential at the places of the curve. -/
def IsRegularDiff (ω : Ω[F⁄K]) : Prop :=
  ω ∈ integralSectionSet K F

theorem isRegularDiff_iff (ω : Ω[F⁄K]) :
    IsRegularDiff K F ω ↔ ∀ v : Place K F, 0 ≤ v.ordDiff ω :=
  Iff.rfl

variable (K F) in
/-- Subspace of regular differentials. -/
def regularDiffs : Submodule K Ω[F⁄K] :=
  Submodule.span K (integralSectionSet K F)

theorem mem_regularDiffs_of_isRegularDiff {ω : Ω[F⁄K]} (h : IsRegularDiff K F ω) :
    ω ∈ regularDiffs K F :=
  by
    apply Submodule.subset_span
    exact h

theorem regularDiffs_eq_span :
    regularDiffs K F = Submodule.span K {ω : Ω[F⁄K] | IsRegularDiff K F ω} :=
  rfl

variable {F' : Type*} [Field F'] [Algebra K F']

/-- The induced linear map, together with its two defining compatibilities. -/
def differentialTransport (φ : F →ₐ[K] F') :
    {L : Ω[F⁄K] →ₗ[K] Ω[F'⁄K] //
      (∀ a, L (D K F a) = D K F' (φ a)) ∧
      (∀ a : F, ∀ ω, L (a • ω) = φ a • L ω)} := by
  let : Algebra F F' := φ.toRingHom.toAlgebra
  have : IsScalarTower K F F' := IsScalarTower.of_algebraMap_eq fun k => (φ.commutes k).symm
  refine ⟨(KaehlerDifferential.map K K F F').restrictScalars K,
    fun a => KaehlerDifferential.map_D K K F F' a, ?_⟩
  intro a ω
  change KaehlerDifferential.map K K F F' (a • ω) = _
  rw [LinearMap.map_smul_of_tower]
  rfl

/-- Pull a differential along the field extension. -/
def pullbackDiff (φ : F →ₐ[K] F') : Ω[F⁄K] →ₗ[K] Ω[F'⁄K] :=
  (differentialTransport φ).val

theorem pullbackDiff_D (φ : F →ₐ[K] F') (x : F) :
    pullbackDiff φ (D K F x) = D K F' (φ x) :=
  (differentialTransport φ).property.1 x

end AlgebraicCurve

end
