/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Local.Order

/-!
# Global regular forms as an intersection of local images
-/

@[expose] public section

noncomputable section

open KaehlerDifferential

namespace AlgebraicCurve

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

namespace Place

variable {K F}

theorem exists_ord_eq_one_and_dCoord_eq (v : Place K F) :
    ∃ π : F, v.ord π = 1 ∧ v.dCoord = D K F π := by
  exact ⟨v.uniformizer, v.ord_uniformizer, rfl⟩

/-- Integral coefficients in the function field at a single place. -/
def integralCoefficients (v : Place K F) : Submodule K F where
  carrier := v.toValuationSubring
  zero_mem' := zero_mem _
  add_mem' := fun hx hy => add_mem hx hy
  smul_mem' c {f} hx := by
    rw [← algebraMap_smul F c f]
    exact mul_mem (v.algebraMap_mem' c) hx

/-- The local lattice is the image under multiplication by the coordinate differential. -/
def regularFormImage (v : Place K F) : Submodule K Ω[F⁄K] :=
  v.integralCoefficients.map ((LinearMap.id : F →ₗ[F] F).smulRight v.dCoord |>.restrictScalars K)

theorem mem_regularFormImage (v : Place K F) (ω : Ω[F⁄K]) :
    ω ∈ v.regularFormImage ↔ ∃ f ∈ v.toValuationSubring, ω = f • v.dCoord := by
  change (∃ f ∈ v.toValuationSubring, f • v.dCoord = ω) ↔ _
  constructor <;> rintro ⟨f, hf, e⟩ <;> exact ⟨f, hf, e.symm⟩

theorem regularFormImage_iff_order (v : Place K F) [v.DCoordGenerates]
    [Nontrivial Ω[F⁄K]] (ω : Ω[F⁄K]) :
    ω ∈ v.regularFormImage ↔ 0 ≤ v.ordDifferential ω := by
  rw [v.mem_regularFormImage, ordDifferential, ← v.integral_iff_order]
  constructor
  · rintro ⟨c, hc, eq⟩
    exact (v.differentialCoeff_unique eq).symm ▸ hc
  · exact fun h => ⟨_, h, (v.differentialCoeff_smul_dCoord ω).symm⟩

end Place

/-- Intersect the local images, keeping the pointwise description as the carrier. -/
def regularDifferentials : Submodule K Ω[F⁄K] :=
  (⨅ v : Place K F, v.regularFormImage).copy
    {ω | ∀ v : Place K F, ∃ f ∈ v.toValuationSubring, ω = f • v.dCoord} (by
      ext ω
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_iInf,
        Place.mem_regularFormImage])

variable {K F} in
theorem mem_regularDifferentials_iff {ω : Ω[F⁄K]} :
    ω ∈ regularDifferentials K F ↔
      ∀ v : Place K F, ∃ f ∈ v.toValuationSubring, ω = f • v.dCoord := by
  change (∀ v : Place K F, ∃ f ∈ v.toValuationSubring, ω = f • v.dCoord) ↔ _
  exact Iff.rfl

end AlgebraicCurve

end
