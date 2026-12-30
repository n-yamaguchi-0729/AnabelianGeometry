/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.AffineFunctionFieldNaturality
public import Nyll.SchemeTheory.Morphisms.PointFibreAffine

/-! # Dominance from one finite nonempty fibre -/

public section

open CategoryTheory NeronModelInfra

namespace AlgebraicGeometry.PointFibre

universe u

variable {X Y : Scheme.{u}} {K : Type u} [Field K]
  (s : X ⟶ Spec (CommRingCat.of K)) {t : Y ⟶ Spec (CommRingCat.of K)}
  (f : X ⟶ Y)

theorem chart_square {U : Y.Opens} (hu : IsAffineOpen U)
    (hv : IsAffineOpen (f ⁻¹ᵁ U)) :
    Spec.map (f.app U) ≫ hu.fromSpec = hv.fromSpec ≫ f := by
  rw [← Scheme.Hom.appLE_eq_app]
  exact IsAffineOpen.SpecMap_appLE_fromSpec f hu hv le_rfl

theorem chart_nonempty (y : SchemeHomOver (𝟙 _) t) [Nonempty (Points s f y)]
    {U : Y.Opens} (hy : y.val (IsLocalRing.closedPoint K) ∈ U) :
    ((f ⁻¹ᵁ U) : Set X).Nonempty := by
  obtain ⟨x, hx⟩ := Classical.choice (inferInstance : Nonempty (Points s f y))
  refine ⟨x.val (IsLocalRing.closedPoint K), ?_⟩
  change (x.val ≫ f) (IsLocalRing.closedPoint K) ∈ U
  rwa [hx]

/-- A finite nonempty fibre forces dominance in equal dimension. -/
theorem dense_of_finite_fibre [IsIntegral X] [IsIntegral Y] [IsAlgClosed K]
    (n : ℕ) [SmoothOfRelativeDimension n s] [SmoothOfRelativeDimension n t]
    [IsProper f] (hf : f ≫ t = s) (y : SchemeHomOver (𝟙 _) t)
    [Nonempty (Points s f y)] [Finite (Points s f y)] : DenseRange f := by
  have : Smooth s := SmoothOfRelativeDimension.smooth n s
  have : Smooth t := SmoothOfRelativeDimension.smooth n t
  obtain ⟨U, hy, hu, hv, hfin⟩ := exists_finite_chart s f hf y
  have hinj := chart_injective s f n t hu hv (chart_nonempty s f y hy) hfin
  have hU : DenseRange hu.fromSpec := by
    rw [DenseRange, hu.range_fromSpec]
    exact U.isOpen.dense ⟨_, hy⟩
  have hV : DenseRange (Spec.map (f.app U)) :=
    Scheme.Hom.affineSpecMap_denseRange_of_injective _ hinj
  have hd : DenseRange (Spec.map (f.app U) ≫ hu.fromSpec) :=
    hU.comp hV hu.fromSpec.continuous
  rw [chart_square f hu hv] at hd
  exact DenseRange.of_comp (f := f) (g := hv.fromSpec) hd

end AlgebraicGeometry.PointFibre
