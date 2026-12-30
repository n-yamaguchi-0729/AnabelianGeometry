/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.SemilinearFunctionFieldIso
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricPointRealizationOfPlaces

/-! # Extending the semilinear realization across the geometric boundary -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AnabelianGeometry.WeightFiltration

namespace EtaleFundamentalGroups.Tame

variable {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L]
  {C₁ X₁ C₂ X₂ : Scheme.{u}}
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  (j₁ : X₁ ⟶ C₁) (j₂ : X₂ ⟶ C₂)

local notation "s" => Spec.algebraMap k L
local notation "S" => Over.mk s
local notation "O₁" => Over.mk (j₁ ≫ c₁)
local notation "O₂" => Over.mk (j₂ ≫ c₂)
local notation "a₁" => geometricOpenMap s c₁ j₁
local notation "a₂" => geometricOpenMap s c₂ j₂

/-- A semilinear isomorphism of the compactifications and its restriction
to the open curves, realizing the prescribed open point map. -/
def GeometricPairRealization (w : (S ⟶ O₁) ≃ (S ⟶ O₂)) : Prop :=
  ∃ (σ : L ≃+* L) (t : Limits.pullback c₁ s ≅ Limits.pullback c₂ s)
    (f : Limits.pullback s (j₁ ≫ c₁) ≅ Limits.pullback s (j₂ ≫ c₂)),
    (a₁ ≫ t.hom = f.hom ≫ a₂) ∧
    (t.hom ≫ Limits.pullback.snd c₂ s ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) =
      Limits.pullback.snd c₁ s) ∧
    (f.hom ≫ Limits.pullback.fst s (j₂ ≫ c₂) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) =
      Limits.pullback.fst s (j₁ ≫ c₁)) ∧
    ∀ P, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      (originalGeometricRationalPointEquiv (j₁ ≫ c₁) P).val ≫ f.hom =
      (originalGeometricRationalPointEquiv (j₂ ≫ c₂) (w P)).val

/-- Forgetting the compactification gives the original open realization. -/
theorem GeometricPairRealization.points {w : (S ⟶ O₁) ≃ (S ⟶ O₂)}
    (h : GeometricPairRealization L c₁ c₂ j₁ j₂ w) :
    GeometricPointRealization k L (j₁ ≫ c₁) (j₂ ≫ c₂) w := by
  obtain ⟨σ, -, f, -, -, hf, hw⟩ := h
  exact ⟨σ, f, hf, hw⟩

variable [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]

/-- The semilinear isomorphism extends with the same action on constants. -/
theorem geometricPairRealization_of_points (b : S ⟶ O₁) {w : (S ⟶ O₁) ≃ (S ⟶ O₂)}
    (h : GeometricPointRealization k L (j₁ ≫ c₁) (j₂ ≫ c₂) w) :
    GeometricPairRealization L c₁ c₂ j₁ j₂ w := by
  obtain ⟨σ, f, hf, hw⟩ := h
  have : Nonempty (Limits.pullback s (j₁ ≫ c₁) : Scheme) :=
    ⟨(originalGeometricRationalPointEquiv (j₁ ≫ c₁) b).val (IsLocalRing.closedPoint L)⟩
  have hi₁ : IsOpenImmersion a₁ := by unfold geometricOpenMap; infer_instance
  have hi₂ : IsOpenImmersion a₂ := by unfold geometricOpenMap; infer_instance
  obtain ⟨t, ht, hc⟩ := Scheme.exists_semilinear_compactificationIso
    (Limits.pullback.snd c₁ s) (Limits.pullback.snd c₂ s) a₁ a₂ f σ (by
      rw [geometricOpenMap_snd, geometricOpenMap_snd]
      exact hf)
  exact ⟨σ, t, f, ht, hc, hf, hw⟩

end EtaleFundamentalGroups.Tame
