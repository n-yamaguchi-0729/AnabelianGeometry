/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.SemilinearPlaceSections
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricOpenCompactSection
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricPointRealization
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.SchemeTheory.AlgebraicPoints.OpenIsoOfSemilinearPoints

/-! # From an order-preserving field comparison to a geometric point realization -/

public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve AlgebraicGeometry.GeneralizedJacobian
open AnabelianGeometry.WeightFiltration

namespace EtaleFundamentalGroups.Tame

attribute [local instance] Inertia.smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L]
  {C₁ X₁ C₂ X₂ : Scheme.{u}} [IsIntegral C₁] [IsIntegral X₁]
  [IsIntegral C₂] [IsIntegral X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
  (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂]
  {d₁ d₂ : ℕ} (D₁ : RelEffCartierDiv c₁ d₁ (𝟙 (Spec (.of k))))
  (D₂ : RelEffCartierDiv c₂ d₂ (𝟙 (Spec (.of k))))
  (hD₁ : let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    (boundaryCurveModel c₁ j₁).functionFieldModulus D₁ = Inertia.openSourceBoundaryModulus c₁ j₁)
  (hD₂ : let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    (boundaryCurveModel c₂ j₂).functionFieldModulus D₂ = Inertia.openSourceBoundaryModulus c₂ j₂)

local notation "c₁L" => baseChange k c₁ L
local notation "c₂L" => baseChange k c₂ L
local notation "S" => Over.mk (specMap k L)
local notation "O₁" => Over.mk (j₁ ≫ c₁)
local notation "O₂" => Over.mk (j₂ ≫ c₂)
local notation "M₁" => literalCurveModel c₁L
local notation "M₂" => literalCurveModel c₂L
local notation "F₁" => Scheme.functionField (pullback c₁ (specMap k L))
local notation "F₂" => Scheme.functionField (pullback c₂ (specMap k L))

local notation "b" => Spec.algebraMap k L
local notation "q₁" => pullback.fst b (j₁ ≫ c₁)
local notation "q₂" => pullback.fst b (j₂ ≫ c₂)
local notation "a₁" => geometricOpenMap b c₁ j₁
local notation "a₂" => geometricOpenMap b c₂ j₂

/-- A semilinear field isomorphism inducing the chosen place correspondence
realizes the original geometric open-point bijection. Equality of the two open
ranges follows from the bijection, even when one or both boundaries are empty. -/
theorem geometricPointRealization_of_semilinear_placeEquiv
    (w : (S ⟶ O₁) ≃ (S ⟶ O₂)) :
    let _ : Algebra L F₁ := (baseToFunctionField c₁L).toAlgebra
    let _ : Algebra L F₂ := (baseToFunctionField c₂L).toAlgebra
    ∀ e : Place L F₁ ≃ Place L F₂,
      (∀ x, e (geometricOpenPlace L c₁ j₁ D₁ hD₁ x) = geometricOpenPlace L c₂ j₂ D₂ hD₂ (w x)) →
      ∀ (σ : L ≃+* L) (ψ : F₁ ≃+* F₂),
        (∀ z, ψ (algebraMap L F₁ z) = algebraMap L F₂ (σ z)) →
        (∀ W z, (e W).ord (ψ z) = W.ord z) →
        GeometricPointRealization k L (j₁ ≫ c₁) (j₂ ≫ c₂) w := by
  intro alg₁ alg₂ e he σ ψ hcoeff hord
  obtain ⟨t, ht, hpoint⟩ :=
    CurveModel.exists_semilinear_iso_of_place_order M₁ M₂ e σ ψ hcoeff hord
  let G := originalGeometricRationalPointEquiv (κ := L) (j₁ ≫ c₁)
  let H := originalGeometricRationalPointEquiv (κ := L) (j₂ ≫ c₂)
  let v := G.symm.trans (w.trans H)
  have hv (P : S ⟶ O₁) : v (G P) = H (w P) :=
    congrArg (fun x => H (w x)) (G.symm_apply_apply P)
  let s := Spec.map (CommRingCat.ofHom σ.toRingHom)
  have hi₁ : IsOpenImmersion a₁ := by
    unfold geometricOpenMap
    infer_instance
  have hi₂ : IsOpenImmersion a₂ := by
    unfold geometricOpenMap
    infer_instance
  let T : pullback c₁ b ≅ pullback c₂ b := t
  have hpoints (P : S ⟶ O₁) : s ≫ (G P).val ≫ a₁ ≫ T.hom = (v (G P)).val ≫ a₂ := by
    have h₁ := geometricOpenMap_section_of_place L c₁ j₁ D₁ hD₁ P
    have h₂ := geometricOpenMap_section_of_place L c₂ j₂ D₂ hD₂ (w P)
    have hp := hpoint (geometricOpenPlace L c₁ j₁ D₁ hD₁ P)
    rw [he] at hp
    rw [hv, ← Category.assoc (G P).val]
    exact (congrArg (fun g : Spec (.of L) ⟶ pullback c₁ b => s ≫ g ≫ T.hom) h₁).trans
      (hp.trans h₂.symm)
  obtain ⟨f, hf, hsec⟩ := Scheme.exists_openIso_of_semilinear_points q₁ q₂ c₁L c₂L a₁ a₂
    (geometricOpenMap_snd b c₁ j₁) (geometricOpenMap_snd b c₂ j₂) v s T ht
    (fun P => by obtain ⟨x, rfl⟩ := G.surjective P; exact hpoints x)
  refine ⟨σ, f, hf, ?_⟩
  intro P
  exact (hsec (G P)).trans (congrArg Subtype.val (hv P))

end EtaleFundamentalGroups.Tame
