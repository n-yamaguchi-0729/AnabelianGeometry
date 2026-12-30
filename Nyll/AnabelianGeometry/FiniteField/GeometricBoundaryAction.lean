/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.GenusZeroConstantModel
public import Mathlib.AlgebraicGeometry.Scheme

/-! # The natural Galois action on the original geometric boundary points -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AnabelianGeometry.FiniteField

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  {C X : Scheme.{u}} (c : C ⟶ Spec (.of k)) (j : X ⟶ C)

/-- Precomposing a literal geometric boundary point by the spectrum of a
coefficient automorphism acts by the usual absolute Galois label. -/
@[instance_reducible] noncomputable def geometricBoundaryAction :
    MulAction Gal(κ/k) (GeometricBoundaryPoint k κ c j) := by
  let f := Spec.algebraMap k κ
  let b (σ : Gal(κ/k)) : Spec (.of κ) ⟶ Spec (.of κ) :=
    Spec.map (CommRingCat.ofHom σ.toRingHom)
  have hb (σ : Gal(κ/k)) : b σ ≫ f = f := by
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k κ)) = _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext a
    exact σ.commutes a
  let d (σ : Gal(κ/k)) (x : GeometricBoundaryPoint k κ c j) :
      GeometricBoundaryPoint k κ c j :=
    ⟨⟨b σ ≫ x.val.val, by rw [Category.assoc, x.val.property, hb]⟩, by
      change x.val.val (b σ (IsLocalRing.closedPoint κ)) ∉ Set.range j
      rw [Subsingleton.elim (b σ (IsLocalRing.closedPoint κ)) (IsLocalRing.closedPoint κ)]
      exact x.property⟩
  refine { smul := d, mul_smul := ?_, one_smul := ?_ }
  · intro σ τ x
    apply Subtype.ext
    apply Subtype.ext
    change b (σ * τ) ≫ x.val.val = b σ ≫ b τ ≫ x.val.val
    have h : b (σ * τ) = b σ ≫ b τ := by
      change Spec.map (CommRingCat.ofHom (σ * τ).toRingHom) = _
      rw [← Spec.map_comp]
      rfl
    rw [h, Category.assoc]
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    change b 1 ≫ x.val.val = x.val.val
    have h : b 1 = 𝟙 _ := Spec.map_id _
    rw [h, Category.id_comp]

/-- The action uses the original point of the given proper curve. -/
theorem geometricBoundaryAction_smul_val (σ : Gal(κ/k)) (x : GeometricBoundaryPoint k κ c j) :
    let _ : MulAction Gal(κ/k) (GeometricBoundaryPoint k κ c j) :=
      geometricBoundaryAction k κ c j
    (σ • x).val.val = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.val.val := rfl

end AnabelianGeometry.FiniteField
