/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.GeometricRationalPointPlace
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalOpenPointCoefficient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangeIso
public import Nyll.GaloisCohomology.Topology.FiniteFieldGaloisCentralizer

/-! # The coefficient square at geometric points of the original schemes -/

public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open TopologicalSpace

namespace EtaleFundamentalGroups.Tame

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  {X₁ X₂ : Scheme.{u}} (p₁ : X₁ ⟶ Spec (.of k)) (p₂ : X₂ ⟶ Spec (.of k))

local notation "s" => Spec.algebraMap k κ
local notation "Sκ" => Over.mk (Spec.algebraMap k κ)
local notation "Y₁" => (Limits.pullback (Spec.algebraMap k κ) p₁ : Scheme)
local notation "Y₂" => (Limits.pullback (Spec.algebraMap k κ) p₂ : Scheme)
local notation "q₁" => Limits.pullback.fst (Spec.algebraMap k κ) p₁
local notation "q₂" => Limits.pullback.fst (Spec.algebraMap k κ) p₂
local notation "G₁" => originalGeometricRationalPointEquiv (κ := κ) p₁
local notation "G₂" => originalGeometricRationalPointEquiv (κ := κ) p₂

/-- The action on the original points is pullback by the inverse coefficient
map followed by the deck map on the geometric scheme. -/
theorem originalGeometricRationalPointEquiv_coefficient
    (γ : Gal(κ/k)) (P : Sκ ⟶ Over.mk p₁) :
    (G₁ (originalPointCoefficientMap γ ≫ P)).val =
      Spec.map (CommRingCat.ofHom γ.symm.toRingHom) ≫ (G₁ P).val ≫
        (coefficientBaseChangeIso k κ p₁ γ).hom := by
  let B := Scheme.Spec.mapIso γ.toRingEquiv.toCommRingCatIso.op
  apply Limits.pullback.hom_ext (f := s) (g := p₁)
  · rw [(G₁ (originalPointCoefficientMap γ ≫ P)).property, Category.assoc,
      Category.assoc, coefficientBaseChangeIso_hom_fst,
      ← Category.assoc (G₁ P).val, (G₁ P).property, Category.id_comp]
    exact B.inv_hom_id.symm
  · have h (Q : Sκ ⟶ Over.mk p₁) : (G₁ Q).val ≫ Limits.pullback.snd s p₁ = Q.left :=
      Limits.pullback.lift_snd ..
    rw [h, Category.assoc, Category.assoc, coefficientBaseChangeIso_hom_snd, h]
    rfl

/-- When the original correspondence commutes with the coefficient action,
a semilinear map realizing it commutes with the deck maps at each geometric point. -/
theorem geometricOpenIso_coefficient_on_points [Finite k] [IsAlgClosure k κ]
    (w : (Sκ ⟶ Over.mk p₁) ≃ (Sκ ⟶ Over.mk p₂))
    (hw : ∀ (γ : Gal(κ/k)) P, w (originalPointCoefficientMap γ ≫ P) =
      originalPointCoefficientMap γ ≫ w P)
    (σ : κ ≃+* κ) (f : Y₁ ≅ Y₂)
    (hpoint : ∀ P, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (G₁ P).val ≫ f.hom =
      (G₂ (w P)).val)
    (γ : Gal(κ/k)) (P : Sκ ⟶ Over.mk p₁) :
    (G₁ P).val ≫ (coefficientBaseChangeIso k κ p₁ γ).hom ≫ f.hom =
      (G₁ P).val ≫ f.hom ≫ (coefficientBaseChangeIso k κ p₂ γ).hom := by
  let S := Scheme.Spec.mapIso σ.toCommRingCatIso.op
  let B := Scheme.Spec.mapIso γ.toRingEquiv.toCommRingCatIso.op
  let θ₁ := coefficientBaseChangeIso k κ p₁ γ
  let θ₂ := coefficientBaseChangeIso k κ p₂ γ
  let b := originalPointCoefficientMap γ
  have hcomm : S.hom ≫ B.inv = B.inv ≫ S.hom := by
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom γ.symm.toRingHom) =
      Spec.map (CommRingCat.ofHom γ.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom σ.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg (fun r : κ →+* κ => Spec.map (CommRingCat.ofHom r))
    exact RingHom.ext (GaloisCohomology.ringEquiv_commutes_galois_of_finite_base k κ σ γ.symm)
  have h₁ : (G₁ (b ≫ P)).val = B.inv ≫ (G₁ P).val ≫ θ₁.hom :=
    originalGeometricRationalPointEquiv_coefficient k κ p₁ γ P
  have h₂ : (G₂ (b ≫ w P)).val = B.inv ≫ (G₂ (w P)).val ≫ θ₂.hom :=
    originalGeometricRationalPointEquiv_coefficient k κ p₂ γ (w P)
  apply (Iso.cancel_iso_hom_left (S ≪≫ B.symm) _ _).mp
  calc
    (S.hom ≫ B.inv) ≫ (G₁ P).val ≫ θ₁.hom ≫ f.hom =
        S.hom ≫ (G₁ (b ≫ P)).val ≫ f.hom := by rw [h₁]; simp only [Category.assoc]
    _ = (G₂ (w (b ≫ P))).val := hpoint _
    _ = (G₂ (b ≫ w P)).val := congrArg (fun Q => (G₂ Q).val) (hw γ P)
    _ = B.inv ≫ (G₂ (w P)).val ≫ θ₂.hom := h₂
    _ = (S.hom ≫ B.inv) ≫ (G₁ P).val ≫ f.hom ≫ θ₂.hom := by
      rw [hcomm, ← hpoint P]
      simp only [Category.assoc]
      rfl

end EtaleFundamentalGroups.Tame
