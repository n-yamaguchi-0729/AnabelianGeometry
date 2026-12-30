/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.GeometricRationalPointPlace
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalOpenPointCoefficient
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricPointCoefficientSquare
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangeIso
public import Nyll.GaloisCohomology.Topology.FiniteFieldGaloisCentralizer
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Descent of a semilinear realization of the original geometric points -/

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

/-- Equality on the geometric points, together with equality on constants, proves
that the realizing isomorphism commutes with the actual deck automorphisms. -/
theorem geometricOpenIso_coefficient [Finite k] [IsAlgClosure k κ] [IsAlgClosed κ]
    [IsReduced (Y₁)] [LocallyOfFiniteType q₁] [LocallyOfFiniteType q₂] [IsSeparated q₂]
    (w : (Sκ ⟶ Over.mk p₁) ≃ (Sκ ⟶ Over.mk p₂))
    (hw : ∀ (γ : Gal(κ/k)) P, w (originalPointCoefficientMap γ ≫ P) =
      originalPointCoefficientMap γ ≫ w P)
    (σ : κ ≃+* κ) (f : Y₁ ≅ Y₂)
    (hbase : f.hom ≫ q₂ ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) = q₁)
    (hpoint : ∀ P, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (G₁ P).val ≫ f.hom =
      (G₂ (w P)).val)
    (γ : Gal(κ/k)) :
    (coefficientBaseChangeIso k κ p₁ γ).hom ≫ f.hom =
      f.hom ≫ (coefficientBaseChangeIso k κ p₂ γ).hom := by
  let θ₁ := coefficientBaseChangeIso k κ p₁ γ
  let θ₂ := coefficientBaseChangeIso k κ p₂ γ
  let S := Scheme.Spec.mapIso σ.toCommRingCatIso.op
  let b := Spec.map (CommRingCat.ofHom γ.toRingHom)
  have hθ₁ : θ₁.hom ≫ q₁ = q₁ ≫ b := coefficientBaseChangeIso_hom_fst k κ p₁ γ
  have hθ₂ : θ₂.hom ≫ q₂ = q₂ ≫ b := coefficientBaseChangeIso_hom_fst k κ p₂ γ
  have hf : f.hom ≫ q₂ = q₁ ≫ S.inv := by
    apply (Iso.eq_comp_inv S).2
    exact (Category.assoc f.hom q₂ S.hom).trans hbase
  have hcomm : b ≫ S.inv = S.inv ≫ b := by
    change Spec.map (CommRingCat.ofHom γ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom σ.symm.toRingHom) =
      Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom γ.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg (fun r : κ →+* κ => Spec.map (CommRingCat.ofHom r))
    exact RingHom.ext fun z =>
      (GaloisCohomology.ringEquiv_commutes_galois_of_finite_base k κ σ.symm γ z).symm
  have hbasecomp : (θ₁.hom ≫ f.hom) ≫ q₂ = (f.hom ≫ θ₂.hom) ≫ q₂ := by
    rw [Category.assoc, hf, ← Category.assoc, hθ₁, Category.assoc, hcomm,
      Category.assoc f.hom, hθ₂, ← Category.assoc f.hom, hf, Category.assoc]
  apply AlgebraicGeometry.ext_of_apply_eq q₂ Set.univ
    isOpen_univ.isLocallyClosed dense_univ ?_ hbasecomp
  intro x _ hx
  obtain ⟨P, hP⟩ := (G₁).surjective
    ⟨pointOfClosedPoint q₁ x hx, pointOfClosedPoint_comp q₁ x hx⟩
  have hQ : (G₁ P).val = pointOfClosedPoint q₁ x hx := congrArg Subtype.val hP
  have hs := geometricOpenIso_coefficient_on_points k κ p₁ p₂ w hw σ f hpoint γ P
  rw [hQ] at hs
  have heq := congrArg (fun a : Spec (.of κ) ⟶ Y₂ => a (IsLocalRing.closedPoint κ)) hs
  change (θ₁.hom ≫ f.hom) (pointOfClosedPoint q₁ x hx (IsLocalRing.closedPoint κ)) =
    (f.hom ≫ θ₂.hom) (pointOfClosedPoint q₁ x hx (IsLocalRing.closedPoint κ)) at heq
  have hmid := pointOfClosedPoint_apply q₁ x hx (IsLocalRing.closedPoint κ)
  exact (congrArg (θ₁.hom ≫ f.hom) hmid.symm).trans
    (heq.trans (congrArg (f.hom ≫ θ₂.hom) hmid))

end EtaleFundamentalGroups.Tame
