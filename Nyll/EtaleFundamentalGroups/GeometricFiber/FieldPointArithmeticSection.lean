/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFieldExtensionConjugacy
public import Nyll.EtaleFundamentalGroups.Inertia.RationalCuspArithmeticNormalizer

/-!
# The original arithmetic label of an actual field-point map

An actual point over a finite extension gives its original field-source
Galois map, transported by a specified comparison of geometric fibres.
Its arithmetic label is the literal restriction from that extension.
No marking comparison is supplied separately from that same point map.

At a rational point, two comparisons differ by one fixed element of the
original geometric kernel on the entire section. The arithmetic component
of the ordinary comparison conjugator is removed using this same point
section. For a closed point over a larger residue field this assertion is
made only after working over that residue field, where the point is rational.

This file does not assert membership of the transported point section in a
specified normalization decomposition image. That comparison remains a
separate geometric input to the local Artin identification.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry

namespace AlgebraicGeometry.FiniteEtale

/-- The original Galois map of the specified field-valued point, transported
by the specified comparison of geometric fibres. -/
noncomputable def repointedFieldPointGaloisHom
    (E κ : Type u) [Field E] [Field κ] [Algebra E κ]
    [IsSepClosure E κ] [IsSepClosed κ]
    {X : Scheme.{u}} [IsIntegral X] (x : Spec (.of E) ⟶ X)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ X)
    (t : fiber (ξ E κ ≫ x) ≅ fiber y) : Gal(κ/E) →ₜ* π₁ᵉᵗ(y) :=
  (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
    (fieldSourceAbsoluteGaloisHom E κ x)

/-- Over a finite base, the actual point map has its literal arithmetic
restriction at every choice of geometric fibre comparison. -/
theorem repointedFieldPointGaloisHom_arithmetic
    (k E κ : Type u) [Field k] [Finite k] [Field E] [Field κ]
    [Algebra k E] [Algebra k κ] [Algebra E κ] [IsScalarTower k E κ]
    [IsSepClosure k κ] [IsSepClosure E κ] [IsSepClosed κ]
    {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) (x : Spec (.of E) ⟶ X)
    (hx : x ≫ f = ξ k E)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ X)
    (t : fiber (ξ E κ ≫ x) ≅ fiber y) (σ : Gal(κ/E)) :
    arithmeticFundamentalGroupHom k κ f y
      (repointedFieldPointGaloisHom E κ x y t σ) = σ.restrictScalars k := by
  change arithmeticFundamentalGroupHom k κ f y
    (continuousConjAut t (fieldSourceAbsoluteGaloisHom E κ x σ)) = _
  rw [arithmeticFundamentalGroupHom_fiberIso_of_finite_base k κ f
    (ξ E κ ≫ x) y t]
  have hbase : (ξ E κ ≫ x) ≫ f = ξ k κ := by
    rw [Category.assoc, hx]
    rw [← Spec.map_comp]
    exact congrArg (fun h : k →+* κ => Spec.map (CommRingCat.ofHom h))
      (IsScalarTower.algebraMap_eq k E κ).symm
  obtain ⟨α, hα⟩ := exists_fieldSource_arithmetic_restriction_label k E κ κ f x hbase
  have hself : (σ.restrictScalars k).restrictNormal κ = σ.restrictScalars k := by
    apply AlgEquiv.ext
    intro z
    exact (σ.restrictScalars k).restrictNormal_commutes κ z
  rw [hα σ, hself]
  exact GaloisCohomology.galois_conjugation_eq_of_finite_base k κ α (σ.restrictScalars k)

/-- At a rational point the two actual transported sections differ by
one fixed geometric inner automorphism, simultaneously for every Galois
element. No conjugator or section-splitting equation is an input. -/
theorem repointedRationalPointGaloisHom_geometric_conjugate
    (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
    [IsSepClosure k κ] [IsSepClosed κ]
    {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) (x : Spec (.of k) ⟶ X)
    (hx : x ≫ f = 𝟙 (Spec (.of k)))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ X)
    (t₁ t₂ : fiber (ξ k κ ≫ x) ≅ fiber y) :
    ∃ δ : π₁ᵉᵗ(y),
      δ ∈ (arithmeticFundamentalGroupHom k κ f y).toMonoidHom.ker ∧
        ∀ σ : Gal(κ/k),
          repointedFieldPointGaloisHom k κ x y t₂ σ =
            δ * repointedFieldPointGaloisHom k κ x y t₁ σ * δ⁻¹ := by
  let π := arithmeticFundamentalGroupHom k κ f y
  let s := repointedFieldPointGaloisHom k κ x y t₁
  let c : π₁ᵉᵗ(y) := Aut.of (t₁.symm ≪≫ t₂)
  have hx' : x ≫ f = ξ k k := by
    change x ≫ f = Spec.map (𝟙 (CommRingCat.of k))
    rw [Spec.map_id]
    exact hx
  have hs (σ : Gal(κ/k)) : π (s σ) = σ := by
    have h := repointedFieldPointGaloisHom_arithmetic k k κ f x hx' y t₁ σ
    have hself : σ.restrictScalars k = σ := by
      apply AlgEquiv.ext
      intro z
      rfl
    exact h.trans hself
  let a : Gal(κ/k) := π c
  let b : π₁ᵉᵗ(y) := s a
  let δ : π₁ᵉᵗ(y) := c * b⁻¹
  have hδ : δ ∈ π.toMonoidHom.ker := by
    change π (c * (s a)⁻¹) = 1
    rw [map_mul, map_inv, hs]
    exact mul_inv_cancel (π c)
  refine ⟨δ, hδ, ?_⟩
  intro σ
  have hcomparison : repointedFieldPointGaloisHom k κ x y t₂ σ =
      c * s σ * c⁻¹ :=
    continuousConjAut_eq_conj t₁ t₂ (fieldSourceAbsoluteGaloisHom k κ x σ)
  have hcomm : b * s σ = s σ * b := by
    change s a * s σ = s σ * s a
    rw [← map_mul, ← map_mul]
    exact congrArg s (GaloisCohomology.galois_mul_comm_of_finite_base k κ a σ)
  have hcentral : b⁻¹ * s σ * b = s σ := by
    rw [mul_assoc, ← hcomm, inv_mul_cancel_left]
  have hcorrect : δ * s σ * δ⁻¹ = c * s σ * c⁻¹ := by
    change (c * b⁻¹) * s σ * (c * b⁻¹)⁻¹ = c * s σ * c⁻¹
    rw [mul_inv_rev, inv_inv]
    calc
      (c * b⁻¹) * s σ * (b * c⁻¹) = c * (b⁻¹ * s σ * b) * c⁻¹ := by
        simp only [mul_assoc]
      _ = c * s σ * c⁻¹ := by rw [hcentral]
  exact hcomparison.trans hcorrect.symm

end AlgebraicGeometry.FiniteEtale
