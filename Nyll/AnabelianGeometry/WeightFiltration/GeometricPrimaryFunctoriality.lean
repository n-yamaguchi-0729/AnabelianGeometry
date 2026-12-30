module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PrimeToCharInertiaKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricAbelianGaloisAction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricKernelNaturality

/-! # Transport of the actual primary Galois action along geometric and arithmetic maps -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups
open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace AlgebraicGeometry.FiniteEtale

universe u

section OneCurve

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k))
    [ConnectedSpace (Limits.pullback (Spec.algebraMap k κ) f : Scheme)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k κ) f)
    (p : ℕ) [Fact p.Prime]

local notation "x" => y ≫ Limits.pullback.snd (Spec.algebraMap k κ) f
local notation "π" => arithmeticFundamentalGroupHom k κ f x
local notation "ι" => fundamentalGroupHom (Limits.pullback.snd (Spec.algebraMap k κ) f) y

/-- The actual Galois action induced on the primary abelian geometric group. -/
def geometricPrimaryGaloisAut (s : Gal(κ/k)) :
    AbelianProPQuotient p (π₁ᵉᵗ(y)) ≃ₜ* AbelianProPQuotient p (π₁ᵉᵗ(y)) :=
  residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p)
    (geometricAbelianGaloisContinuousAut k κ X f y s)

/-- The primary action on geometric representatives uses their actual
arithmetic conjugation relation. -/
theorem geometricPrimaryGaloisAut_mk_of_conjugate
    (a : π₁ᵉᵗ(x)) (d e : π₁ᵉᵗ(y)) (h : ι e = a * ι d * a⁻¹) :
    geometricPrimaryGaloisAut k κ f y p (π a) (AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) d) =
      AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) e :=
  congrArg (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p)
    (TopologicalAbelianization (π₁ᵉᵗ(y)))))
    (geometricAbelianGaloisAction_mk_of_conjugate k κ X f y a d e h)

/-- Multiplication of Galois labels acts by composition on the actual primary group. -/
theorem geometricPrimaryGaloisAut_mul (s t : Gal(κ/k)) (v : AbelianProPQuotient p (π₁ᵉᵗ(y))) :
    geometricPrimaryGaloisAut k κ f y p (s * t) v =
      geometricPrimaryGaloisAut k κ f y p s (geometricPrimaryGaloisAut k κ f y p t v) := by
  let K := proCResidualCore (FiniteGroupClass.pGroup p) (TopologicalAbelianization (π₁ᵉᵗ(y)))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K v
  change QuotientGroup.mk' K (geometricAbelianGaloisAction k κ X f y (s * t) g) =
    QuotientGroup.mk' K (geometricAbelianGaloisAction k κ X f y s
      (geometricAbelianGaloisAction k κ X f y t g))
  rw [map_mul]
  rfl

end OneCurve

section Compactification

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    (j : X ⟶ Y) (f : Y ⟶ Spec (.of k))
    [ConnectedSpace (Limits.pullback (Spec.algebraMap k κ) (j ≫ f) : Scheme)]
    [ConnectedSpace (Limits.pullback (Spec.algebraMap k κ) f : Scheme)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k κ) (j ≫ f))
    (p : ℕ) [Fact p.Prime]

local notation "J" => coefficientModelMap (Spec.algebraMap k κ) f j
local notation "g" => AbelianProPQuotient.map p (fundamentalGroupHom J y)
local notation "A" => TopologicalAbelianization (π₁ᵉᵗ(y))
local notation "B" => TopologicalAbelianization (π₁ᵉᵗ(y ≫ J))

/-- The actual map to the compactification respects the primary Galois action. -/
theorem geometricPrimaryGaloisAut_baseChange (s : Gal(κ/k)) (v : AbelianProPQuotient p (π₁ᵉᵗ(y))) :
    g (geometricPrimaryGaloisAut k κ (j ≫ f) y p s v) =
      geometricPrimaryGaloisAut k κ f (y ≫ J) p s (g v) := by
  let KA := proCResidualCore (FiniteGroupClass.pGroup p) A
  let KB := proCResidualCore (FiniteGroupClass.pGroup p) B
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective KA v
  have h := geometricAbelianGaloisAction_baseChange_map k κ j f y s a
  exact congrArg (QuotientGroup.mk' KB) h

/-- The arithmetic action fixes the original primary compactification kernel as a subgroup. -/
theorem geometricPrimaryGaloisAut_mem_compactificationKernel
    (s : Gal(κ/k)) (v : AbelianProPQuotient p (π₁ᵉᵗ(y))) :
    g (geometricPrimaryGaloisAut k κ (j ≫ f) y p s v) = 1 ↔ g v = 1 := by
  rw [geometricPrimaryGaloisAut_baseChange]
  constructor
  · intro h
    exact (geometricPrimaryGaloisAut k κ f (y ≫ J) p s).injective (h.trans (map_one _).symm)
  · intro h
    rw [h, map_one]

end Compactification

section Comparison

variable (k₁ k₂ κ : Type u) [Field k₁] [Field k₂] [Field κ]
    [Algebra k₁ κ] [Algebra k₂ κ] [IsSepClosure k₁ κ] [IsSepClosure k₂ κ]
    {X₁ X₂ : Scheme.{u}} [CompactSpace X₁] [QuasiSeparatedSpace X₁]
    [CompactSpace X₂] [QuasiSeparatedSpace X₂]
    (f₁ : X₁ ⟶ Spec (.of k₁)) (f₂ : X₂ ⟶ Spec (.of k₂))
    [ConnectedSpace (Limits.pullback (Spec.algebraMap k₁ κ) f₁ : Scheme)]
    [ConnectedSpace (Limits.pullback (Spec.algebraMap k₂ κ) f₂ : Scheme)]
    {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (y₁ : Spec (.of Ω₁) ⟶ Limits.pullback (Spec.algebraMap k₁ κ) f₁)
    (y₂ : Spec (.of Ω₂) ⟶ Limits.pullback (Spec.algebraMap k₂ κ) f₂)

local notation "x₁" => y₁ ≫ Limits.pullback.snd (Spec.algebraMap k₁ κ) f₁
local notation "x₂" => y₂ ≫ Limits.pullback.snd (Spec.algebraMap k₂ κ) f₂
local notation "π₁" => arithmeticFundamentalGroupHom k₁ κ f₁ x₁
local notation "π₂" => arithmeticFundamentalGroupHom k₂ κ f₂ x₂
local notation "ι₁" => fundamentalGroupHom (Limits.pullback.snd (Spec.algebraMap k₁ κ) f₁) y₁
local notation "ι₂" => fundamentalGroupHom (Limits.pullback.snd (Spec.algebraMap k₂ κ) f₂) y₂

/-- Compatibility of the actual geometric and arithmetic maps gives
naturality of the primary action under the specified Galois labels. -/
theorem geometricPrimaryGaloisAut_natural_of_labels
    (F : π₁ᵉᵗ(x₁) →ₜ* π₁ᵉᵗ(x₂)) (G : π₁ᵉᵗ(y₁) →ₜ* π₁ᵉᵗ(y₂))
    (h : ∀ v, ι₂ (G v) = F (ι₁ v))
    (r : Gal(κ/k₁) → Gal(κ/k₂)) (hr : ∀ v, π₂ (F v) = r (π₁ v))
    (p : ℕ) [Fact p.Prime] (s : Gal(κ/k₁)) (a : AbelianProPQuotient p (π₁ᵉᵗ(y₁))) :
    AbelianProPQuotient.map p G (geometricPrimaryGaloisAut k₁ κ f₁ y₁ p s a) =
      geometricPrimaryGaloisAut k₂ κ f₂ y₂ p (r s) (AbelianProPQuotient.map p G a) := by
  obtain ⟨g, hg⟩ := (arithmetic_exactSequence_of_isSepClosure k₁ κ X₁ f₁ y₁).2.1 s
  obtain ⟨d, rfl⟩ := AbelianProPQuotient.surjective_mk p (π₁ᵉᵗ(y₁)) a
  let T := geometricFundamentalGroupKernelEquiv k₁ κ X₁ f₁ y₁
  let t := Subgroup.conjNormalContinuousMulEquiv (π₁).toMonoidHom.ker g (T d)
  let e := T.symm t
  have he : ι₁ e = g * ι₁ d * g⁻¹ := congrArg Subtype.val (T.apply_symm_apply t)
  have hm₁ := geometricPrimaryGaloisAut_mk_of_conjugate k₁ κ f₁ y₁ p g d e he
  have h₂ : ι₂ (G e) = F g * ι₂ (G d) * (F g)⁻¹ := by
    rw [h, h, he, map_mul, map_mul, map_inv]
  have hm₂ := geometricPrimaryGaloisAut_mk_of_conjugate k₂ κ f₂ y₂ p
    (F g) (G d) (G e) h₂
  rw [hr, hg] at hm₂
  rw [hg] at hm₁
  rw [hm₁, AbelianProPQuotient.map_apply_mk, AbelianProPQuotient.map_apply_mk, hm₂]

end Comparison

end AlgebraicGeometry.FiniteEtale
