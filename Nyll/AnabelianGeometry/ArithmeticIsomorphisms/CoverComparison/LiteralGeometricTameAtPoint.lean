/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.LiteralGeometricTameAtGeneric
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceBasePointComparison
public import Nyll.ProCGroups.Abelian.ArithmeticPrimaryGeometricKernel

/-! # Literal tame geometric kernel at a chosen point of the coefficient extension -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open SchemeTheory EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.FiniteField ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

variable (k κ : Type) [Field k] [Field κ] [IsAlgClosed κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C U : Scheme} [IsIntegral C] [IsIntegral U] [CompactSpace U] [QuasiSeparatedSpace U]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] (i : U ⟶ C) [IsOpenImmersion i]
  [IsIntegral (pullback (Spec.algebraMap k κ) (i ≫ c) : Scheme)]

local notation "β" => Spec.algebraMap k κ
local notation "Y" => pullback β (i ≫ c)
local notation "Z" => pullback c β
local notation "u" => pullback.snd β (i ≫ c)
local notation "d" => pullback.snd c β
local notation "j" => coefficientModelMap β c i ≫ Iso.hom (pullbackSymmetry β c)

local instance openCoefficientChart : IsOpenImmersion j := by
  have : IsOpenImmersion (coefficientModelMap β c i) :=
    originalGeometricOpen_isOpenImmersion k κ c i
  infer_instance

local instance coefficientCompactificationIntegral : IsIntegral Z :=
  isIntegral_pullback_Spec_field β

/-- The literal geometric tame kernel comparison preserves the specified
point and the original étale representatives. -/
theorem exists_literalGeometricTameArithmeticKernelEquiv_at
    (p : ℕ) [Fact p.Prime] [CharP k p]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Y) :
    ∃ A : π₁ᵗ(d, j, x) ≃ₜ* (tameArithmeticProjection k κ c i (x ≫ u)).ker,
      ∀ g, (A (tameProjection d j x g)).val =
        tameProjection c i (x ≫ u) (fundamentalGroupHom u x g) := by
  let x₀ := (Y : Scheme).genericExtensionMorphism (SeparableClosure (Y : Scheme).functionField)
  obtain ⟨A₀, hA₀, _⟩ :=
    existsUnique_literalGeometricTameArithmeticKernelEquiv k κ c i p
      (Ω := SeparableClosure (Y : Scheme).functionField)
  let f := tameProjection d j x
  let g := geometricTameArithmeticProjection k κ c i x
  let f₀ := tameProjection d j x₀
  let π₀ := tameProjection c i (x₀ ≫ u)
  let π := tameProjection c i (x ≫ u)
  obtain ⟨t⟩ := nonempty_fiber_iso x₀ x
  let s := (pullbackFiberIso u x₀).symm ≪≫
    Functor.isoWhiskerLeft (FiniteEtale.pullback u) t ≪≫ pullbackFiberIso u x
  let T := continuousConjAut t
  let B := tameBasepointChange d j t
  let D := tameBasepointChange c i s
  have hker : f.toMonoidHom.ker = g.toMonoidHom.ker := by
    ext a
    obtain ⟨a₀, rfl⟩ := T.surjective a
    have hf : f (T a₀) = B (f₀ a₀) := (tameBasepointChange_projection d j t a₀).symm
    have hg : (g (T a₀)).val = D (A₀ (f₀ a₀)).val := by
      calc
        (g (T a₀)).val = π (fundamentalGroupHom u x (T a₀)) :=
          geometricTameArithmeticProjection_apply k κ c i x (T a₀)
        _ = π (continuousConjAut s (fundamentalGroupHom u x₀ a₀)) :=
          congrArg π (fundamentalGroupHom_conjAut u x₀ x t a₀).symm
        _ = D (π₀ (fundamentalGroupHom u x₀ a₀)) :=
          (tameBasepointChange_projection c i s _).symm
        _ = D (A₀ (f₀ a₀)).val := congrArg D (hA₀ a₀).symm
    change f (T a₀) = 1 ↔ g (T a₀) = 1
    constructor
    · intro hf1
      have hB : f₀ a₀ = 1 := B.injective (hf.symm.trans (hf1.trans (map_one B).symm))
      apply Subtype.ext
      exact hg.trans ((congrArg D (congrArg Subtype.val
        ((congrArg A₀ hB).trans (map_one A₀)))).trans (map_one D))
    · intro hg1
      have hD : (A₀ (f₀ a₀)).val = 1 := D.injective
        (hg.symm.trans ((congrArg Subtype.val hg1).trans (map_one D).symm))
      have hA : f₀ a₀ = 1 := A₀.injective ((Subtype.ext hD).trans (map_one A₀).symm)
      exact hf.trans ((congrArg B hA).trans (map_one B))
  have hf : Function.Surjective f := tameProjection_surjective d j x
  have hg : Function.Surjective g := geometricTameArithmeticProjection_surjective k κ c i x
  let e := continuousQuotientByKernelEquiv f hf
  let e' := continuousQuotientByKernelEquiv g hg
  let kfg := QuotientGroup.congrₜ f.toMonoidHom.ker g.toMonoidHom.ker
    (ContinuousMulEquiv.refl (π₁ᵉᵗ(x))) ((Subgroup.map_id _).trans hker)
  refine ⟨e.symm.trans (kfg.trans e'), fun a => ?_⟩
  have he : e (QuotientGroup.mk' f.toMonoidHom.ker a) = f a := rfl
  change (e' (kfg (e.symm (f a)))).val = _
  rw [← he, e.symm_apply_apply]
  exact geometricTameArithmeticProjection_apply k κ c i x a

end AnabelianGeometry.WeightFiltration
