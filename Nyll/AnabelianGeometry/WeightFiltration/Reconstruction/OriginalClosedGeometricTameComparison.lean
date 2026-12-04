/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.LiteralGeometricTameAtPoint
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ClosedNativeTameKernel

/-! # The original geometric closed tame group of a completed open chart -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.WeightFiltration

/-- A closed open chart from the completed model, presented inside the
original geometric compactification, gives the original tame group in any
residue characteristic. The comparison preserves the actual pointed étale
representatives. -/
theorem exists_originalClosedGeometricTameEquiv_of_openComparison
    (k κ : Type) [Field k] [Field κ] [IsAlgClosed κ] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ]
    {C U W : Scheme} [IsIntegral C] [IsIntegral U] [IsIntegral W]
    [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (i : U ⟶ C) [IsOpenImmersion i] :
    let β := Spec.algebraMap k κ
    let Z := pullback c β
    let V := pullback β (i ≫ c)
    let d := pullback.snd c β
    let j₀ := coefficientModelMap β c i ≫ (pullbackSymmetry β c).hom
    ∀ (j : W ⟶ Z) [IsOpenImmersion j] (J : W ≅ V), J.hom ≫ j₀ = j →
    let Ω := SeparableClosure W.functionField
    let x := W.genericExtensionMorphism Ω
    let y := x ≫ J.hom
    ∃ A : π₁ᵗ(d, j, x) ≃ₜ* π₁ᵗ(d, j₀, y),
      ∀ v : π₁ᵉᵗ(x), A (tameProjection d j x v) =
        tameProjection d j₀ y (fundamentalGroupHom J.hom x v) := by
  intro β Z V d j₀ j hj J hJ Ω x y
  let : IsIntegral Z := isIntegral_pullback_Spec_field k c β
  let : IsIntegral V := originalGeometricOpen_isIntegral k κ c i
  let : IsOpenImmersion (coefficientModelMap β c i) :=
    originalGeometricOpen_isOpenImmersion k κ c i
  let : IsOpenImmersion j₀ := inferInstanceAs
    (IsOpenImmersion (coefficientModelMap β c i ≫ (pullbackSymmetry β c).hom))
  let : SmoothOfRelativeDimension 1 d :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c β))
  rcases CharP.exists' k with hzero | ⟨p, hp, hchar⟩
  · let : CharZero k := hzero
    let : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
    let E := pointedFundamentalGroupEquivOfIso J x y rfl
    let a := tameProjectionEquivOfCharZero d j x
    let b := tameProjectionEquivOfCharZero d j₀ y
    refine ⟨a.symm.trans (E.trans b), fun v => ?_⟩
    change b (E (a.symm (a v))) = b (fundamentalGroupHom J.hom x v)
    exact congrArg b ((congrArg E (a.symm_apply_apply v)).trans
      (pointedFundamentalGroupEquivOfIso_apply J x y rfl v))
  · let : Fact p.Prime := hp
    let : CharP k p := hchar
    obtain ⟨hAlg, hSep, y', hy', A, _, hA⟩ :=
      exists_closedNativeTameKernel_of_openComparison k κ c i p j J hJ
    have hy : y' = y := hy'.symm
    subst y'
    obtain ⟨B, hB⟩ := exists_literalGeometricTameArithmeticKernelEquiv_at k κ c i p y
    refine ⟨A.trans B.symm, fun v => ?_⟩
    apply B.injective
    change B (B.symm (A (tameProjection d j x v))) =
      B (tameProjection d j₀ y (fundamentalGroupHom J.hom x v))
    rw [B.apply_symm_apply]
    apply Subtype.ext
    exact (hA v).trans (hB (fundamentalGroupHom J.hom x v)).symm

end AnabelianGeometry.WeightFiltration
