/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameMarkedGeometricMixed
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalClosedGeometricTameComparison

/-! # The original tame residue kernel at a specified completed closed point -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame ProCGroups

namespace AnabelianGeometry.WeightFiltration

/-- An isomorphism of completed and original open charts in the same residue
compactification identifies their tame groups at the specified geometric point. -/
theorem exists_pointedOriginalClosedGeometricTameEquiv_of_openComparison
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
    ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ W),
    let y := x ≫ J.hom
    ∃ E : π₁ᵗ(d, j, x) ≃ₜ* π₁ᵗ(d, j₀, y),
      ∀ g, E (tameProjection d j x g) =
        tameProjection d j₀ y (fundamentalGroupHom J.hom x g) := by
  intro β Z V d j₀ j hj J hJ Ω hΩ hSep x y
  let : IsIntegral Z := isIntegral_pullback_Spec_field k c β
  let : IsIntegral V := originalGeometricOpen_isIntegral k κ c i
  let : IsOpenImmersion (coefficientModelMap β c i) :=
    originalGeometricOpen_isOpenImmersion k κ c i
  let : IsOpenImmersion j₀ := inferInstanceAs
    (IsOpenImmersion (coefficientModelMap β c i ≫ (pullbackSymmetry β c).hom))
  let : SmoothOfRelativeDimension 1 d :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c β))
  let x₀ := W.genericExtensionMorphism (SeparableClosure W.functionField)
  let y₀ := x₀ ≫ J.hom
  obtain ⟨E₀, hE₀⟩ :=
    exists_originalClosedGeometricTameEquiv_of_openComparison k κ c i j J hJ
  obtain ⟨t⟩ := nonempty_fiber_iso x₀ x
  let s := (pullbackFiberIso J.hom x₀).symm ≪≫
    Functor.isoWhiskerLeft (FiniteEtale.pullback J.hom) t ≪≫ pullbackFiberIso J.hom x
  let A := tameBasepointChange d j t
  let B := tameBasepointChange d j₀ s
  refine ⟨A.symm.trans (E₀.trans B), ?_⟩
  intro g
  obtain ⟨g₀, rfl⟩ := (continuousConjAut t).surjective g
  have hE (g : π₁ᵉᵗ(x₀)) : E₀ (tameProjection d j x₀ g) =
      tameProjection d j₀ y₀ (fundamentalGroupHom J.hom x₀ g) := hE₀ g
  change B (E₀ (A.symm (tameProjection d j x (continuousConjAut t g₀)))) =
    tameProjection d j₀ y (fundamentalGroupHom J.hom x (continuousConjAut t g₀))
  rw [← tameBasepointChange_projection d j t g₀, A.symm_apply_apply, hE,
    tameBasepointChange_projection d j₀ s]
  exact congrArg (tameProjection d j₀ y) (fundamentalGroupHom_conjAut J.hom x₀ x t g₀)

/-- The original arithmetic residue kernel at the image of a specified
completed closed point is the completed geometric tame group. The equivalence
is evaluated by the actual coefficient projection on étale representatives. -/
theorem exists_pointedOriginalClosedTameKernel_of_openComparison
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
    let v := pullback.snd β (i ≫ c)
    let j₀ := coefficientModelMap β c i ≫ (pullbackSymmetry β c).hom
    ∀ (j : W ⟶ Z) [IsOpenImmersion j] (J : W ≅ V), J.hom ≫ j₀ = j →
    ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ W),
    let y := x ≫ J.hom
    ∃ E : π₁ᵗ(d, j, x) ≃ₜ* (tameArithmeticProjection k κ c i (y ≫ v)).ker,
      ∀ g, (E (tameProjection d j x g)).val =
        tameProjection c i (y ≫ v) (fundamentalGroupHom v y (fundamentalGroupHom J.hom x g)) := by
  intro β Z V d v j₀ j hj J hJ Ω hΩ hSep x y
  let : IsIntegral Z := isIntegral_pullback_Spec_field k c β
  let : IsIntegral V := originalGeometricOpen_isIntegral k κ c i
  let : IsOpenImmersion (coefficientModelMap β c i) :=
    originalGeometricOpen_isOpenImmersion k κ c i
  let : IsOpenImmersion j₀ := inferInstanceAs
    (IsOpenImmersion (coefficientModelMap β c i ≫ (pullbackSymmetry β c).hom))
  let : SmoothOfRelativeDimension 1 d :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c β))
  obtain ⟨A, hA⟩ :=
    exists_pointedOriginalClosedGeometricTameEquiv_of_openComparison k κ c i j J hJ x
  rcases CharP.exists' k with hzero | ⟨p, hp, hchar⟩
  · let : CharZero k := hzero
    let : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
    let B := tameArithmeticGeometricKernelEquivOfCharZero k κ c i y
    let q := tameProjectionEquivOfCharZero d j₀ y
    refine ⟨A.trans (q.symm.trans B), fun g => ?_⟩
    change (B (q.symm (A (tameProjection d j x g)))).val = _
    rw [hA, ← tameProjectionEquivOfCharZero_apply, q.symm_apply_apply]
    change tameProjectionEquivOfCharZero c i (y ≫ v)
      (geometricFundamentalGroupKernelEquiv k κ U (i ≫ c) y
        (fundamentalGroupHom J.hom x g)).val = _
    rw [geometricFundamentalGroupKernelEquiv_apply, tameProjectionEquivOfCharZero_apply]
  · let : Fact p.Prime := hp
    let : CharP k p := hchar
    obtain ⟨B, hB⟩ := exists_literalGeometricTameArithmeticKernelEquiv_at k κ c i p y
    exact ⟨A.trans B, fun g =>
      (congrArg (fun n => (B n).val) (hA g)).trans (hB (fundamentalGroupHom J.hom x g))⟩

end AnabelianGeometry.WeightFiltration
