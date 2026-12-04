/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PointedOriginalClosedTameKernel
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.CompactificationIso

/-! # The native completed closed tame group and the original arithmetic kernel -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.WeightFiltration

/-- The completed closed tame quotient at the specified point identifies
with the geometric kernel of the original residue arithmetic tame group.
The map on étale representatives is the original coefficient projection. -/
theorem exists_completedClosedTameKernel_of_markedResidueSquare
    (k κ : Type) [Field k] [Field κ] [IsAlgClosed κ] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ]
    {C U D W : Scheme} [IsIntegral C] [IsIntegral U] [IsIntegral D] [IsIntegral W]
    [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (i : U ⟶ C) [IsOpenImmersion i]
    (d : D ⟶ Spec (.of κ)) [SmoothOfRelativeDimension 1 d] (j : W ⟶ D) [IsOpenImmersion j] :
    let β := Spec.algebraMap k κ
    let Z := pullback c β
    let V := pullback β (i ≫ c)
    let v := pullback.snd β (i ≫ c)
    let j₀ := coefficientModelMap β c i ≫ (pullbackSymmetry β c).hom
    ∀ (E : D ≅ Z) (J : W ≅ V),
      E.hom ≫ pullback.snd c β = d → J.hom ≫ j₀ = j ≫ E.hom →
    ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ W),
    let y := x ≫ J.hom
    ∃ B : π₁ᵗ(d, j, x) ≃ₜ* (tameArithmeticProjection k κ c i (y ≫ v)).ker,
      ∀ g, (B (tameProjection d j x g)).val =
        tameProjection c i (y ≫ v) (fundamentalGroupHom v y (fundamentalGroupHom J.hom x g)) := by
  intro β Z V v j₀ E J hE hJ Ω hΩ hSep x y
  let z := pullback.snd c β
  let : IsIntegral Z := isIntegral_pullback_Spec_field k c β
  let : SmoothOfRelativeDimension 1 z :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c β))
  obtain ⟨A, hA⟩ := exists_tameEquiv_of_compactificationIso d z j E hE x
  obtain ⟨B, hB⟩ := exists_pointedOriginalClosedTameKernel_of_openComparison k κ c i
    (j ≫ E.hom) J hJ x
  exact ⟨A.trans B, fun g => (congrArg (fun t => (B t).val) (hA g)).trans (hB g)⟩

end AnabelianGeometry.WeightFiltration
