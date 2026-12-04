/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassGenus
public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassRationalBoundaryCompactification
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.GenusOneCurveEtale
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.DiscriminantMinusTwentyIsogenyModels
public import Nyll.AnabelianGeometry.WeightFiltration.SinglePunctureFiniteEtaleAbelianComparison

/-! # The geometric abelianizations of the discriminant −20 affine curves -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve CategoryTheory CategoryTheory.Limits
open NeronModelInfra ProCGroups.Abelian AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.PuncturedElliptic

/-- The literal discriminant −20 affine equations have equivariantly
isomorphic geometric abelianizations. The maps of degrees two and three
are the proper extensions of the given Weierstrass coordinate formulas. -/
theorem exists_discriminantMinusTwenty_geometricAbelianEquiv
    (k K : Type) [Field k] [CharZero k] [Field K] [IsAlgClosed K] [CharZero K]
    [Algebra k K] [IsSepClosure k K] {b u : k}
    (hb : b ^ 4 - 20 * b ^ 3 + 182 * b ^ 2 - 180 * b + 81 = 0)
    (hu : u ^ 2 = discriminantMinusTwentyScale b) :
    let W := discriminantMinusTwentySource b
    let V := discriminantMinusTwentyTarget b
    let β := Spec.algebraMap k K
    let X := pullback β W.affineSchemeToBase
    let Y := pullback β V.affineSchemeToBase
    let : IsIntegral X := IsIntegral.of_isIso (W.affineSchemeBaseChangeIso (K := K)).inv
    let : IsIntegral Y := IsIntegral.of_isIso (V.affineSchemeBaseChangeIso (K := K)).inv
    ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω]
      (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y),
    x ≫ pullback.fst β W.affineSchemeToBase = y ≫ pullback.fst β V.affineSchemeToBase →
    ∃ E : TopologicalAbelianization (π₁ᵉᵗ(x)) ≃ₜ* TopologicalAbelianization (π₁ᵉᵗ(y)),
      ∀ (σ : Gal(K/k)) (z : TopologicalAbelianization (π₁ᵉᵗ(x))),
        E (geometricAbelianGaloisAction k K W.affineScheme W.affineSchemeToBase x σ z) =
          geometricAbelianGaloisAction k K V.affineScheme V.affineSchemeToBase y σ (E z) := by
  intro W V β X Y hX hY
  let : W.IsElliptic := discriminantMinusTwentySource_isElliptic hb
  let : V.IsElliptic := discriminantMinusTwentyTarget_isElliptic hb
  let : Algebra k W.toAffine.FunctionField := W.toAffine.functionFieldAlgebra
  let : Algebra k V.toAffine.FunctionField := V.toAffine.functionFieldAlgebra
  have hW₁ : W.a₁ = 0 := rfl
  have hW₃ : W.a₃ = 0 := rfl
  have hV₁ : V.a₁ = 0 := rfl
  have hV₃ : V.a₃ = 0 := rfl
  obtain ⟨M, i, s, hI, hi, _, hs, hBoundaryI, hGeomM, _⟩ :=
    W.exists_affineScheme_smoothProper_rationalBoundary hW₁ hW₃
  obtain ⟨N, j, t, hJ, hj, _, ht, hBoundaryJ, hGeomN, _⟩ :=
    V.exists_affineScheme_smoothProper_rationalBoundary hV₁ hV₃
  let : IsOpenImmersion i := hI
  let : IsOpenImmersion j := hJ
  let : IsIntegral M.C := M.isIntegral
  let : IsIntegral N.C := N.isIntegral
  let : IsProper M.toBase := M.isProper
  let : IsProper N.toBase := N.isProper
  let : SmoothOfRelativeDimension 1 M.toBase := M.smooth
  let : SmoothOfRelativeDimension 1 N.toBase := N.smooth
  let : GeometricallyIntegral M.toBase := hGeomM
  let : GeometricallyIntegral N.toBase := hGeomN
  have hGenM := W.geometricGenus_compactification_eq_one hW₁ hW₃ M.toBase i hi
  have hGenN := V.geometricGenus_compactification_eq_one hV₁ hV₃ N.toBase j hj
  obtain ⟨_, a₂, _, _, _, ha₂, hFinite₂, hFlat₂, hLfp₂, hdeg₂, _⟩ :=
    exists_discriminantMinusTwentyTwoModelMap hb M N
  obtain ⟨_, a₃, _, _, _, ha₃, hFinite₃, hFlat₃, hLfp₃, hdeg₃, _⟩ :=
    exists_discriminantMinusTwentyThreeModelMap hb hu M N
  let : IsFinite a₂ := hFinite₂
  let : IsFinite a₃ := hFinite₃
  let : Flat a₂ := hFlat₂
  let : Flat a₃ := hFlat₃
  let : LocallyOfFinitePresentation a₂ := hLfp₂
  let : LocallyOfFinitePresentation a₃ := hLfp₃
  let : Surjective a₂ := (a₂.one_le_finrank_iff_surjective).mp
    (fun p => (hdeg₂ p).symm ▸ (by decide : 1 ≤ 2))
  let : Surjective a₃ := (a₃.one_le_finrank_iff_surjective).mp
    (fun p => (hdeg₃ p).symm ▸ (by decide : 1 ≤ 3))
  let : Etale a₂ := finiteFlat_etale_of_geometricGenus_eq_one M.toBase N.toBase a₂ ha₂ hGenM hGenN
  let : Etale a₃ := finiteFlat_etale_of_geometricGenus_eq_one M.toBase N.toBase a₃ ha₃ hGenM hGenN
  let : IsFiniteEtale a₂ := ⟨⟩
  let : IsFiniteEtale a₃ := ⟨⟩
  let ε₁ : SchemeHomOver (𝟙 (Spec (.of k))) M.toBase := ⟨s, hs⟩
  let ε₂ : SchemeHomOver (𝟙 (Spec (.of k))) N.toBase := ⟨t, ht⟩
  have h₁ : (Set.range i)ᶜ = {ε₁.val (IsLocalRing.closedPoint k)} :=
    hBoundaryI.trans (Set.range_eq_singleton
      (fun q => congrArg s (Subsingleton.elim q (IsLocalRing.closedPoint k))))
  have h₂ : (Set.range j)ᶜ = {ε₂.val (IsLocalRing.closedPoint k)} :=
    hBoundaryJ.trans (Set.range_eq_singleton
      (fun q => congrArg t (Subsingleton.elim q (IsLocalRing.closedPoint k))))
  let Z := pullback β N.toBase
  let cZ := pullback.fst β N.toBase
  let : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral (f := N.toBase) β
    (pullback.snd β N.toBase) cZ (IsPullback.of_hasPullback β N.toBase).flip
  let _ : Algebra K Z.functionField := (baseToFunctionField cZ).toAlgebra
  let e := V.compactificationFunctionFieldBaseChangeEquiv (K := K) N.toBase j hj
  have hGenZ : genusFF K Z.functionField = 1 := (genusFF_eq_of_algEquiv e).trans
    ((V.geometricGenus_eq_genusFF_of_affineScheme_openImmersion (K := K) N.toBase j hj).symm.trans
      hGenN)
  have hCompare : ∀ (f : W.affineScheme ⟶ Spec (.of k)) (g : V.affineScheme ⟶ Spec (.of k)),
      i ≫ M.toBase = f → j ≫ N.toBase = g →
      ∀ [ConnectedSpace (pullback β f : Scheme)] [ConnectedSpace (pullback β g : Scheme)]
        {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ pullback β f)
        (y : Spec (.of Ω) ⟶ pullback β g),
      x ≫ pullback.fst β f = y ≫ pullback.fst β g →
      ∃ E : TopologicalAbelianization (π₁ᵉᵗ(x)) ≃ₜ* TopologicalAbelianization (π₁ᵉᵗ(y)),
        ∀ (σ : Gal(K/k)) (z : TopologicalAbelianization (π₁ᵉᵗ(x))),
          E (geometricAbelianGaloisAction k K W.affineScheme f x σ z) =
            geometricAbelianGaloisAction k K V.affineScheme g y σ (E z) := by
    intro f g hf hg hCon₁ hCon₂ Ω hΩ hClosed x y hxy
    subst f
    subst g
    exact exists_singlePuncture_geometricAbelianEquiv_of_proper_finiteEtale_two_and_three
      k K M.toBase N.toBase a₂ a₃ ha₂ ha₃ hdeg₂ hdeg₃ ε₁ ε₂ i j h₁ h₂ hGenZ x y hxy
  intro Ω hΩ hClosed x y hxy
  exact hCompare W.affineSchemeToBase V.affineSchemeToBase hi hj (Ω := Ω) x y hxy

end AnabelianGeometry.PuncturedElliptic
