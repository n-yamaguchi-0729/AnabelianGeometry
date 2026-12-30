/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.Descent.AffineGeometricGaloisEquivariance
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.Descent.AffineGaloisDescent
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.Descent.GeometricAbelianCoverDescent
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.Descent.DescendedCoverAbelianAgreement

/-! # Descending the matched geometric cover action to the original affine curves -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open EtaleFundamentalGroups.Tame ProCGroups.Abelian
open AnabelianGeometry.FiniteField

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- The realized full abelian action of a matched normal geometric cover
descends to the original curves over the ground field. -/
theorem exists_originalAffineIso_of_matchedGeometricCoverAction
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    [_root_.IsGalois k K] [CharZero K] [IsAlgClosed K]
    {C X Y : Scheme} [IsIntegral C] [IsIntegral X] [IsIntegral Y] [IsAffine X] [IsAffine Y]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (j : X ⟶ C) [IsOpenImmersion j] (g : Y ⟶ Spec (.of k)) :
    let f := j ≫ c
    let b := Spec.algebraMap k K
    let U := (pullback b f : Scheme)
    let V := (pullback b g : Scheme)
    ∀ [IsIntegral U] [IsIntegral V]
      (M : TameGenericMarking k K f) (N : TameGenericMarking k K g),
    let Ω := SeparableClosure X.functionField
    let Λ := SeparableClosure Y.functionField
    let _ : Algebra U.functionField Ω := M.fieldAlgebra
    let _ : Algebra V.functionField Λ := N.fieldAlgebra
    let x := U.genericExtensionMorphism Ω
    let y := V.genericExtensionMorphism Λ
    ∀ [IsMulTorsionFree (TopologicalAbelianization π₁ᵉᵗ(y))]
      (F : TopologicalAbelianization π₁ᵉᵗ(x) →ₜ* TopologicalAbelianization π₁ᵉᵗ(y)),
    0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c j) : ℤ) →
    (∀ (σ : Gal(K/k)) (z : TopologicalAbelianization π₁ᵉᵗ(x)),
      F (geometricAbelianGaloisAction k K X f x σ z) =
        geometricAbelianGaloisAction k K Y g y σ (F z)) →
    ∀ (A : FiniteEtale U) (B : FiniteEtale V) [IsGalois A] [IsGalois B]
      [Surjective A.hom] [Surjective B.hom]
      {ΩA ΩB : Type} [Field ΩA] [Field ΩB] [IsSepClosed ΩA] [IsSepClosed ΩB]
      (a : Spec (.of ΩA) ⟶ A.left) (b' : Spec (.of ΩB) ⟶ B.left)
      (s₁ : fiber (a ≫ A.hom) ≅ fiber x) (s₂ : fiber (b' ≫ B.hom) ≅ fiber y)
      (I : A.left ≅ B.left)
      (_hI : I.hom ≫ B.hom ≫ pullback.fst b g = A.hom ≫ pullback.fst b f)
      (t : fiber (a ≫ I.hom) ≅ fiber b'),
    (∀ (J L : A.left ≅ B.left),
      J.hom ≫ B.hom ≫ pullback.fst b g = A.hom ≫ pullback.fst b f →
      L.hom ≫ B.hom ≫ pullback.fst b g = A.hom ≫ pullback.fst b f →
      ∀ (tJ : fiber (a ≫ J.hom) ≅ fiber b') (tL : fiber (a ≫ L.hom) ≅ fiber b'),
      geometricAbelianMap a b' J.hom tJ = geometricAbelianMap a b' L.hom tL → J = L) →
    ∀ {Q : Type*} [Group Q] (H : Subgroup Q) [H.Normal]
      (p : π₁ᵉᵗ(a ≫ A.hom) →* Q) (q : π₁ᵉᵗ(b' ≫ B.hom) →* Q),
    Function.Surjective p → Function.Surjective q →
    MulAction.stabilizer π₁ᵉᵗ(a ≫ A.hom) (liftedFiberPointOverComposite A a) = H.comap p →
    MulAction.stabilizer π₁ᵉᵗ(b' ≫ B.hom) (liftedFiberPointOverComposite B b') = H.comap q →
    (∀ u v, p (fundamentalGroupHom A.hom a u) = q (fundamentalGroupHom B.hom b' v) →
      geometricAbelianMap a b' I.hom t (TopologicalAbelianization.mk _ u) =
        TopologicalAbelianization.mk _ v) →
    (∀ u, ∃ v, p (fundamentalGroupHom A.hom a u) = q (fundamentalGroupHom B.hom b' v)) →
    (geometricAbelianMap b' y B.hom s₂).comp (geometricAbelianMap a b' I.hom t) =
      F.comp (geometricAbelianMap a x A.hom s₁) →
    ∃ (J : X ≅ Y) (hJ : J.hom ≫ g = f),
      let Jbar := coefficientBaseChangeSchemeIso b f g J hJ
      ∃ tJ : fiber (x ≫ Jbar.hom) ≅ fiber y, geometricAbelianMap x y Jbar.hom tJ = F := by
  intro f b U V hU hV M N Ω Λ algU algV x y hTorsion F hHyper hEquiv
    A B hA hB hSurjA hSurjB ΩA ΩB hΩA hΩB hsΩA hsΩB a b' s₁ s₂ I hI t hFaith
    Q hQ H hNormal p q hp hq hStabA hStabB hRep hLift hComp
  obtain ⟨Jbar, hJbar, hComm⟩ := exists_baseIso_of_matchedCoverGeometricAbelianAction
    K (pullback.fst b f) (pullback.fst b g) A B a b' I hI t hFaith
    H p q hp hq hStabA hStabB hRep hLift
  obtain ⟨tJ⟩ := nonempty_fiber_iso (x ≫ Jbar.hom) y
  have hAb := geometricAbelianMap_eq_of_descendedCoverSquare A B x y a b'
    I Jbar hComm s₁ s₂ t tJ F hComp
  have hEq := affineGeometricIso_commutesWithCoefficients k K c j g M N Jbar hJbar tJ hHyper
    (fun σ z => by rw [hAb]; exact hEquiv σ z)
  obtain ⟨J, hJ, hCompare⟩ := exists_affineIso_of_geometricGalois_equivariant k K f g Jbar
    hJbar hEq
  refine ⟨J, hJ, ?_⟩
  rw [hCompare]
  exact ⟨tJ, hAb⟩

end AnabelianGeometry.ArithmeticIsomorphisms
