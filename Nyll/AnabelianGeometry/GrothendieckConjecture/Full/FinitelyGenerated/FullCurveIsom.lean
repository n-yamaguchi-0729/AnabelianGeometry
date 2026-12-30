/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.HyperbolicCurveKernel
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.CharacteristicZeroCurveIsomMaps
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.FiniteQuotientConjugacy
public import Nyll.AnabelianGeometry.GrothendieckConjecture.Full.FinitelyGenerated.CofinalCovers
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.ThreeStep.AffineCurves.NumberFieldThreeStepAffineIsom
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.ThreeStepQuotients.ThreeStepSchemeGeometricAction

/-! # The full relative étale Isom theorem over finitely generated fields -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.ArithmeticIsomorphisms

open ProCGroups.ProC

/-- Choose the generic point through the actual geometric pullback, so that
the comparison with the geometric kernel uses the same fibre throughout. -/
@[expose]
def fullCurvePoint (k : Type) [Field k] [CharZero k]
    {C X : Scheme} [IsIntegral X] (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : X ⟶ C) [IsOpenImmersion j] :
    Spec (.of (SeparableClosure X.functionField)) ⟶ X :=
  let K := AlgebraicClosure k
  let b := Spec.algebraMap k K
  let f := j ≫ c
  let U := (pullback b f : Scheme)
  let hU : IsIntegral U := originalGeometricOpen_isIntegral k K c j
  let Ω := SeparableClosure X.functionField
  let _ : IrreducibleSpace U := @irreducibleSpace_of_isIntegral U hU
  let _ : Algebra U.functionField Ω := (tameGenericMarking k K f).fieldAlgebra
  U.genericExtensionMorphism Ω ≫ pullback.snd b f

/-- **Relative full Isom.** Every marked outer class is induced by a
unique isomorphism of curves over the ground field. A three-step quotient
first gives the isomorphism, and reconstruction on all finite covers
identifies its full outer class. -/
theorem finitelyGeneratedFullIsom_bijective
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    {C D X Y : Scheme} [IsIntegral C] [IsIntegral D] [IsIntegral X] [IsIntegral Y]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    [GeometricallyConnected (i ≫ d)]
    (hHyper : 0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k (AlgebraicClosure k) c j) : ℤ)) :
    Function.Bijective (fun I : Over.mk (j ≫ c) ≅ Over.mk (i ≫ d) ↦
      geometricOuterOfSchemeIso k (j ≫ c) (i ≫ d) (fullCurvePoint k c j)
        (fullCurvePoint k d i) ((Over.forget _).mapIso I) I.hom.w) := by
  let K := AlgebraicClosure k
  let f := j ≫ c
  let g := i ≫ d
  let b := Spec.algebraMap k K
  let Xbar := (pullback b f : Scheme)
  let Ybar := (pullback b g : Scheme)
  let hXi : IsIntegral Xbar := originalGeometricOpen_isIntegral k K c j
  let hYi : IsIntegral Ybar := originalGeometricOpen_isIntegral k K d i
  let M := tameGenericMarking k K f
  let N := tameGenericMarking k K g
  let Ω := SeparableClosure X.functionField
  let Λ := SeparableClosure Y.functionField
  let _ : IrreducibleSpace Xbar := @irreducibleSpace_of_isIntegral Xbar hXi
  let _ : IrreducibleSpace Ybar := @irreducibleSpace_of_isIntegral Ybar hYi
  let _ : Algebra Xbar.functionField Ω := M.fieldAlgebra
  let _ : Algebra Ybar.functionField Λ := N.fieldAlgebra
  let x := Xbar.genericExtensionMorphism Ω
  let y := Ybar.genericExtensionMorphism Λ
  let x₀ := x ≫ pullback.snd b f
  let y₀ := y ≫ pullback.snd b g
  let p := arithmeticFundamentalGroupHom k K f x₀
  let q := arithmeticFundamentalGroupHom k K g y₀
  let : CompactSpace Xbar := QuasiCompact.compactSpace_of_compactSpace (pullback.snd b f)
  change Function.Bijective (fun I : Over.mk f ≅ Over.mk g ↦
    geometricOuterOfSchemeIso k f g x₀ y₀ ((Over.forget _).mapIso I) I.hom.w)
  constructor
  · intro I J h
    exact geometricAbelianActionOfThreeStepOuter_schemeIso_injective k c d j i hHyper Set.univ
      (congrArg (fun z => geometricAbelianActionOfThreeStepOuter k K f g x y Set.univ
        (OuterEquiv.threeStep p q z)) h)
  intro Ψ
  induction Ψ using Quotient.inductionOn with
  | h F =>
    let Φ := F.val
    have hΦ : ∀ z, q (Φ z) = p z := F.property
    obtain ⟨ΦG, hΦG, _⟩ := exists_geometricEquiv_equivariant_of_arithmeticEquiv
      k K X Y f g x y Φ hΦ
    obtain ⟨I, hI, s, hs⟩ :=
      exists_finitelyGeneratedIso_realizing_fullGeometricAbelianization_of_hyperbolic
        k K c d j i hHyper Φ ΦG hΦ hΦG
    let Ibar := coefficientBaseChangeSchemeIso b f g I hI
    obtain ⟨G, t, hGClass, hG⟩ := exists_fullOuter_geometricSquare_of_schemeIso
      k (inferInstance : Field.FG k) f g M N I hI
    have hIbar : Ibar.hom ≫ pullback.fst b g = pullback.fst b f :=
      coefficientBaseChangeSchemeIso_fst b f g I hI
    let A := ContinuousMonoidHom.ofClass (TopologicalAbelianization.congr ΦG)
    have hIAb : geometricAbelianMap x y Ibar.hom t = A :=
      (geometricAbelianMap_eq_at_paths x y Ibar.hom t s).trans hs
    let Cker := ProCGroups.kernelContinuousMulEquiv Φ p.toMonoidHom q.toMonoidHom hΦ
    have hCenterX := hyperbolic_geometricKernel_center_eq_bot k K c j hHyper x
    have hCenterY : Subgroup.center q.toMonoidHom.ker = ⊥ := by
      rw [← Subgroup.map_center_eq Cker.toMulEquiv, hCenterX, Subgroup.map_bot]
    have hClosed : IsClosed (q.toMonoidHom.ker : Set π₁ᵉᵗ(y₀)) :=
      ContinuousMonoidHom.isClosed_ker q
    refine ⟨Over.isoMk I hI, ?_⟩
    refine hGClass.trans ?_
    symm
    apply (OuterEquiv.mk_eq_mk_iff F G).mpr
    apply (geometricInnerRelated_iff_geometric_in_arithmetic_finite_quotients F G
      hClosed hCenterY).mpr
    intro Q
    obtain ⟨J, hJ, hJAb, hFinite⟩ :=
      exists_finitelyGeneratedCofinalFullCover_geometricRealization k c d j i hHyper
        Φ hΦ ΦG hΦG Q
    obtain ⟨u⟩ := nonempty_fiber_iso (x ≫ J.hom) y
    let : IsSepClosure Xbar.functionField Ω := M.geometricClosure
    have hEq : J = Ibar :=
      coefficientSchemeIso_eq_of_geometricAbelianAction_eq_of_hyperbolic
        c j (pullback.fst b g) y J Ibar hJ hIbar u t hHyper ((hJAb u).trans hIAb.symm)
    subst J
    obtain ⟨ζ, hζ⟩ := hFinite t
    let jX := fundamentalGroupHom (pullback.snd b f) x
    let jY := fundamentalGroupHom (pullback.snd b g) y
    let eX := geometricFundamentalGroupKernelEquiv k K X f x
    let eY := geometricFundamentalGroupKernelEquiv k K Y g y
    let qQ := ProCGroups.ProC.OpenNormalSubgroup.quotientProj Q
    refine ⟨eY ζ, fun v => ?_⟩
    let a := eX.symm v
    have ha : jX a = v.val := congrArg Subtype.val (eX.apply_symm_apply v)
    calc
      qQ (G.val v) = qQ (G.val (jX a)) := congrArg (fun z => qQ (G.val z)) ha.symm
      _ = qQ (jY (t.conjAut (fundamentalGroupHom Ibar.hom x a))) := congrArg qQ (hG a).symm
      _ = qQ (jY (ζ * ΦG a * ζ⁻¹)) := hζ a
      _ = qQ ((eY ζ : π₁ᵉᵗ(y₀)) * F.val v * (eY ζ : π₁ᵉᵗ(y₀))⁻¹) := by
        have hs : jY (ΦG a) = Φ (jX a) := hΦG a
        change qQ _ = qQ (jY ζ * Φ v.val * (jY ζ)⁻¹)
        rw [map_mul jY, map_mul jY, map_inv jY, hs, ha]

end AnabelianGeometry.ArithmeticIsomorphisms
