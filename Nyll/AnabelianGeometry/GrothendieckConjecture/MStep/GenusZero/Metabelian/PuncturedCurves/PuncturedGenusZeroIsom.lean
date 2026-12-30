module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.GenusZero.Metabelian.PuncturedCurves.CyclicReconstruction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.GenusZero.Metabelian.PuncturedCurves.OuterInjectivity
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.GeometricOuterAbelianAction

/-! # Realization of the marked metabelian isomorphism -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open AnabelianGeometry.ArithmeticIsomorphisms
open scoped MetabelianGeometry

namespace AnabelianGeometry.WeightFiltration

/-- Every specified isomorphism of the marked arithmetic geometrically
pro-ℓ metabelian groups of hyperbolic genus-zero curves is realized by a
unique curve isomorphism over `k`, up to geometric conjugation on groups. -/
theorem existsUnique_genusZeroCurveIso_realizing
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    (X Y : GenusZeroHyperbolicCurve k)
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X.toScheme) (y : Spec (.of Λ) ⟶ Y.toScheme)
    (ell : ℕ) [Fact ell.Prime]
    (Φ : OverQuotientEquiv πᵐ[ell](X, x).toMonoidHom πᵐ[ell](Y, y).toMonoidHom) :
    ∃! I : X.toScheme ≅ Y.toScheme, X.Realizes Y x y ell I Φ := by
  obtain ⟨I, hI⟩ := exists_genusZeroCurveIso_realizing k X Y x y ell Φ
  exact ⟨I, hI, fun J hJ => X.eq_of_realizes Y x y ell hJ hI⟩

/-- The natural map from curve isomorphisms to arithmetic geometrically
pro-`ℓ) metabelian isomorphisms modulo geometric conjugation is bijective. -/
@[expose]
noncomputable def genusZeroProPMetabelianIsomEquiv
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    (X Y : GenusZeroHyperbolicCurve k)
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X.toScheme) (y : Spec (.of Λ) ⟶ Y.toScheme)
    (ell : ℕ) [Fact ell.Prime] :
    {I : X.toScheme ≅ Y.toScheme // I.hom ≫ Y.toBase = X.toBase} ≃
      OuterEquiv πᵐ[ell](X, x).toMonoidHom πᵐ[ell](Y, y).toMonoidHom := by
  let induced (I : {I : X.toScheme ≅ Y.toScheme // I.hom ≫ Y.toBase = X.toBase}) :=
    proPMetabelianOuterOfSchemeIso k X.toBase Y.toBase I.val I.property x y ell
  refine Equiv.ofBijective induced ⟨?_, ?_⟩
  · exact proPMetabelianOuterOfSchemeIso_injective_of_geometricGenus_zero k
      X.compactificationToBase Y.compactificationToBase X.openCurve Y.openCurve
      X.openNonempty Y.openNonempty X.genusZero Y.genusZero X.hyperbolic Y.hyperbolic x y ell
  · intro Ψ
    refine Quotient.inductionOn Ψ ?_
    intro Φ
    obtain ⟨I, ⟨hI, hΦ⟩, _⟩ := existsUnique_genusZeroCurveIso_realizing k X Y x y ell Φ
    exact ⟨⟨I, hI⟩, hΦ⟩

/-- The forward map is the outer isomorphism induced by the given curve isomorphism. -/
theorem genusZeroProPMetabelianIsomEquiv_apply
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    (X Y : GenusZeroHyperbolicCurve k)
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X.toScheme) (y : Spec (.of Λ) ⟶ Y.toScheme)
    (ell : ℕ) [Fact ell.Prime]
    (I : {I : X.toScheme ≅ Y.toScheme // I.hom ≫ Y.toBase = X.toBase}) :
    genusZeroProPMetabelianIsomEquiv k X Y x y ell I =
      proPMetabelianOuterOfSchemeIso k X.toBase Y.toBase I.val I.property x y ell :=
  rfl

/-- A marked outer isomorphism between hyperbolic genus-zero curves is
determined by its action on the geometric pro-`ℓ` abelianizations. In
particular, this applies to the outer automorphisms of either curve. -/
theorem genusZeroProPMetabelian_geometricAbelianAction_injective
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    (X Y : GenusZeroHyperbolicCurve k)
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X.toScheme) (y : Spec (.of Λ) ⟶ Y.toScheme)
    (ell : ℕ) [Fact ell.Prime] :
    Function.Injective
      (OuterEquiv.geometricAbelianAction
        (p := πᵐ[ell](X, x).toMonoidHom) (q := πᵐ[ell](Y, y).toMonoidHom)) := by
  let E := genusZeroProPMetabelianIsomEquiv k X Y x y ell
  intro Φ Ψ h
  obtain ⟨I, rfl⟩ := E.surjective Φ
  obtain ⟨J, rfl⟩ := E.surjective Ψ
  apply congrArg E
  exact proPMetabelianAbelianActionOfSchemeIso_injective_of_geometricGenus_zero k
    X.compactificationToBase Y.compactificationToBase X.openCurve Y.openCurve
    X.openNonempty Y.openNonempty X.genusZero Y.genusZero X.hyperbolic Y.hyperbolic x y ell h

end AnabelianGeometry.WeightFiltration
