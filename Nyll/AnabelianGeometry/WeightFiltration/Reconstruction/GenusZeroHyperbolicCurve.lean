module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.GenusZero.Metabelian.PuncturedCurves.OuterInjectivity

/-! # Hyperbolic genus-zero curves -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.ProC
open TopologicalSpace

namespace AnabelianGeometry.WeightFiltration

/-- A hyperbolic genus-zero curve over `k`, presented as a nonempty open of
its smooth proper compactification with at least three geometric cusps. -/
structure GenusZeroHyperbolicCurve (k : Type) [Field k] [CharZero k] where
  /-- The smooth proper compactification. -/
  compactification : Scheme
  /-- The structure morphism of the compactification. -/
  compactificationToBase : compactification ⟶ Spec (.of k)
  /-- Properness of the compactification. -/
  [isProper : IsProper compactificationToBase]
  /-- The compactification is smooth of dimension one. -/
  [isSmoothCurve : SmoothOfRelativeDimension 1 compactificationToBase]
  /-- Geometric integrality of the compactification. -/
  [geometricallyIntegral : GeometricallyIntegral compactificationToBase]
  /-- The open curve. -/
  openCurve : compactification.Opens
  /-- The open curve has a point. -/
  openNonempty : (openCurve : Set compactification).Nonempty
  /-- The geometric genus is zero. -/
  genusZero : geometricGenus k compactificationToBase = 0
  /-- There are at least three geometric boundary points. -/
  hyperbolic : 3 ≤ Nat.card
    {x : closedPoints (pullback compactificationToBase (specMap k (AlgebraicClosure k)) : Scheme) //
      x.val ∉ pullback.fst compactificationToBase (specMap k (AlgebraicClosure k)) ⁻¹ᵁ openCurve}

attribute [instance] GenusZeroHyperbolicCurve.isProper GenusZeroHyperbolicCurve.isSmoothCurve
  GenusZeroHyperbolicCurve.geometricallyIntegral

namespace GenusZeroHyperbolicCurve

variable {k : Type} [Field k] [CharZero k] (X : GenusZeroHyperbolicCurve k)

/-- The scheme of the open curve. -/
abbrev toScheme : Scheme := X.openCurve

/-- The structure morphism of the open curve. -/
abbrev toBase : X.toScheme ⟶ Spec (.of k) := X.openCurve.ι ≫ X.compactificationToBase

instance : Nonempty X.toScheme := ⟨⟨X.openNonempty.choose, X.openNonempty.choose_spec⟩⟩

instance : Surjective X.toBase :=
  ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩

instance : GeometricallyIntegral X.toBase :=
  GeometricallyIntegral.comp_of_isOpenImmersion X.openCurve.ι X.compactificationToBase

instance : GeometricallyConnected X.toBase :=
  GeometricallyIrreducible.geometricallyConnected X.toBase

instance : IsIntegral X.compactification :=
  GeometricallyIntegral.isIntegral_of_subsingleton X.compactificationToBase

instance : IsIntegral X.toScheme :=
  GeometricallyIntegral.isIntegral_of_subsingleton X.toBase

instance : IsNoetherian X.compactification := by
  let c := X.compactificationToBase
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let : IsLocallyNoetherian X.compactification := LocallyOfFiniteType.isLocallyNoetherian c
  let : CompactSpace X.compactification := QuasiCompact.compactSpace_of_compactSpace c
  exact ⟨⟩

instance : CompactSpace X.toScheme := by
  change CompactSpace (X.openCurve : Set X.compactification)
  infer_instance

instance : QuasiSeparatedSpace X.toScheme := by
  change QuasiSeparatedSpace (X.openCurve : Scheme)
  infer_instance

local instance compactCurveArithmeticKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- The projection of the arithmetic geometrically pro-ℓ metabelian group
to the absolute Galois group of the base field. -/
abbrev metabelianMarking {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X.toScheme) (ell : ℕ) [Fact ell.Prime] :=
  arithmeticProPMetabelianProjection ell
    (arithmeticFundamentalGroupHom k (AlgebraicClosure k) X.toBase x)

scoped[MetabelianGeometry] notation "πᵐ[" ell "](" X ", " x ")" =>
  AnabelianGeometry.WeightFiltration.GenusZeroHyperbolicCurve.metabelianMarking X x ell

open scoped MetabelianGeometry

variable (Y : GenusZeroHyperbolicCurve k)
  {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ X.toScheme) (y : Spec (.of Λ) ⟶ Y.toScheme)
  (ell : ℕ) [Fact ell.Prime]

/-- A curve isomorphism realizes a marked group isomorphism when it is over
`k` and induces the specified comparison up to geometric conjugation. -/
def Realizes (I : X.toScheme ≅ Y.toScheme)
    (Φ : OverQuotientEquiv πᵐ[ell](X, x).toMonoidHom πᵐ[ell](Y, y).toMonoidHom) : Prop :=
  ∃ hI : I.hom ≫ Y.toBase = X.toBase,
    proPMetabelianOuterOfSchemeIso k X.toBase Y.toBase I hI x y ell = OuterEquiv.mk Φ

/-- Two curve isomorphisms realizing the same marked group isomorphism
are equal. -/
theorem eq_of_realizes [Field.FG k] {I J : X.toScheme ≅ Y.toScheme}
    {Φ : OverQuotientEquiv πᵐ[ell](X, x).toMonoidHom πᵐ[ell](Y, y).toMonoidHom}
    (hI : X.Realizes Y x y ell I Φ) (hJ : X.Realizes Y x y ell J Φ) : I = J := by
  obtain ⟨hI, hΦI⟩ := hI
  obtain ⟨hJ, hΦJ⟩ := hJ
  have hinj := proPMetabelianOuterOfSchemeIso_injective_of_geometricGenus_zero k
    X.compactificationToBase Y.compactificationToBase X.openCurve Y.openCurve
    X.openNonempty Y.openNonempty X.genusZero Y.genusZero X.hyperbolic Y.hyperbolic x y ell
  exact congrArg Subtype.val (hinj (a₁ := ⟨I, hI⟩) (a₂ := ⟨J, hJ⟩) (hΦI.trans hΦJ.symm))

end GenusZeroHyperbolicCurve

end AnabelianGeometry.WeightFiltration
