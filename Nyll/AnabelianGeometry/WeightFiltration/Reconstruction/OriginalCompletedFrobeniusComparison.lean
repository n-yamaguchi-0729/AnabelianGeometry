/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalResidueMixedComparisonAtFrobenius
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalMixedSpecializationTransport

/-! # Arithmetic comparison at a chosen completed place -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.ProC ProCGroups.Generation ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

variable (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
  {X : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
  (f : X ⟶ Spec (.of k)) [ConnectedSpace (pullback (Spec.algebraMap k K) f : Scheme)]
  {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) f)
  (p : ℕ) [Fact p.Prime] (sigma : Set ℕ)
  {I : Type} [Monoid I] (inertia : I →* Gal(K/k))

local notation "∆" => π₁ᵉᵗ(x)
local notation "π" =>
  arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd (Spec.algebraMap k K) f)
local notation "M[" T "]" => MixedAbelianProSigma.Quotient (G := T) sigma
local notation "Ab[" T "]" => TopologicalAbelianization T
local notation "a[" T "]" => TopologicalAbelianization.map (MixedAbelianProSigma.mk (G := T) sigma)

variable {T U : Type 1} [Group T] [Group U] [TopologicalSpace T] [TopologicalSpace U]
  [IsTopologicalGroup T] [IsTopologicalGroup U] [CompactSpace T] [CompactSpace U]
  [T2Space T] [T2Space U] [TotallyDisconnectedSpace T] [TotallyDisconnectedSpace U]
  [TotallyDisconnectedSpace Ab[U]]
  {V : Type 1} {Γ : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [CompactSpace V] [T2Space V] [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  (q : V →ₜ* Γ) [CompactSpace q.ker]
  (absoluteFrobenius : Gal(K/k)) (residueFrobenius : Γ)

/-- The one-curve specialization and arithmetic lift at the actual two
geometric fibres of a chosen completed model. -/
structure OriginalCompletedFrobeniusComparison where
  /-- Identifies the generic primary action with that of the original curve. -/
  primary : AbelianProPQuotient p ∆ ≃ₜ* AbelianProPQuotient p T
  /-- The specialization on the original geometric mixed quotient. -/
  specialize : M[∆] →ₜ* M[U]
  /-- The specialization on the entire original geometric abelianization. -/
  specializeAbelian : Ab[∆] →ₜ* Ab[U]
  /-- The mixed specialization is surjective. -/
  surjective : Function.Surjective specialize
  /-- Finite specialization factors are retained by the original model. -/
  finiteCriterion : FiniteSpecializationFactorCriterion specialize
  /-- The two specializations agree on the geometric abelianization. -/
  abelianSquare :
    (TopologicalAbelianization.map specialize).comp (a[∆]) = (a[U]).comp specializeAbelian
  /-- The kernel of the abelian specialization is pro-primary. -/
  proPrimary :
    specializeAbelian.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup {p}ᶜ) Ab[∆]
  /-- The exact primary kernel is the torsion-free inertia projection. -/
  primaryCriterion : ∀ z : ∆,
    primaryQuotientMap p specializeAbelian (AbelianProPQuotient.mk p ∆ z) = 1 ↔
      inertiaTorsionFreeProjection p ((geometricPrimaryGaloisRepresentation k K f x p primary).comp
        inertia) (Additive.ofMul (primary (AbelianProPQuotient.mk p ∆ z))) = 0
  /-- The native residue kernel is the actual special-fibre group. -/
  geometricResidue : U ≃ₜ* q.ker
  /-- The geometric mixed group of the marked special fibre has trivial centre. -/
  centre : Subgroup.center M[U] = ⊥
  /-- The native generic lift in the original arithmetic mixed quotient. -/
  genericLift : ArithmeticQuotient sigma (π).ker
  /-- The label of the generic lift is the chosen arithmetic Frobenius. -/
  genericLabel : arithmeticProjection sigma (π) genericLift = absoluteFrobenius
  /-- The native residue lift in the original arithmetic mixed quotient. -/
  residueLift : ArithmeticQuotient sigma q.ker
  /-- The label of the residue lift is the chosen inverse Frobenius. -/
  residueLabel : arithmeticProjection sigma q residueLift = residueFrobenius
  /-- The original mixed action of the Galois lift. -/
  action : MulAut M[∆]
  /-- The generic lift acts by the specified coefficient action. -/
  genericAction : ∀ z : M[∆],
    geometricMixedArithmeticKernelEquiv k K f x sigma (action z) =
      MulAut.conjNormal genericLift (geometricMixedArithmeticKernelEquiv k K f x sigma z)
  /-- The native residue lift acts compatibly with specialization. -/
  residueAction :
    let J := (MixedAbelianProSigma.congr sigma geometricResidue).trans
      (arithmeticGeometricKernelEquiv sigma q)
    ∀ z : M[∆], J (specialize (action z)) = MulAut.conjNormal residueLift (J (specialize z))

omit [TotallyDisconnectedSpace U] [CompactSpace V] [T2Space Γ] in
/-- Package the actual abelian, primary and arithmetic comparisons for one
curve after transporting its specialization from the completed generic fibre. -/
theorem nonempty_originalCompletedFrobeniusComparison_of_transport
    {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (E : M[G] ≃ₜ* M[∆]) (B : Ab[G] ≃ₜ* Ab[∆])
    (hB : ∀ v, TopologicalAbelianization.congr E (a[G] v) = a[∆] (B v))
    (sp : M[G] →ₜ* M[U]) (fRaw : Ab[G] →ₜ* Ab[U])
    (hSurj : Function.Surjective sp) (hFinite : FiniteSpecializationFactorCriterion sp)
    (hAbSurj : Function.Surjective fRaw)
    (hPrimary : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) fRaw.ker)
    (hKer : fRaw.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup {p}ᶜ) Ab[G])
    (hAb : (TopologicalAbelianization.map sp).comp (a[G]) = (a[U]).comp fRaw)
    (r : AbelianProPQuotient p ∆ ≃ₜ* AbelianProPQuotient p T)
    (geometric : U ≃ₜ* q.ker) (hCentre : Subgroup.center M[U] = ⊥)
    (aη : ArithmeticQuotient sigma (π).ker)
    (hη : arithmeticProjection sigma (π) aη = absoluteFrobenius)
    (aₛ : ArithmeticQuotient sigma q.ker)
    (hₛ : arithmeticProjection sigma q aₛ = residueFrobenius)
    (D : MulAut M[∆])
    (hA : ∀ z : M[∆],
      geometricMixedArithmeticKernelEquiv k K f x sigma (D z) =
        MulAut.conjNormal aη (geometricMixedArithmeticKernelEquiv k K f x sigma z)) :
    let F := fRaw.comp (ContinuousMonoidHom.toContinuousMonoidHom B.symm)
    let S := sp.comp (ContinuousMonoidHom.toContinuousMonoidHom E.symm)
    let J := (MixedAbelianProSigma.congr sigma geometric).trans
      (arithmeticGeometricKernelEquiv sigma q)
    (∀ z : ∆, primaryQuotientMap p F (AbelianProPQuotient.mk p ∆ z) = 1 ↔
      inertiaTorsionFreeProjection p ((geometricPrimaryGaloisRepresentation k K f x p r).comp
        inertia) (Additive.ofMul (r (AbelianProPQuotient.mk p ∆ z))) = 0) →
    (∀ z : M[∆], J (S (D z)) = MulAut.conjNormal aₛ (J (S z))) →
    Nonempty (OriginalCompletedFrobeniusComparison k K f x p sigma inertia q
      absoluteFrobenius residueFrobenius (T := T) (U := U)) := by
  intro F S J hCriterion hAction
  obtain ⟨hs, hf, _, _, hk, ha⟩ := originalMixedSpecialization_transport
    sigma p E B hB sp fRaw hSurj hFinite hAbSurj hPrimary hKer hAb
  exact ⟨{
    primary := r
    specialize := S
    specializeAbelian := F
    surjective := hs
    finiteCriterion := hf
    abelianSquare := ha
    proPrimary := hk
    primaryCriterion := hCriterion
    geometricResidue := geometric
    centre := hCentre
    genericLift := aη
    genericLabel := hη
    residueLift := aₛ
    residueLabel := hₛ
    action := D
    genericAction := hA
    residueAction := hAction }⟩

section TwoCurves

variable {Y : Scheme} [CompactSpace Y] [QuasiSeparatedSpace Y]
  (g : Y ⟶ Spec (.of k)) [ConnectedSpace (pullback (Spec.algebraMap k K) g : Scheme)]
  {Λ : Type} [Field Λ] [IsSepClosed Λ] (y : Spec (.of Λ) ⟶ pullback (Spec.algebraMap k K) g)
  {T₂ U₂ : Type 1} [Group T₂] [Group U₂] [TopologicalSpace T₂] [TopologicalSpace U₂]
  [IsTopologicalGroup T₂] [IsTopologicalGroup U₂] [CompactSpace T₂] [CompactSpace U₂]
  [T2Space T₂] [T2Space U₂] [TotallyDisconnectedSpace T₂] [TotallyDisconnectedSpace U₂]
  [TotallyDisconnectedSpace Ab[U₂]]

local notation "π₂" =>
  arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd (Spec.algebraMap k K) g)

/-- The two actual original specialization records determine one marked
residue comparison with the prescribed action on both special fibres. -/
theorem exists_residueMixedComparison_of_originalCompletedFrobenius
    (Φ : ArithmeticQuotient sigma (π).ker ≃ₜ* ArithmeticQuotient sigma (π₂).ker)
    (hΦ : ∀ z, arithmeticProjection sigma (π₂) (Φ z) = arithmeticProjection sigma (π) z)
    (kₛ κ : Type) [Field kₛ] [Fintype kₛ] [Field κ] [Algebra kₛ κ]
    [IsAlgClosed κ] [IsAlgClosure kₛ κ] [IsSepClosure kₛ κ]
    {C₁ C₂ X₁ X₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂]
    [IsIntegral X₁] [IsIntegral X₂]
    (c₁ : C₁ ⟶ Spec (.of kₛ)) (c₂ : C₂ ⟶ Spec (.of kₛ))
    [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
    [GeometricallyIntegral c₁] (j₁ : X₁ ⟶ C₁) (j₂ : X₂ ⟶ C₂)
    [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    {Λ₁ Λ₂ : Type} [Field Λ₁] [Field Λ₂] [IsSepClosed Λ₁] [IsSepClosed Λ₂]
    (xₛ : Spec (.of Λ₁) ⟶ X₁) (yₛ : Spec (.of Λ₂) ⟶ X₂)
    (σ : Gal(K/k)) :
    let q₁ := tameArithmeticProjection kₛ κ c₁ j₁ xₛ
    let q₂ := tameArithmeticProjection kₛ κ c₂ j₂ yₛ
    let γ := (FiniteField.frobeniusAlgEquivOfAlgebraic kₛ κ)⁻¹
    ∀ (D₁ : OriginalCompletedFrobeniusComparison k K f x p sigma inertia q₁ σ γ
      (T := T) (U := U))
      (D₂ : OriginalCompletedFrobeniusComparison k K g y p sigma inertia q₂ σ γ
        (T := T₂) (U := U₂)),
    type_of% (exists_originalResidueMixedComparison_of_nativeFrobenius k K f g x y p sigma
      inertia D₁.primary D₂.primary D₁.specialize D₂.specialize
      D₁.surjective D₂.surjective
      D₁.finiteCriterion D₂.finiteCriterion D₁.specializeAbelian D₂.specializeAbelian
      D₁.abelianSquare D₂.abelianSquare D₁.proPrimary D₂.proPrimary
      D₁.primaryCriterion D₂.primaryCriterion Φ hΦ kₛ κ c₁ c₂ j₁ j₂ xₛ yₛ
      D₁.geometricResidue D₂.geometricResidue D₁.centre D₂.centre
      D₁.genericLift D₂.genericLift (D₁.genericLabel.trans D₂.genericLabel.symm)
      D₁.residueLift D₂.residueLift D₁.residueLabel D₂.residueLabel
      D₁.action D₂.action D₁.genericAction D₂.genericAction
      D₁.residueAction D₂.residueAction) := by
  intro q₁ q₂ γ D₁ D₂
  exact exists_originalResidueMixedComparison_of_nativeFrobenius k K f g x y p sigma
    inertia D₁.primary D₂.primary D₁.specialize D₂.specialize
      D₁.surjective D₂.surjective
    D₁.finiteCriterion D₂.finiteCriterion D₁.specializeAbelian D₂.specializeAbelian
    D₁.abelianSquare D₂.abelianSquare D₁.proPrimary D₂.proPrimary
    D₁.primaryCriterion D₂.primaryCriterion Φ hΦ kₛ κ c₁ c₂ j₁ j₂ xₛ yₛ
    D₁.geometricResidue D₂.geometricResidue D₁.centre D₂.centre
    D₁.genericLift D₂.genericLift (D₁.genericLabel.trans D₂.genericLabel.symm)
    D₁.residueLift D₂.residueLift D₁.residueLabel D₂.residueLabel
    D₁.action D₂.action D₁.genericAction D₂.genericAction
      D₁.residueAction D₂.residueAction

end TwoCurves

end AnabelianGeometry.WeightFiltration
