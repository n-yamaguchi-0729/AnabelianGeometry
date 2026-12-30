/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RecoveredPrimaryCoverAction
public import Nyll.AnabelianGeometry.WeightFiltration.RetainedCoverCyclotomicSpan
public import Nyll.AnabelianGeometry.WeightFiltration.ArithmeticNormalizerPreimage
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFieldExtensionPointedConjugacy
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverInjectivity

/-!
# Retained candidates in the actual recovered cover's primary weight

The cover arithmetic map and its finite coefficient-field label are the original pointed
maps. The normalizer is pulled back from the retained arithmetic quotient, and original
geometric conjugation supplies the primary action comparison. A roots map valued only in the
retained geometric image therefore satisfies the actual intrinsic weight condition.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open ProCGroups ProCGroups.ProC ProCGroups.Abelian EtaleFundamentalGroups.Inertia
open AlgebraicGeometry.SmoothProperCurve

namespace AnabelianGeometry.WeightFiltration

/-- The image of the pointed map for a finite étale cover is open. -/
theorem pointedFiniteEtale_range_isOpen
    {X Y : Scheme} [ConnectedSpace X]
    (a : Y ⟶ X) [IsFiniteEtale a]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Y) (xi : Spec (.of Ω) ⟶ X)
    (hx : x ≫ a = xi) :
    IsOpen ((pointedFundamentalGroupHom a x xi hx).toMonoidHom.range : Set π₁ᵉᵗ(xi)) := by
  let A : FiniteEtale X := FiniteEtale.mk a
  have hrange := pointedFundamentalGroupHom_range_eq_stabilizer A x xi hx
  change IsOpen ((pointedFundamentalGroupHom A.hom x xi hx).toMonoidHom.range :
    Set π₁ᵉᵗ(xi))
  rw [hrange]
  exact stabilizer_isOpen π₁ᵉᵗ(xi)
    ((fiberObjEquivHom xi A).symm (Over.homMk x hx))

variable (k E κ : Type) [Field k] [Field E] [Field κ]
variable [Algebra k E] [Algebra E κ] [Algebra k κ] [IsScalarTower k E κ]
variable [IsAlgClosed κ] [IsSepClosure k κ] [IsSepClosure E κ]
variable (X : Scheme) [CompactSpace X] [QuasiSeparatedSpace X]
variable (f : X ⟶ Spec (.of k))
variable [ConnectedSpace (show Scheme from Limits.pullback (specMap k κ) f)]
variable (N : Scheme) [CompactSpace N] [QuasiSeparatedSpace N]
variable (c : N ⟶ Spec (.of E))
variable [ConnectedSpace (show Scheme from Limits.pullback (specMap E κ) c)]
variable (a : N ⟶ X) [IsFiniteEtale a]
variable (ha : a ≫ f = c ≫ specMap k E)
variable {Ω : Type} [Field Ω] [IsSepClosed Ω]
variable (xi : Spec (.of Ω) ⟶ Limits.pullback (specMap k κ) f)
variable (x : Spec (.of Ω) ⟶ Limits.pullback (specMap E κ) c)
variable (hpoint : (x ≫ Limits.pullback.snd (specMap E κ) c) ≫ a =
  xi ≫ Limits.pullback.snd (specMap k κ) f)

local notation "PX" => π₁ᵉᵗ(xi ≫ Limits.pullback.snd (specMap k κ) f)
local notation "PN" => π₁ᵉᵗ(x ≫ Limits.pullback.snd (specMap E κ) c)
local notation "coverMap" => pointedFundamentalGroupHom a
  (x ≫ Limits.pullback.snd (specMap E κ) c)
  (xi ≫ Limits.pullback.snd (specMap k κ) f) hpoint
local notation "pX" => arithmeticFundamentalGroupHom k κ f
  (xi ≫ Limits.pullback.snd (specMap k κ) f)
local notation "pN" => arithmeticFundamentalGroupHom E κ c
  (x ≫ Limits.pullback.snd (specMap E κ) c)

include ha in
omit [CompactSpace X] [QuasiSeparatedSpace X] in
/-- Actual recovered arithmetic data place a retained roots candidate in the
original cover's intrinsic primary weight, with no full-group candidate lift. -/
theorem recoveredRetainedCandidate_mem_primary_span
    (p : ℕ) [Fact p.Prime]
    {B : Type 1} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
    (β : PX →ₜ* B) (hβsurj : Function.Surjective β) (qB : B →ₜ* Gal(κ/k))
    (hβ : ∀ γ, qB (β γ) = pX γ)
    (J : ClosedSubgroup B)
    (hN : IsOpen ((Subgroup.normalizer (J : Set B)).map qB.toMonoidHom : Set Gal(κ/k)))
    (Eco : AbelianProPQuotient p π₁ᵉᵗ(x) ≃ₜ*
      TopologicalAbelianization (recoveredGeometricImage E κ N c x (β.comp coverMap)))
    (hEco : ∀ g : π₁ᵉᵗ(x), Eco (AbelianProPQuotient.mk p _ g) =
      TopologicalAbelianization.mk _
        (recoveredGeometricImageProjection E κ N c x (β.comp coverMap) g))
    (psi : (primeToRootsSystem κ κ).inverseLimit →*
      recoveredGeometricImage E κ N c x (β.comp coverMap))
    (hcycl : ∀ γ ∈ Subgroup.normalizer (J : Set B), ∀ t,
      (psi (primeToRootsCoefficientMap κ κ (qB γ).toRingHom t) : B) =
        γ * (psi t : B) * γ⁻¹)
    (t : (primeToRootsSystem κ κ).inverseLimit) :
    Eco.symm (TopologicalAbelianization.mk _ (psi t)) ∈
      openCyclotomicSpan
        (fun σ : Gal(κ/E) => primeToRootsCoefficientMap κ κ σ.toRingHom)
        (fun σ z => residualQuotientContinuousMulEquiv
          (FiniteGroupClass.pGroup_hereditary p)
          (geometricAbelianGaloisContinuousAut E κ N c x σ) z) := by
  let : ConnectedSpace X := connectedSpace_of_connected_constantField k κ f
  let H : OpenSubgroup PX :=
    ⟨(coverMap).toMonoidHom.range,
      pointedFiniteEtale_range_isOpen a
        (x ≫ Limits.pullback.snd (specMap E κ) c)
        (xi ≫ Limits.pullback.snd (specMap k κ) f) hpoint⟩
  have hq : Function.Surjective (pN) :=
    (arithmetic_exactSequence_of_isSepClosure E κ N c x).2.1
  obtain ⟨α, hlabel⟩ := arithmeticFundamentalGroupHom_fieldExtension_pointed_conjugate
    k E κ f c a ha (x ≫ Limits.pullback.snd (specMap E κ) c)
      (xi ≫ Limits.pullback.snd (specMap k κ) f) hpoint
  have hmark : qB.comp β = pX := by
    apply ContinuousMonoidHom.ext
    exact hβ
  have hNpre := retainedCandidatePreimage_normalizer_image_isOpen β hβsurj J qB hN
  rw [hmark] at hNpre
  let phi := Eco.symm.toMonoidHom.comp ((TopologicalAbelianization.mk _).comp psi)
  apply retainedCandidate_mem_openCyclotomicSpan_over_finite_base
    k E κ (pX) (pN) hq (coverMap) H rfl α hlabel
      (retainedCandidatePreimage β J) hNpre phi _ ?_ t
  intro δ hδ r
  have hδJ : β ((coverMap) δ) ∈ Subgroup.normalizer (J : Set B) :=
    (retainedCandidatePreimage_mem_normalizer β hβsurj J ((coverMap) δ)).mp hδ
  apply recoveredRetainedRoots_primary_cyclotomic E κ N c x p (β.comp coverMap) δ
    Eco hEco psi (primeToRootsCoefficientMap κ κ (pX ((coverMap) δ)).toRingHom) ?_ r
  intro s
  rw [← hβ ((coverMap) δ)]
  exact hcycl (β ((coverMap) δ)) hδJ s

end AnabelianGeometry.WeightFiltration
