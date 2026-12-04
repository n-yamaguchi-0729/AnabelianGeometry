/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Group
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GeometricPrimaryGaloisRepresentation
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.InertiaActionReindex
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence
public import Nyll.ProCGroups.Abelian.PrimaryBoundaryRelations
public import Nyll.ProCGroups.Abelian.SigmaMixedSpecializationTransport
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualEquivalence

/-! # Transfer of completed specialization to the original geometric groups -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open ProCGroups ProCGroups.Abelian ProCGroups.ProC ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u v w

private theorem inertiaProjection_comp_eq_zero_iff
    (p : ℕ) [Fact p.Prime] {I : Type v} {J : Type w} [Monoid I] [Monoid J]
    {A : Type u} [AddCommGroup A] [Module ℤ_[p] A]
    (ρ : Representation ℤ_[p] J A) (l : I →* J) (hl : Function.Surjective l) (a : A) :
    inertiaTorsionFreeProjection p (ρ.comp l) a = 0 ↔ inertiaTorsionFreeProjection p ρ a = 0 := by
  let P (S : Submodule ℤ_[p] A) : Prop :=
    Submodule.mkQ (Submodule.torsion ℤ_[p] (A ⧸ S)) (Submodule.mkQ S a) = 0
  change P (Representation.Coinvariants.ker (ρ.comp l)) ↔ P (Representation.Coinvariants.ker ρ)
  rw [inertiaCoinvariantsKer_comp_eq p ρ l hl]

section

variable (k K l L : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
  [Field l] [Field L] [Algebra l L] [IsSepClosure l L]
  {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of l))
  [ConnectedSpace (Limits.pullback (Spec.algebraMap k K) f : Scheme)]
  [ConnectedSpace (Limits.pullback (Spec.algebraMap l L) g : Scheme)]
  {Ω Λ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k K) f)
  (y : Spec (.of Λ) ⟶ Limits.pullback (Spec.algebraMap l L) g)
  (p : ℕ) [Fact p.Prime]

local notation "GX" => π₁ᵉᵗ(x)
local notation "GY" => π₁ᵉᵗ(y)
local notation "AX" => TopologicalAbelianization GX
local notation "AY" => TopologicalAbelianization GY
local notation "QX" => AbelianProPQuotient p GX
local notation "QY" => AbelianProPQuotient p GY

/-- The completed characteristic-primary kernel description transfers to
the original geometric abelianization using the actual inertia labels. The
local valuation inertia and the original inertia may use different
surjective parametrizations of the completed coefficient action. -/
theorem exists_originalPrimaryKernel_of_completed_inertia
    {I : Type v} {J : Type w} [Monoid I] [Monoid J]
    (lX : J →* Gal(K/k)) (hlX : Function.Surjective lX)
    (r : I →* Gal(K/k)) (hr : Function.Surjective r) (lY : I →* Gal(L/l))
    (E : AX ≃ₜ* AY)
    (hE : ∀ i z,
      E (geometricAbelianGaloisAction k K X f x (r i) z) =
        geometricAbelianGaloisAction l L Y g y (lY i) (E z))
    {T B : Type (u + 1)} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T]
    [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    (c : QX ≃ₜ* AbelianProPQuotient p T)
    (s : AX →ₜ* B)
    (hs : ∀ v : GX, primaryQuotientMap p s (AbelianProPQuotient.mk p GX v) = 1 ↔
      inertiaTorsionFreeProjection p ((geometricPrimaryGaloisRepresentation k K f x p c).comp lX)
        (Additive.ofMul (c (AbelianProPQuotient.mk p GX v))) = 0) :
    let s' := s.comp (ContinuousMonoidHom.toContinuousMonoidHom E.symm)
    ∃ d : QY ≃ₜ* AbelianProPQuotient p T,
      ∀ v : GY, primaryQuotientMap p s' (AbelianProPQuotient.mk p GY v) = 1 ↔
        inertiaTorsionFreeProjection p
          ((geometricPrimaryGaloisRepresentation l L g y p d).comp lY)
          (Additive.ofMul (d (AbelianProPQuotient.mk p GY v))) = 0 := by
  intro s'
  let P := FiniteGroupClass.pGroup p
  let e : QX ≃ₜ* QY := residualQuotientContinuousMulEquiv
    (FiniteGroupClass.pGroup_hereditary p) E
  let d := e.symm.trans c
  let ρ := geometricPrimaryGaloisRepresentation k K f x p c
  let τ := geometricPrimaryGaloisRepresentation l L g y p d
  have hAuto (i : I) (v : QX) :
      e (geometricPrimaryGaloisAut k K f x p (r i) v) =
        geometricPrimaryGaloisAut l L g y p (lY i) (e v) := by
    obtain ⟨w, rfl⟩ := AbelianProPQuotient.surjective_mk p GX v
    exact congrArg (QuotientGroup.mk' (proCResidualCore P AY))
      (hE i (TopologicalAbelianization.mk GX w))
  have hRep : τ.comp lY = ρ.comp r := by
    apply MonoidHom.ext
    intro i
    apply LinearMap.ext
    intro z
    apply Additive.toMul.injective
    change (τ (lY i) z).toMul = (ρ (r i) z).toMul
    rw [geometricPrimaryGaloisRepresentation_toMul, geometricPrimaryGaloisRepresentation_toMul]
    change c (e.symm (geometricPrimaryGaloisAut l L g y p (lY i)
      (e (c.symm z.toMul)))) = c (geometricPrimaryGaloisAut k K f x p (r i) (c.symm z.toMul))
    rw [← hAuto, e.symm_apply_apply]
  refine ⟨d, fun v => ?_⟩
  let a := TopologicalAbelianization.mk GY v
  obtain ⟨w, hw⟩ := TopologicalAbelianization.surjective_mk GX (E.symm a)
  have ha : E (TopologicalAbelianization.mk GX w) = a :=
    (congrArg E hw).trans (E.apply_symm_apply a)
  have hq : e (AbelianProPQuotient.mk p GX w) = AbelianProPQuotient.mk p GY v :=
    congrArg (QuotientGroup.mk' (proCResidualCore P AY)) ha
  have hcoord : d (AbelianProPQuotient.mk p GY v) = c (AbelianProPQuotient.mk p GX w) := by
    rw [← hq]
    change c (e.symm (e _)) = _
    rw [e.symm_apply_apply]
  have hcomp : primaryQuotientMap p s' (AbelianProPQuotient.mk p GY v) =
      primaryQuotientMap p s (AbelianProPQuotient.mk p GX w) := by
    change primaryQuotientMap p s' (QuotientGroup.mk' (proCResidualCore P AY) a) =
      primaryQuotientMap p s (QuotientGroup.mk' (proCResidualCore P AX)
        (TopologicalAbelianization.mk GX w))
    rw [primaryQuotientMap_apply_mk, primaryQuotientMap_apply_mk]
    change QuotientGroup.mk' (proCResidualCore P B) (s (E.symm a)) =
      QuotientGroup.mk' (proCResidualCore P B) (s (TopologicalAbelianization.mk GX w))
    rw [hw]
  rw [hcomp, hcoord]
  let z := Additive.ofMul (c (AbelianProPQuotient.mk p GX w))
  change primaryQuotientMap p s (AbelianProPQuotient.mk p GX w) = 1 ↔
    inertiaTorsionFreeProjection p (τ.comp lY) z = 0
  rw [hRep]
  exact (hs w).trans ((inertiaProjection_comp_eq_zero_iff p ρ lX hlX z).trans
    (inertiaProjection_comp_eq_zero_iff p ρ r hr z).symm)

end

/-- Precomposing the completed geometric specializations with the comparison
from the original fibres retains the same quotient and kernel properties. -/
theorem originalMixedSpecialization_transport
    {G H T : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T] [T2Space T]
    (sigma : Set ℕ) (p : ℕ) [Fact p.Prime]
    (e : Quotient (G := G) sigma ≃ₜ* Quotient (G := H) sigma)
    (E : TopologicalAbelianization G ≃ₜ* TopologicalAbelianization H)
    (he : ∀ v, TopologicalAbelianization.congr e
      (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) v) =
      TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) (E v))
    (s : Quotient (G := G) sigma →ₜ* Quotient (G := T) sigma)
    (f : TopologicalAbelianization G →ₜ* TopologicalAbelianization T)
    (hs : Function.Surjective s) (hfin : FiniteSpecializationFactorCriterion s)
    (hf : Function.Surjective f)
    (hp : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) f.ker)
    (hker : f.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ)
      (TopologicalAbelianization G))
    (hAb : (TopologicalAbelianization.map s).comp
        (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)) =
      (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp f) :
    let S := s.comp (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
    let F := f.comp (ContinuousMonoidHom.toContinuousMonoidHom E.symm)
    Function.Surjective S ∧ FiniteSpecializationFactorCriterion S ∧
      Function.Surjective F ∧ HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) F.ker ∧
      F.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ)
        (TopologicalAbelianization H) ∧
      (TopologicalAbelianization.map S).comp
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)) =
        (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp F := by
  intro S F
  refine ⟨hs.comp e.symm.surjective, finiteSpecializationFactorCriterion_comp_equiv s e.symm hfin,
    hf.comp E.symm.surjective, ?_, ?_, ?_⟩
  · let h := kernelContinuousMulEquiv E.symm F.toMonoidHom f.toMonoidHom (fun _ => rfl)
    exact HasOpenNormalBasisInClass.ofContinuousMulEquiv hp h.symm
  · intro v hv
    have hu : E.symm v ∈ f.ker := hv
    have hmap := map_proCResidualCore_le_of_continuousMonoidHom
      (FiniteGroupClass.sigmaGroup_fullFormation (Set.singleton p)ᶜ).hereditary
      (ContinuousMonoidHom.toContinuousMonoidHom E)
    apply hmap
    exact ⟨E.symm v, hker hu, E.apply_symm_apply v⟩
  · apply ContinuousMonoidHom.ext
    intro v
    obtain ⟨w, rfl⟩ := E.surjective v
    have hw := congrArg (TopologicalAbelianization.congr e.symm) (he w)
    have hco : TopologicalAbelianization.congr e.symm
        (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) (E w)) =
      TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) w :=
      hw.symm.trans ((TopologicalAbelianization.congr e).symm_apply_apply _)
    change TopologicalAbelianization.map S
        (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) (E w)) =
      TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) (f (E.symm (E w)))
    rw [TopologicalAbelianization.map_comp]
    change TopologicalAbelianization.map s (TopologicalAbelianization.congr e.symm
        (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) (E w))) = _
    rw [hco, E.symm_apply_apply]
    exact DFunLike.congr_fun hAb w

/-- The inner difference in transporting the generic arithmetic action
changes only the chosen lift in the same residue arithmetic coset. -/
theorem exists_residueArithmeticLift_of_source_equiv
    {A B Q Γ : Type*} [Group A] [Group B] [Group Q] [Group Γ]
    (p : Q →* Γ) (e : A ≃* B) (s : A →* p.ker)
    (d : MulAut A) (D : MulAut B) (b : Q) (c : B)
    (hb : ∀ z, s (d z) = MulAut.conjNormal b (s z))
    (hc : ∀ z, e (d z) = c * D (e z) * c⁻¹) :
    let S := s.comp e.symm.toMonoidHom
    ∃ b' : Q, p b' = p b ∧ ∀ z, S (D z) = MulAut.conjNormal b' (S z) := by
  intro S
  let t := S c
  let b' := (t : Q)⁻¹ * b
  refine ⟨b', ?_, ?_⟩
  · change p ((t : Q)⁻¹ * b) = p b
    rw [map_mul, map_inv, show p (t : Q) = 1 from t.property, inv_one, one_mul]
  · intro z
    obtain ⟨w, rfl⟩ := e.surjective z
    have h (v : A) : S (e v) = s v := congrArg s (e.symm_apply_apply v)
    have h₁ : D (e w) = c⁻¹ * e (d w) * c := by rw [hc]; group
    apply Subtype.ext
    rw [h₁, map_mul, map_mul, map_inv, h, h, hb]
    change (t : Q)⁻¹ * (b * (s w : Q) * b⁻¹) * t = b' * (s w : Q) * b'⁻¹
    dsimp only [b']
    group

end AnabelianGeometry.WeightFiltration
