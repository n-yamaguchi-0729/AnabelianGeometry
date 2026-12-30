/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperRelativeMixedComparison
public import Nyll.ProCGroups.Abelian.PrimaryFixedDetection
public import Nyll.ProCGroups.Abelian.SigmaMixedSpecializationAbelianization

/-! # Actual relative lifts for the proper completed model -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale IsLocalRing
open ProCGroups ProCGroups.Abelian ProCGroups.ProC ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u

/-- For a proper chart the geometric closed projection itself is an
equivalence. Its inverse gives compatible relative abelian, primary and
mixed lifts with their uniqueness and the specialization kernel bounds. -/
theorem exists_properComplete_relativeLifts
    (R K L : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [IsSepClosed (ResidueField R)]
    [Field K] [Field L] [IsSepClosed L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p]
    {C W D : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C] [ConnectedSpace W]
    (f : C ⟶ Spec (.of R)) [IsProper f] [Smooth f] [GeometricallyConnected f]
    (i : C ⟶ D) [IsIso i]
    (J : W ≅ pullback (Spec.algebraMap R L) f)
    (a : W ⟶ C) (ha : a = J.hom ≫ pullback.snd (Spec.algebraMap R L) f)
    {Ω Λ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ W)
    (y : Spec (.of Λ) ⟶ pullback (Spec.map (CommRingCat.ofHom (residue R))) f)
    {G : Type (u + 1)} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    (q : π₁ᵉᵗ(y) →ₜ* G) (hq : Function.Bijective q)
    (sigma : Set ℕ) (hp : p ∉ sigma) :
    let s := Spec.map (CommRingCat.ofHom (residue R))
    let b := pullback.snd s f
    ∀ t : fiber (x ≫ a) ≅ fiber (y ≫ b),
    let α := (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
      (fundamentalGroupHom a x)
    let Δ := MixedAbelianProSigma.Quotient (G := G) sigma
    let Δη := MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma
    ∃ (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ i) →ₜ* AbelianProPQuotient p G)
      (u : π₁ᵉᵗ(y ≫ b) →ₜ* Δ) (sp : Δη →ₜ* Δ),
      (∀ v, r (fundamentalGroupHom b y v) = TopologicalAbelianization.mk G (q v)) ∧
      (∀ v, (primaryQuotientPair p (TopologicalAbelianization G) (r v)).1 =
        rₚ (fundamentalGroupHom i (y ≫ b) v)) ∧
      u.comp (fundamentalGroupHom b y) = (MixedAbelianProSigma.mk sigma).comp q ∧
      (TopologicalAbelianization.mkₜ Δ).comp u =
        (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp r ∧
      sp.comp (MixedAbelianProSigma.mk sigma) = u.comp α ∧
      Function.Surjective sp ∧ FiniteSpecializationFactorCriterion sp ∧
      let m := TopologicalAbelianization.lift (r.comp α)
      Function.Surjective m ∧ HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) m.ker ∧
      m.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ)
        (TopologicalAbelianization (π₁ᵉᵗ(x))) ∧
      (TopologicalAbelianization.map sp).comp
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)) =
        (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp m ∧
      (∀ u' : π₁ᵉᵗ(y ≫ b) →ₜ* Δ,
        (u'.comp (fundamentalGroupHom b y) = (MixedAbelianProSigma.mk sigma).comp q ∧
          (TopologicalAbelianization.mkₜ Δ).comp u' =
            (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp r) → u' = u) := by
  intro s b t α Δ Δη
  let : ConnectedSpace (pullback s f : Scheme) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (pullback.fst s f)
  obtain ⟨B, hB⟩ := exists_properComplete_closedProjectionEquiv R f y
  let H := ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2 q.toMonoidHom q.continuous hq
  let E := B.symm.trans H
  let h := ContinuousMonoidHom.ofClass E
  have hb (v : π₁ᵉᵗ(y)) : h (fundamentalGroupHom b y v) = q v := by
    change H (B.symm (fundamentalGroupHom b y v)) = _
    rw [← hB, B.symm_apply_apply]
    rfl
  let A := namedModelPointedGroupEquiv (asIso i) (y ≫ b) ((y ≫ b) ≫ i) rfl
  let r := (TopologicalAbelianization.mkₜ G).comp h
  let P := ContinuousMonoidHom.quotientMk
    (proCResidualCore (FiniteGroupClass.pGroup p) (TopologicalAbelianization G))
  let rₚ := (P.comp r).comp (ContinuousMonoidHom.ofClass A.symm)
  let u := (MixedAbelianProSigma.mk sigma).comp h
  let sp := MixedAbelianProSigma.map sigma (h.comp α)
  have hr (v : π₁ᵉᵗ(y)) : r (fundamentalGroupHom b y v) =
      TopologicalAbelianization.mk G (q v) :=
    congrArg (TopologicalAbelianization.mk G) (hb v)
  have hPrimary (v : π₁ᵉᵗ(y ≫ b)) :
      (primaryQuotientPair p (TopologicalAbelianization G) (r v)).1 =
        rₚ (fundamentalGroupHom i (y ≫ b) v) := by
    change P (r v) = P (r (A.symm (A v)))
    rw [A.symm_apply_apply]
  have hu : u.comp (fundamentalGroupHom b y) = (MixedAbelianProSigma.mk sigma).comp q :=
    ContinuousMonoidHom.ext fun v => congrArg (MixedAbelianProSigma.mk sigma) (hb v)
  have hAb : (TopologicalAbelianization.mkₜ Δ).comp u =
      (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp r :=
    ContinuousMonoidHom.ext fun _ => rfl
  have hsp : sp.comp (MixedAbelianProSigma.mk sigma) = u.comp α :=
    ContinuousMonoidHom.ext fun _ => rfl
  obtain ⟨hSurj, hFin, hAbSurj, hProP, hKer⟩ :=
    properComplete_relativeMixedComparison R K L p f J a ha x y (y ≫ b) t E sigma hp
  have hAbSq := abelianizationMap_specialization_comp
    (MixedAbelianProSigma.mk sigma) (MixedAbelianProSigma.mk sigma) α u sp hsp r hAb
  refine ⟨r, rₚ, u, sp, hr, hPrimary, hu, hAb, hsp, hSurj, hFin, hAbSurj, hProP,
    hKer, hAbSq, ?_⟩
  intro u' hu'
  apply ContinuousMonoidHom.ext
  intro z
  obtain ⟨v, rfl⟩ := B.surjective z
  rw [hB]
  exact DFunLike.congr_fun (hu'.1.trans hu.symm) v

end AnabelianGeometry.WeightFiltration
