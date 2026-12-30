/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.HenselianProperMixedSpecialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FamilySpecializationDVR

/-! # Proper mixed specialization at the original geometric points -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale IsLocalRing
open EtaleFundamentalGroups.StrictHenselian
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u

/-- The actual strict-local and completion charts supply the proper
mixed criterion over the original chosen geometric specialization.
In particular this applies to the geometric generic and closed points
of a henselian DVR with its original residue field. -/
theorem exists_originalProperMixedSpecialization_finiteCriterion
    {X S : Scheme.{u}} [IsLocallyNoetherian S]
    (f : X ⟶ S) [IsProper f] [Smooth f] [GeometricallyConnected f]
    {K k : Type u} [Field K] [IsAlgClosed K] [Field k] [IsSepClosed k]
    (η₀ : Spec (.of K) ⟶ S) (s₀ : Spec (.of k) ⟶ S)
    (h : η₀ (closedPoint K) ⤳ s₀ (closedPoint k))
    (c : ℕ) [CharP k c] (sigma : Set ℕ) (hc : c = 0 ∨ c ∉ sigma) :
    let pη := pullback.snd η₀ f
    let ps := pullback.snd s₀ f
    ∃ (Ωη : Type u) (_ : Field Ωη) (_ : IsAlgClosed Ωη)
      (Ωs : Type u) (_ : Field Ωs) (_ : IsAlgClosed Ωs)
      (xη : Spec (.of Ωη) ⟶ pullback η₀ f) (xs : Spec (.of Ωs) ⟶ pullback s₀ f)
      (t : fiber (xη ≫ pη) ≅ fiber (xs ≫ ps))
      (sp : π₁ᵉᵗ(xη) →ₜ* π₁ᵉᵗ(xs)),
      (∀ a, fundamentalGroupHom ps xs (sp a) = continuousConjAut t (fundamentalGroupHom pη xη a)) ∧
      Function.Surjective sp ∧
      FiniteSpecializationFactorCriterion (MixedAbelianProSigma.map sigma sp) := by
  intro pη ps
  obtain ⟨ψ, hψ, _⟩ := exists_localGeometricStalk_specifiedSpecializationLift s₀ η₀ h
  obtain ⟨L, hL, hLa, k', hk', hk'a, _, j, D, hD, hH, hDVR, hDr, α, η, o, _, _, _, hdata⟩ :=
    exists_dvrFamily_of_specializationLift f s₀ η₀ h ψ hψ
  let p := Spec.map (CommRingCat.ofHom α) ≫ localGeometricStalkToScheme s₀
  let g := pullback.fst p f
  let γ := Spec.map (CommRingCat.ofHom η) ≫ Spec.algebraMap D (FractionRing D)
  let δ := Spec.map (CommRingCat.ofHom (o.comp (residue D)))
  let jη := pullback.snd γ g ≫ pullback.snd p f
  let js := pullback.snd δ g ≫ pullback.snd p f
  obtain ⟨qη, qs, _, _, hη, _, hs, _, _, hηEq, hsEq, _⟩ := hdata
  let : (FiniteEtale.pullback qη).IsEquivalence := hηEq
  let : (FiniteEtale.pullback qs).IsEquivalence := hsEq
  let : CharP k' c := (j.charP_iff j.injective c).mp inferInstance
  let : CharP (ResidueField D) c := (o.charP_iff o.injective c).mpr inferInstance
  obtain ⟨Ωη, hΩη, hΩηa, Ωs, hΩs, hΩsa, xη, xs, t, sp, hsp, hSurj, hCrit⟩ :=
    exists_dvrProperMixedSpecialization_finiteCriterion D f p η o c sigma hc
  have hη' : qη ≫ pη = jη ≫ 𝟙 X := hη.trans (Category.comp_id jη).symm
  have hs' : qs ≫ ps = js ≫ 𝟙 X := hs.trans (Category.comp_id js).symm
  obtain ⟨tOld, spOld, hTriangle, _, hSurjOld, hCritOld⟩ :=
    exists_transportGeometricSpecialization_finiteCriterion
      qη qs jη js pη ps (𝟙 X) hη' hs' xη xs t sp hsp sigma hCrit hSurj
  exact ⟨Ωη, hΩη, hΩηa, Ωs, hΩs, hΩsa, xη ≫ qη, xs ≫ qs, tOld, spOld,
    hTriangle, hSurjOld, hCritOld⟩

/-- The intersection formula on the original mixed quotient follows from
the criterion and surjectivity of the full geometric specialization. -/
theorem ker_eq_sInf_of_mixedSpecializationCriterion
    {G H : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    (sigma : Set ℕ) (s : G →ₜ* H) (hs : Function.Surjective s)
    (hc : FiniteSpecializationFactorCriterion (MixedAbelianProSigma.map sigma s)) :
    let D := Quotient (G := G) sigma
    let sp := MixedAbelianProSigma.map sigma s
    sp.ker = sInf {N : Subgroup D | ∃ U : OpenNormalSubgroup D, (U : Subgroup D) = N ∧
      (TopologicalAbelianization.map sp).ker ≤
        (TopologicalAbelianization.map U.quotientProj).ker} := by
  intro D sp
  let : TotallyDisconnectedSpace D :=
    totallyDisconnectedSpace_quotient_closedNormal (kernel sigma G) (kernel_isClosed sigma)
  let : T2Space (Quotient (G := H) sigma) := by
    have : IsClosed (kernel sigma H : Set H) := kernel_isClosed sigma
    infer_instance
  have hsp : Function.Surjective sp := by
    intro y
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma H) y
    obtain ⟨a, rfl⟩ := hs z
    exact ⟨MixedAbelianProSigma.mk sigma a, map_apply_mk sigma s a⟩
  exact ker_eq_sInf_of_finiteSpecializationFactorCriterion sp hsp hc

end AnabelianGeometry.WeightFiltration
