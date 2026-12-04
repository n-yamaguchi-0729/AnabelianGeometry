/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativeSpecializationSourceIso
public import Nyll.ProCGroups.Abelian.SigmaMixedMap
public import Nyll.ProCGroups.Abelian.SigmaMixedSpecializationTransport
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationKernelFormula
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # Mixed specialization on an identified geometric fibre -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

universe u

variable {W X S : Scheme.{u}} {Ω Λ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ]
  [ConnectedSpace W] (J : W ≅ X) (a : W ⟶ S) (b : X ⟶ S) (h : a = J.hom ≫ b)
  (x : Spec (.of Ω) ⟶ W) (y : Spec (.of Λ) ⟶ S)
  (t : fiber (x ≫ a) ≅ fiber y)

local notation "x'" => x ≫ J.hom
local notation "t'" => relativePathOfSourceIso J a b h x y t
local notation "α" => ContinuousMonoidHom.comp
  (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)) (fundamentalGroupHom a x)
local notation "α'" => ContinuousMonoidHom.comp
  (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t')) (fundamentalGroupHom b x')

/-- Transporting the actual mixed specialization to a specified source presentation
retains its relative lift, its full abelianization and the finite quotient criterion. -/
theorem exists_relativeMixedSpecialization_of_sourceIso
    {H : Type (u + 1)} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] (sigma : Set ℕ)
    (r : π₁ᵉᵗ(y) →ₜ* TopologicalAbelianization H)
    (v : π₁ᵉᵗ(y) →ₜ* MixedAbelianProSigma.Quotient (G := H) sigma)
    (sp : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x')) sigma →ₜ*
      MixedAbelianProSigma.Quotient (G := H) sigma)
    (hs : Function.Surjective sp) (hc : FiniteSpecializationFactorCriterion sp)
    (hr : (TopologicalAbelianization.map sp).comp
        (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)) =
      (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp
        (TopologicalAbelianization.lift (r.comp (α'))))
    (hsp : sp.comp (MixedAbelianProSigma.mk sigma) = v.comp (α')) :
    let G := π₁ᵉᵗ(x)
    let Δ := MixedAbelianProSigma.Quotient (G := G) sigma
    let m : G →ₜ* Δ := MixedAbelianProSigma.mk sigma
    ∃ s : Δ →ₜ* MixedAbelianProSigma.Quotient (G := H) sigma,
      s.comp m = v.comp (α) ∧ Function.Surjective s ∧ FiniteSpecializationFactorCriterion s ∧
      (TopologicalAbelianization.map s).comp (TopologicalAbelianization.map m) =
        (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp
          (TopologicalAbelianization.lift (r.comp (α))) ∧
      s.ker = sInf {N : Subgroup Δ | ∃ U : OpenNormalSubgroup Δ, (U : Subgroup Δ) = N ∧
        (TopologicalAbelianization.map s).ker ≤
          (TopologicalAbelianization.map U.quotientProj).ker} := by
  intro G Δ m
  let e := namedModelPointedGroupEquiv J x (x ≫ J.hom) rfl
  let E := MixedAbelianProSigma.congr sigma e
  let s := sp.comp (ContinuousMonoidHom.toContinuousMonoidHom E)
  have hE (z : G) : E (m z) = MixedAbelianProSigma.mk sigma (e z) :=
    MixedAbelianProSigma.congr_apply_mk sigma e z
  have hα (z : G) : (α') (e z) = (α) z :=
    DFunLike.congr_fun (relativeHom_comp_sourceIso J a b h x y t) z
  have hsm : s.comp m = v.comp (α) := by
    apply ContinuousMonoidHom.ext
    intro z
    change sp (E (m z)) = v ((α) z)
    rw [hE]
    exact (DFunLike.congr_fun hsp (e z)).trans (congrArg v (hα z))
  have hs' : Function.Surjective s := hs.comp E.surjective
  have hc' : FiniteSpecializationFactorCriterion s :=
    finiteSpecializationFactorCriterion_comp_equiv sp E hc
  have hAb : (TopologicalAbelianization.map s).comp (TopologicalAbelianization.map m) =
      (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp
        (TopologicalAbelianization.lift (r.comp (α))) := by
    apply TopologicalAbelianization.hom_ext
    intro z
    change TopologicalAbelianization.mk _ (sp (E (m z))) =
      TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) (r ((α) z))
    rw [hE]
    have hh := DFunLike.congr_fun hr (TopologicalAbelianization.mk _ (e z))
    change TopologicalAbelianization.mk _ (sp (MixedAbelianProSigma.mk sigma (e z))) =
      TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) (r ((α') (e z))) at hh
    rw [hα] at hh
    exact hh
  let : TotallyDisconnectedSpace Δ :=
    totallyDisconnectedSpace_quotient_closedNormal (kernel sigma G) (kernel_isClosed sigma)
  refine ⟨s, hsm, hs', hc', hAb, ker_eq_sInf_openNormal_over_abelianization s hs' ?_⟩
  intro U hU z hz
  obtain ⟨l, hl⟩ := (hc' (Δ ⧸ (U : Subgroup Δ)) U.quotientProj U.quotientProj_surjective).2 hU
  apply OpenNormalSubgroup.quotientProj_eq_one_iff.mp
  have h := DFunLike.congr_fun hl z
  change l (s z) = U.quotientProj z at h
  rw [show s z = 1 from hz, map_one] at h
  exact h.symm

end AnabelianGeometry.WeightFiltration
