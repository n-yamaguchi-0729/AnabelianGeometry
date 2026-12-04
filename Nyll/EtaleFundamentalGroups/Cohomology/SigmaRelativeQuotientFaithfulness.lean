/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.SigmaQuotientH1Faithfulness
public import Nyll.ProCGroups.Topologies.RestrictedPreimageCharacters
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativeMonodromyComposition
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupFundamentalGroup
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.AbFaithfulness

/-!
# Full Sigma faithfulness from actual relative covering actions

Every open subgroup of the original quotient is realized by the actual connected cover of
its original preimage. Character killing and relative deck faithfulness then apply to every
normal subgroup of that open subgroup.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients

namespace EtaleFundamentalGroups.Cohomology

universe u v

/-- Relative actual covering actions and original closed-subgroup characters
supply the full, all-open-subgroups Sigma-ab-faithfulness conclusion. -/
theorem isSigmaAbFaithful_quotient_of_relative_deckFaithful
    {S : Scheme.{u}} [ConnectedSpace S]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (η : Spec (.of Ω) ⟶ S)
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (f : Aut (FiniteEtale.fiber η) →ₜ* G) (hf : Function.Surjective f)
    (sigma : Set ℕ) (p : ℕ) (hp : p.Prime) (hpsigma : p ∈ sigma)
    (C : ℕ → AddCommGrpCat.{u}) [∀ m, Finite (C m)]
    (hpow : ∀ (m : ℕ) (c : Multiplicative (C m)), c ^ (p ^ m) = 1)
    (hkill : ∀ (L : Subgroup G), IsClosed (L : Set G) → ∀ m : ℕ,
      let _ : TopologicalSpace (Multiplicative (C m)) := ⊥
      ∀ χ : L.comap f.toMonoidHom →ₜ* Multiplicative (C m),
        (ContinuousMonoidHom.restrictPreimage f L).toMonoidHom.ker ≤ χ.toMonoidHom.ker)
    (hfaithful : ∀ (B : FiniteEtale S) [IsConnected B] [ConnectedSpace B.left]
      (y : Spec (.of Ω) ⟶ B.left) (hy : y ≫ B.hom = η)
      (R : Subgroup (Aut (FiniteEtale.fiber y))),
      f.toMonoidHom.ker.comap
        (FiniteEtale.pointedFundamentalGroupHom B.hom y η hy).toMonoidHom ≤ R →
      trivialMonodromy (FiniteEtale.fiber η) f.toMonoidHom.ker B →
      ∀ (A : FiniteEtale B.left) [IsGalois A]
        (x : Spec (.of Ω) ⟶ A.left) (_hx : x ≫ A.hom = y) (σ : Aut A),
        trivialMonodromy (FiniteEtale.fiber y) R A →
        (∀ m c, constantCohomologyPullback σ.asIso.hom.left (C m) 1 c = c) → σ = 1) :
    IsSigmaAbFaithful sigma G := by
  intro H
  have : IsTopologicalGroup H := inferInstanceAs (IsTopologicalGroup H.toSubgroup)
  have : CompactSpace H := H.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  intro N
  let P := H.comap f.toMonoidHom f.continuous_toFun
  obtain ⟨B, hBconn, y, hy, e0, he0⟩ :=
    FiniteEtale.exists_connectedCover_lift_fundamentalGroup_equiv_openSubgroup η P
  have : ConnectedSpace B.left := hBconn
  have : IsConnected B := FiniteEtale.isConnected_of_connectedSpace_left B
  let e : Aut (FiniteEtale.fiber y) ≃ₜ* H.toSubgroup.comap f.toMonoidHom := e0
  let i := FiniteEtale.pointedFundamentalGroupHom B.hom y η hy
  have hei : ∀ b, (e b).val = i b := fun b =>
    (he0 b).trans (FiniteEtale.pointedFundamentalGroupHom_apply B.hom y η hy b).symm
  let q : Aut (FiniteEtale.fiber y) →ₜ* H.toSubgroup :=
    (ContinuousMonoidHom.restrictPreimage f H.toSubgroup).comp
      (e : Aut (FiniteEtale.fiber y) →ₜ* H.toSubgroup.comap f.toMonoidHom)
  have hq : Function.Surjective q :=
    (ContinuousMonoidHom.restrictPreimage_surjective f hf H.toSubgroup).comp e.surjective
  have hBmono : trivialMonodromy (FiniteEtale.fiber η) f.toMonoidHom.ker B := by
    let z := (FiniteEtale.fiberObjEquivHom η B).symm (Over.homMk y hy)
    apply trivialMonodromy_of_normal_le_stabilizer
      (FiniteEtale.fiber η) f.toMonoidHom.ker B z
    intro g hg
    rw [← FiniteEtale.pointedFundamentalGroupHom_range_eq_stabilizer B y η hy]
    have hgP : g ∈ P.toSubgroup := by
      change f g ∈ H.toSubgroup
      have hg' : f g = 1 := hg
      rw [hg']
      exact H.one_mem
    obtain ⟨b, hb⟩ := e.surjective (⟨g, hgP⟩ : P)
    exact ⟨b, (hei b).symm.trans (congrArg Subtype.val hb)⟩
  apply sigmaQuotientResidualAction_injective_of_fixedPrime_deckFaithful
    y q hq sigma p hp hpsigma C hpow ?_ ?_ N
  · intro L m t χ
    exact ContinuousMonoidHom.restricted_character_kernel_of_original f H.toSubgroup e
      (fun L hL ψ => hkill L hL m ψ) L.toSubgroup L.isClosed χ
  · intro A hA x hx σ hmono hσ
    apply hfaithful B y hy q.toMonoidHom.ker ?_ hBmono A x hx σ hmono hσ
    intro b hb
    apply Subtype.ext
    change f (e b).val = 1
    rw [hei]
    exact hb

end EtaleFundamentalGroups.Cohomology
