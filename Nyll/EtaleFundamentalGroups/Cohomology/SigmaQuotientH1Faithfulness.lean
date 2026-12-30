/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.SigmaQuotientDeckComparison
public import Nyll.EtaleFundamentalGroups.Cohomology.SigmaH1Faithfulness
public import Nyll.EtaleFundamentalGroups.GaloisCategories.TrivialMonodromy
public import Nyll.EtaleFundamentalGroups.GaloisCategories.PointStabilizerMorphism

/-!
# Full Sigma normal-quotient faithfulness from original quotient-cover geometry

Open normal subgroups downstairs are realized by the actual covers of their original etale
preimages. Their projection kernel fixes every fiber point. Original geometric deck
faithfulness and finite-character descent then prove injectivity on the full Sigma residual
abelianization.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.ProC

namespace EtaleFundamentalGroups.Cohomology

universe u v

/-- A quotient's actual monodromy-trivial covers and their original finite H1
actions detect every normal quotient's full Sigma residual conjugation action. -/
theorem sigmaQuotientResidualAction_injective_of_fixedPrime_deckFaithful
    {S : Scheme.{u}} [ConnectedSpace S]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (geom : Spec (.of Ω) ⟶ S)
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (f : Aut (FiniteEtale.fiber geom) →ₜ* H) (hf : Function.Surjective f)
    (sigma : Set ℕ) (p : ℕ) (hp : p.Prime) (hpsigma : p ∈ sigma)
    (C : ℕ → AddCommGrpCat.{u}) [∀ m, Finite (C m)]
    (hpow : ∀ (m : ℕ) (c : Multiplicative (C m)), c ^ (p ^ m) = 1)
    (hkill : ∀ (N : OpenNormalSubgroup H) (m : ℕ),
      let _ : TopologicalSpace (Multiplicative (C m)) := ⊥
      ∀ χ : N.toSubgroup.comap f.toMonoidHom →ₜ* Multiplicative (C m),
        (ContinuousMonoidHom.restrictPreimage f N.toSubgroup).toMonoidHom.ker ≤
          χ.toMonoidHom.ker)
    (hfaithful : ∀ (A : FiniteEtale S) [IsGalois A]
      (xi : Spec (.of Ω) ⟶ A.left) (_hxi : xi ≫ A.hom = geom) (σ : Aut A),
      trivialMonodromy (FiniteEtale.fiber geom) f.toMonoidHom.ker A →
      (∀ (m : ℕ) c, constantCohomologyPullback σ.asIso.hom.left (C m) 1 c = c) → σ = 1)
    (N : OpenNormalSubgroup H) :
    Function.Injective (residualAbelianizationQuotientConjugation
      (FiniteGroupClass.sigmaGroup_fullFormation sigma) N.toSubgroup N.isClosed) := by
  let P := ProCGroups.OpenNormalSubgroup.comap f.toMonoidHom f.continuous_toFun N
  obtain ⟨A, hA, xi, hxi, e, _, he⟩ :=
    FiniteEtale.exists_galoisCover_lift_fundamentalGroup_equiv_openNormal_compatible geom P
  have : IsGalois A := hA
  have : ConnectedSpace A.left := FiniteEtale.connectedSpace_left_of_isConnected A
  subst geom
  let F := FiniteEtale.fiber (X := S) (xi ≫ A.hom)
  let x := FiniteEtale.liftedFiberPoint A xi
  have hstab : MulAction.stabilizer (Aut F) x = P.toSubgroup :=
    FiniteEtale.liftedFiberPoint_stabilizer_eq_of_groupEquiv (S := S)
      (xi ≫ A.hom) A xi rfl P.toSubgroup e he
  have hmono : trivialMonodromy F f.toMonoidHom.ker A := by
    apply (trivialMonodromy_iff F f.toMonoidHom.ker A).mpr
    intro g hg y
    change g ∈ MulAction.stabilizer (Aut F) y
    rw [← stabilizer_eq_of_isGalois F A x y, hstab]
    change f g ∈ N.toSubgroup
    have hg' : f g = 1 := hg
    rw [hg']
    exact N.one_mem
  apply (injective_iff_map_eq_one _).mpr
  intro q hq
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup q
  obtain ⟨g, rfl⟩ := hf b
  apply (QuotientGroup.eq_one_iff (N := N.toSubgroup) (f g)).mpr
  let σ : Aut A := (evaluationEquivOfIsGalois F A x).symm (g • x)
  have hs : F.map σ.asIso.hom x = g • x :=
    evaluationEquivOfIsGalois_symm_fiber F A x (g • x)
  have hσ : σ = 1 := hfaithful A xi rfl σ hmono (fun m c =>
    constantH1Pullback_deck_eq_self_of_sigmaQuotientAction_eq_one
      A xi f hf sigma N.toSubgroup N.isClosed e he σ g hs hq
      p hp hpsigma m (C m) (hpow m) (hkill N m) c)
  rw [hσ] at hs
  change F.map (𝟙 A) x = g • x at hs
  rw [CategoryTheory.Functor.map_id] at hs
  have hg : g ∈ P.toSubgroup := by
    rw [← hstab]
    exact MulAction.mem_stabilizer_iff.mpr hs.symm
  exact hg

end EtaleFundamentalGroups.Cohomology
