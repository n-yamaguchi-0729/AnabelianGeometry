/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.H1FiniteCover
public import Nyll.EtaleFundamentalGroups.Cohomology.PointedH1Pullback
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1Comparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.DeckFundamentalGroup
public import Nyll.EtaleFundamentalGroups.Cohomology.SigmaQuotientCharacters

/-!
# Deck pullback detected in an actual quotient of the fundamental group

The cover represents the full original preimage of the quotient subgroup. Actual finite
characters descend across its projection kernel. The pointed deck comparison therefore
identifies its original H1 action with conjugation on the full Sigma residual quotient
downstairs.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.ProC

namespace EtaleFundamentalGroups.Cohomology

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

universe u v

/-- Sigma-trivial quotient conjugation fixes actual finite H1 whenever the
original cover characters kill the actual restricted projection kernel. -/
theorem constantH1Pullback_deck_eq_self_of_sigmaQuotientAction_eq_one
    {S : Scheme.{u}} [ConnectedSpace S]
    (A : FiniteEtale S) [ConnectedSpace A.left]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ A.left)
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (f : Aut (FiniteEtale.fiber (X := S) (xi ≫ A.hom)) →ₜ* H)
    (hf : Function.Surjective f)
    (sigma : Set ℕ) (N : Subgroup H) [N.Normal] (hN : IsClosed (N : Set H))
    (e : Aut (FiniteEtale.fiber xi) ≃ₜ* N.comap f.toMonoidHom)
    (he : ∀ a : Aut (FiniteEtale.fiber xi),
      (e a : Aut (FiniteEtale.fiber (X := S) (xi ≫ A.hom))) =
        FiniteEtale.fundamentalGroupHom A.hom xi a)
    (σ : Aut A) (g : Aut (FiniteEtale.fiber (X := S) (xi ≫ A.hom)))
    (h : (FiniteEtale.fiber (X := S) (xi ≫ A.hom)).map σ.asIso.hom
      (FiniteEtale.liftedFiberPoint A xi) = g • FiniteEtale.liftedFiberPoint A xi)
    (hg : residualAbelianizationQuotientConjugation
      (FiniteGroupClass.sigmaGroup_fullFormation sigma) N hN
        (QuotientGroup.mk' N (f g)) = 1)
    (p : ℕ) (hp : p.Prime) (hpsigma : p ∈ sigma) (m : ℕ)
    (C : AddCommGrpCat.{u}) [Finite C]
    (hpow : ∀ c : Multiplicative C, c ^ (p ^ m) = 1)
    (hkill : let _ : TopologicalSpace (Multiplicative C) := ⊥
      ∀ χ : N.comap f.toMonoidHom →ₜ* Multiplicative C,
        (ContinuousMonoidHom.restrictPreimage f N).toMonoidHom.ker ≤ χ.toMonoidHom.ker)
    (c : Sheaf.H.{u} ((constantSheaf A.left.smallEtaleTopology AddCommGrpCat.{u}).obj C) 1) :
    constantCohomologyPullback σ.asIso.hom.left C 1 c = c := by
  let : TopologicalSpace (Multiplicative C) := ⊥
  let : DiscreteTopology (Multiplicative C) := ⟨rfl⟩
  let χ := h1Character C xi c
  let es : N.comap f.toMonoidHom →ₜ* Aut (FiniteEtale.fiber xi) :=
    ⟨e.symm.toMonoidHom, e.symm.continuous⟩
  let φ := χ.comp es
  let ρ := residualAbelianizationQuotientConjugation
    (FiniteGroupClass.sigmaGroup_fullFormation sigma) N hN
  have hgInv : ρ (QuotientGroup.mk' N (f g⁻¹)) = 1 := by
    have hg' : ρ (QuotientGroup.mk' N (f g)) = 1 := hg
    simp only [map_inv, hg', inv_one]
  apply h1Character_injective C xi
  apply ContinuousMonoidHom.ext
  intro a
  let t := FiniteEtale.deckPointedGeometricFiberIso A xi σ g h
  let d := autHomOfCompIso (FiniteEtale.pullback σ.asIso.hom.left) t
  have hd : e (d a) = MulAut.conjNormal g⁻¹ (e a) := by
    apply Subtype.ext
    change (e (d a) : Aut (FiniteEtale.fiber (X := S) (xi ≫ A.hom))) =
      g⁻¹ * (e a : Aut (FiniteEtale.fiber (X := S) (xi ≫ A.hom))) * (g⁻¹)⁻¹
    rw [he, he, inv_inv]
    exact FiniteEtale.fundamentalGroupHom_deckPointed A xi σ g h a
  have hφ := character_conj_eq_of_sigmaResidualAction_quotient
    f hf sigma N hN g⁻¹ hgInv p hp hpsigma m φ (hkill φ) hpow (e a)
  have hχ : χ (d a) = χ a := by
    have hφ' := (congrArg φ hd).trans hφ
    change χ (e.symm (e (d a))) = χ (e.symm (e a)) at hφ'
    simpa only [e.symm_apply_apply] using hφ'
  have hn := congrArg
    (fun ψ : Aut (FiniteEtale.fiber xi) →ₜ* Multiplicative C => ψ a)
    (h1Character_pointedSchemePullback σ.asIso.hom.left C xi xi t c)
  exact hn.symm.trans hχ

end EtaleFundamentalGroups.Cohomology
