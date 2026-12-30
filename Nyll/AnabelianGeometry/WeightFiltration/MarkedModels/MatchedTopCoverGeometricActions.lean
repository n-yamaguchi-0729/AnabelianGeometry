module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.MatchedArithmeticCoverPrimaryLifts
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.MatchedCoverPrimaryGaloisAction

/-! # Simultaneous coefficient and deck equivariance on the matched covers -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

universe u v

private theorem commute_conjugate_right {X Y : Type*} (e : X ≃ Y)
    (f : X → X) (F G : Y → Y) (hf : ∀ x, e (f x) = F (e x))
    (hFG : Function.Commute F G) :
    Function.Commute f (fun x => e.symm (G (e x))) := by
  intro x
  apply e.injective
  calc
    e (f (e.symm (G (e x)))) = F (e (e.symm (G (e x)))) := hf _
    _ = F (G (e x)) := congrArg F (e.apply_symm_apply _)
    _ = G (F (e x)) := hFG (e x)
    _ = G (e (f x)) := congrArg G (hf x).symm
    _ = e (e.symm (G (e (f x)))) := (e.apply_symm_apply _).symm

variable (sigma sigma' : Set ℕ) {P P' : Type (u + 1)}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [TotallyDisconnectedSpace P]
  [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P'] [T2Space P']
  [TotallyDisconnectedSpace P'] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) (π' : P' →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
  [CompactSpace π'.toMonoidHom.ker]
  (e : TwoPrimeSet.ArithmeticQuotient sigma sigma' π.toMonoidHom.ker ≃ₜ*
    TwoPrimeSet.ArithmeticQuotient sigma sigma' π'.toMonoidHom.ker)
  (he : ∀ g, TwoPrimeSet.arithmeticProjection sigma sigma' π' (e g) =
    TwoPrimeSet.arithmeticProjection sigma sigma' π g)
  (U : OpenNormalSubgroup (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma' π))
  (ℓ : ℕ) [Fact ℓ.Prime]

local notation "V" => TwoPrimeSet.abelianFirstCoverSectionOfMarked sigma sigma' π π' e he U
local notation "B₁" => TwoPrimeSet.abelianFirstTopCoverGeometric sigma sigma' π U
local notation "B₂" => TwoPrimeSet.abelianFirstTopCoverGeometric sigma sigma' π' V
local notation "T₁" => TwoPrimeSet.abelianFirstTopCoverPrimaryAction sigma sigma' π U ℓ
local notation "T₂" => TwoPrimeSet.abelianFirstTopCoverPrimaryAction sigma sigma' π' V ℓ
local notation "H₁" => TwoPrimeSet.abelianFirstTopCoverOriginal sigma sigma' π U
local notation "H₂" => TwoPrimeSet.abelianFirstTopCoverOriginal sigma sigma' π' V
local notation "q₁" => TwoPrimeSet.arithmeticMk sigma sigma' π.toMonoidHom.ker
local notation "q₂" => TwoPrimeSet.arithmeticMk sigma sigma' π'.toMonoidHom.ker

variable (K κ : Type u) [Field K] [Field κ] [Algebra K κ] [IsSepClosure K κ]
  {W₁ W₂ : Scheme.{u}} [CompactSpace W₁] [QuasiSeparatedSpace W₁]
  [CompactSpace W₂] [QuasiSeparatedSpace W₂]
  (w₁ : W₁ ⟶ Spec (.of K)) (w₂ : W₂ ⟶ Spec (.of K))
  [ConnectedSpace (Limits.pullback (Spec.algebraMap K κ) w₁ : Scheme)]
  [ConnectedSpace (Limits.pullback (Spec.algebraMap K κ) w₂ : Scheme)]
  {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (z₁ : Spec (.of Ω₁) ⟶ Limits.pullback (Spec.algebraMap K κ) w₁)
  (z₂ : Spec (.of Ω₂) ⟶ Limits.pullback (Spec.algebraMap K κ) w₂)

local notation "y₁" => z₁ ≫ Limits.pullback.snd (Spec.algebraMap K κ) w₁
local notation "y₂" => z₂ ≫ Limits.pullback.snd (Spec.algebraMap K κ) w₂
local notation "p₁" => arithmeticFundamentalGroupHom K κ w₁ y₁
local notation "p₂" => arithmeticFundamentalGroupHom K κ w₂ y₂
local notation "D₁" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom p₁)
local notation "D₂" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom p₂)
local notation "L₁" => AbelianProPQuotient ℓ (π₁ᵉᵗ(z₁))
local notation "L₂" => AbelianProPQuotient ℓ (π₁ᵉᵗ(z₂))
local notation "G₁" => geometricPrimaryArithmeticKernelEquiv K κ w₁ z₁ ℓ
local notation "G₂" => geometricPrimaryArithmeticKernelEquiv K κ w₂ z₂ ℓ

/-- The primary comparison of the two original geometric covers respects
the coefficient labels and every pair of matching geometric deck actions. -/
theorem exists_matchedTopCoverGeometricPrimaryEquiv
    (t₁ : π₁ᵉᵗ(y₁) →* P) (t₂ : π₁ᵉᵗ(y₂) →* P')
    (ht₁ : t₁.range = (H₁ : Subgroup P)) (ht₂ : t₂.range = (H₂ : Subgroup P'))
    (ι : Gal(κ/K) →* Γ) (hι : Function.Injective ι) (c₁ c₂ : Gal(κ/K))
    (hc₁ : ∀ g, ι (p₁ g) = ι c₁ * π (t₁ g) * (ι c₁)⁻¹)
    (hc₂ : ∀ g, ι (p₂ g) = ι c₂ * π' (t₂ g) * (ι c₂)⁻¹)
    (A₁ : AbelianProPQuotient ℓ D₁ ≃ₜ* AbelianProPQuotient ℓ B₁)
    (A₂ : AbelianProPQuotient ℓ D₂ ≃ₜ* AbelianProPQuotient ℓ B₂)
    (hA₁ : ∀ g a, A₁ (TwoPrimeSet.primaryConjugation ℓ D₁ g a) = T₁ (t₁ g) (A₁ a))
    (hA₂ : ∀ g a, A₂ (TwoPrimeSet.primaryConjugation ℓ D₂ g a) = T₂ (t₂ g) (A₂ a))
    (hsub : sigma ⊆ sigma') (hℓ : ℓ ∈ sigma) :
    ∃ M : L₁ ≃ₜ* L₂,
      (∀ γ v, M (geometricPrimaryGaloisAut K κ w₁ z₁ ℓ γ v) =
        geometricPrimaryGaloisAut K κ w₂ z₂ ℓ γ (M v)) ∧
      ∀ (g : π.toMonoidHom.ker) (g' : π'.toMonoidHom.ker),
        TwoPrimeSet.abelianFirstOpenDeckEquivOfMarked sigma sigma' π π' e he U
            (TwoPrimeSet.abelianFirstTopDeckClass sigma sigma' π U g) =
          TwoPrimeSet.abelianFirstTopDeckClass sigma sigma' π' V g' →
        ∀ (d₁ : L₁ → L₁) (d₂ : L₂ → L₂),
          (∀ a, A₁ (G₁ (d₁ a)) = T₁ g.val (A₁ (G₁ a))) →
          (∀ a, A₂ (G₂ (d₂ a)) = T₂ g'.val (A₂ (G₂ a))) →
          ∀ a, M (d₁ a) = d₂ (M a) := by
  obtain ⟨F, hF⟩ := TwoPrimeSet.exists_topCoverPrimaryComparison_of_marked
    sigma sigma' π U π' e he hsub ℓ hℓ
  let J : AbelianProPQuotient ℓ D₁ ≃ₜ* AbelianProPQuotient ℓ D₂ :=
    A₁.trans (F.trans A₂.symm)
  let γ : Gal(κ/K) := c₂ * c₁⁻¹
  let M : L₁ ≃ₜ* L₂ := matchedCoverPrimaryEquiv K κ w₁ w₂ z₁ z₂ ℓ J γ
  have hJ := TwoPrimeSet.topCoverMarked_arithmeticModelPrimaryLifts sigma sigma' π π' e he U
    (R := π₁ᵉᵗ(y₁)) (R' := π₁ᵉᵗ(y₂)) ℓ ι hι (p₁) (p₂)
    t₁ t₂ c₁ c₂ ht₁ ht₂ hc₁ hc₂ A₁ A₂ hA₁ hA₂ F hF
  refine ⟨M, ?_, ?_⟩
  · intro s a
    exact matchedCoverPrimaryEquiv_equivariant K κ w₁ w₂ z₁ z₂ ℓ J γ hJ s a
  intro g g' hdeck d₁ d₂ hd₁ hd₂ a
  obtain ⟨g₀, hm, h₀⟩ := TwoPrimeSet.exists_topCoverMarked_geometricLift
    sigma sigma' π π' e he U g
  have hF' (v : AbelianProPQuotient ℓ B₁) : F (T₁ g.val v) = T₂ g'.val (F v) :=
    (hF g.val g₀.val hm v).trans
      (TwoPrimeSet.abelianFirstTopCoverPrimaryAction_eq_of_deckClass sigma sigma' π' V ℓ
        g₀ g' (h₀.symm.trans hdeck) (F v))
  let R : L₁ ≃ₜ* L₂ := matchedCoverPrimaryEquivRaw K κ w₁ w₂ z₁ z₂ ℓ J
  have hR (v : L₁) : A₂ (G₂ (R v)) = F (A₁ (G₁ v)) :=
    (congrArg A₂ (matchedCoverPrimaryEquivRaw_kernel K κ w₁ w₂ z₁ z₂ ℓ J v)).trans
      (A₂.apply_symm_apply _)
  have hRdeck (v : L₁) : R (d₁ v) = d₂ (R v) := by
    apply (G₂).injective
    apply (A₂).injective
    rw [hR, hd₂, hR, hd₁, hF']
  obtain ⟨b, hb⟩ := (arithmetic_exactSequence_of_isSepClosure K κ W₂ w₂ z₂).2.1 γ⁻¹
  let S : AbelianProPQuotient ℓ D₂ → AbelianProPQuotient ℓ D₂ :=
    fun v => A₂.symm (T₂ g'.val (A₂ v))
  have hS (v : L₂) : G₂ (d₂ v) = S (G₂ v) := by
    apply (A₂).injective
    rw [hd₂]
    exact (A₂.apply_symm_apply _).symm
  have ht : t₂ b ∈ H₂ := by
    change t₂ b ∈ (H₂ : Subgroup P')
    rw [← ht₂]
    exact ⟨b, rfl⟩
  have hcomm : Function.Commute (TwoPrimeSet.primaryConjugation ℓ D₂ b) S :=
    commute_conjugate_right A₂.toMulEquiv.toEquiv
      (TwoPrimeSet.primaryConjugation ℓ D₂ b) (T₂ (t₂ b)) (T₂ g'.val) (hA₂ b)
      (TwoPrimeSet.abelianFirstTopCoverPrimaryAction_commute sigma sigma' π' V ℓ (t₂ b) ht g')
  exact matchedCoverPrimaryEquiv_deck_of_target_lift K κ w₁ w₂ z₁ z₂ ℓ J γ
    d₁ d₂ S hRdeck hS b hb hcomm a

end EtaleFundamentalGroups.Tame
