module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GaloisCovers.PointedDeckPrimaryConjugation
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetTopCoverMarkedLifts

/-! # Original deck action on the retained primary cover group -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

universe u v w

variable {X : Scheme.{u}} [ConnectedSpace X] (W : FiniteEtale X)
  (hW : IsGalois W) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (z : Spec (.of Ω) ⟶ W.left)

local instance : ConnectedSpace ((Functor.fromPUnit X).obj W.right : Scheme) :=
  inferInstanceAs (ConnectedSpace X)

variable (sigma sigma' : Set ℕ) {P : Type w}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
  (U : OpenNormalSubgroup (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma' π))
  (f : π₁ᵉᵗ(z ≫ W.hom) →* π.toMonoidHom.ker) (ℓ : ℕ) [Fact ℓ.Prime]

local notation "B" => TwoPrimeSet.abelianFirstTopCoverGeometric sigma sigma' π U
local notation "a" => TwoPrimeSet.abelianFirstTopCoverPrimaryAction sigma sigma' π U ℓ
local notation "d" => finiteEtaleGaloisCoverQuotientMonoidHom (z ≫ W.hom) W hW
  (liftedFiberPoint W z)

/-- Under the original representative comparison, inverse deck pullback is
conjugation by the specified geometric lift. -/
theorem exists_topCoverPrimary_inverseDeckAction
    (A : AbelianProPQuotient ℓ (π₁ᵉᵗ(z)) ≃ₜ* AbelianProPQuotient ℓ B)
    (hA : ∀ u : π₁ᵉᵗ(z), ∃ e : B, e.val = f (fundamentalGroupHom W.hom z u) ∧
      A (AbelianProPQuotient.mk ℓ (π₁ᵉᵗ(z)) u) = AbelianProPQuotient.mk ℓ B e)
    (g : π₁ᵉᵗ(z ≫ W.hom)) :
    let σ : Aut W := (d g).unop
    let b : W.left ⟶ W.left := σ.asIso.inv.left
    ∃ s : FiniteEtale.pullback b ⋙ fiber z ≅ fiber z,
      let t := autHomOfCompIso (FiniteEtale.pullback b) s
      ∀ u : AbelianProPQuotient ℓ (π₁ᵉᵗ(z)),
        A (AbelianProPQuotient.map ℓ t u) = a (f g).val (A u) := by
  intro σ b
  obtain ⟨s, hs⟩ := exists_inverseDeckPointedAction (X := X) (Ω := Ω) W hW z g
  refine ⟨s, ?_⟩
  intro t u
  obtain ⟨v, rfl⟩ := AbelianProPQuotient.surjective_mk ℓ (π₁ᵉᵗ(z)) u
  obtain ⟨e, he, he'⟩ := hA v
  obtain ⟨e', hf, hf'⟩ := hA (t v)
  have ht : fundamentalGroupHom W.hom z (t v) =
      g * fundamentalGroupHom W.hom z v * g⁻¹ := hs v
  rw [AbelianProPQuotient.map_apply_mk, hf', he',
    TwoPrimeSet.abelianFirstTopCoverPrimaryAction_apply_mk]
  apply congrArg (AbelianProPQuotient.mk ℓ B)
  apply Subtype.ext
  apply Subtype.ext
  change e'.val.val = (f g).val * e.val.val * (f g).val⁻¹
  rw [he, hf, ht, map_mul, map_mul, map_inv]
  rfl

end EtaleFundamentalGroups.Tame
