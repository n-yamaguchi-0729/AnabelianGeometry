/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.RelativeAbelianPointedFamily
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.FundamentalGroup
public import Nyll.ProCGroups.Abelian.MaximalAbelianProP

/-! # Changing the closed point in native abelian tame specialization -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

universe u

/-- The full abelian lift and its proper primary coordinate transport
together to any chosen closed geometric point along the same fibre path. -/
theorem relativeTameAbelianLift_repoint_closed
    {k : Type u} [Field k] {X Xₛ U C : Scheme.{u}} [IsIntegral X] [IsIntegral Xₛ]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : Xₛ ⟶ X) [IsOpenImmersion j] (b : Xₛ ⟶ U) (i : U ⟶ C)
    {Ω Λ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (y : Spec (.of Ω) ⟶ Xₛ) (y' : Spec (.of Λ) ⟶ Xₛ)
    (t : fiber y ≅ fiber y') (p : ℕ) [Fact p.Prime]
    (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization (π₁ᵗ(c, j, y)))
    (rₚ : π₁ᵉᵗ((y ≫ b) ≫ i) →ₜ* AbelianProPQuotient p (π₁ᵗ(c, j, y)))
    (hr : ∀ v, r (fundamentalGroupHom b y v) =
      TopologicalAbelianization.mk _ (tameProjection c j y v))
    (hp : ∀ v, (primaryQuotientPair p _ (r v)).1 =
      rₚ (fundamentalGroupHom i (y ≫ b) v)) :
    let t₁ := fiberIsoPushAlong b y y' t
    let t₂ := fiberIsoPushAlong i (y ≫ b) (y' ≫ b) t₁
    let E := TopologicalAbelianization.congr (tameBasepointChange c j t)
    let Eₚ := AbelianProPQuotient.map p
      (ContinuousMonoidHom.toContinuousMonoidHom (tameBasepointChange c j t))
    let r' := (ContinuousMonoidHom.toContinuousMonoidHom E).comp
      (r.comp (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t₁).symm))
    let rₚ' := Eₚ.comp
      (rₚ.comp (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t₂).symm))
    (∀ v, r' (fundamentalGroupHom b y' v) =
      TopologicalAbelianization.mk _ (tameProjection c j y' v)) ∧
    ∀ v, (primaryQuotientPair p _ (r' v)).1 =
      rₚ' (fundamentalGroupHom i (y' ≫ b) v) := by
  intro t₁ t₂ E Eₚ r' rₚ'
  let d := continuousConjAut t
  let d₁ := continuousConjAut t₁
  let d₂ := continuousConjAut t₂
  refine ⟨?_, ?_⟩
  · intro u
    obtain ⟨v, rfl⟩ := d.surjective u
    have h : d₁ (fundamentalGroupHom b y v) = fundamentalGroupHom b y' (d v) :=
      fundamentalGroupHom_conjAut b y y' t v
    rw [← h]
    change E (r (d₁.symm (d₁ (fundamentalGroupHom b y v)))) = _
    rw [d₁.symm_apply_apply, hr, TopologicalAbelianization.congr_apply_mk]
    exact congrArg (TopologicalAbelianization.mk _) (tameBasepointChange_projection c j t v)
  · intro u
    obtain ⟨v, rfl⟩ := d₁.surjective u
    have h : d₂ (fundamentalGroupHom i (y ≫ b) v) = fundamentalGroupHom i (y' ≫ b) (d₁ v) :=
      fundamentalGroupHom_conjAut i (y ≫ b) (y' ≫ b) t₁ v
    rw [← h]
    change (primaryQuotientPair p _ (E (r (d₁.symm (d₁ v))))).1 =
      Eₚ (rₚ (d₂.symm (d₂ (fundamentalGroupHom i (y ≫ b) v))))
    rw [d₁.symm_apply_apply, d₂.symm_apply_apply, ← hp]
    obtain ⟨a, ha⟩ := TopologicalAbelianization.surjective_mk (π₁ᵗ(c, j, y)) (r v)
    rw [← ha]
    rfl

/-- The specialization of the chosen generic point commutes with repointing
at the closed geometric fibre, for the path obtained by pushforward. -/
theorem relativeAbelianSpecialization_repoint_closed
    {k : Type u} [Field k] {X Xₛ U W : Scheme.{u}} [IsIntegral X] [IsIntegral Xₛ]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : Xₛ ⟶ X) [IsOpenImmersion j] (b : Xₛ ⟶ U) (a : W ⟶ U)
    {Ω Λ Ξ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    [Field Ξ] [IsSepClosed Ξ]
    (y : Spec (.of Ω) ⟶ Xₛ) (y' : Spec (.of Λ) ⟶ Xₛ) (x : Spec (.of Ξ) ⟶ W)
    (s : fiber y ≅ fiber y') (t : fiber (x ≫ a) ≅ fiber (y ≫ b))
    (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization (π₁ᵗ(c, j, y))) :
    let s₁ := fiberIsoPushAlong b y y' s
    let E := TopologicalAbelianization.congr (tameBasepointChange c j s)
    let r' := (ContinuousMonoidHom.toContinuousMonoidHom E).comp
      (r.comp (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut s₁).symm))
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom a x)
    let α' := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut (t ≪≫ s₁))).comp
      (fundamentalGroupHom a x)
    ∀ q : TopologicalAbelianization (π₁ᵉᵗ(x)),
      TopologicalAbelianization.lift (r'.comp α') q =
        E (TopologicalAbelianization.lift (r.comp α) q) := by
  intro s₁ E r' α α' q
  obtain ⟨v, rfl⟩ := TopologicalAbelianization.surjective_mk (π₁ᵉᵗ(x)) q
  let z := fundamentalGroupHom a x v
  change E (r ((continuousConjAut s₁).symm ((t ≪≫ s₁).conjAut z))) =
    E (r (continuousConjAut t z))
  rw [Iso.trans_conjAut]
  exact congrArg (fun a => E (r a))
    ((continuousConjAut s₁).symm_apply_apply (continuousConjAut t z))

end AnabelianGeometry.WeightFiltration
