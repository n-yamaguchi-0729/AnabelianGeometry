/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.GeometricBasePoint
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.GenericEtaleMixedFirstSquare
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.GenericEtaleMixedTransport
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedFirstRealization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceBasePointComparison
public import Nyll.ProCGroups.Abelian.ArithmeticMixedFirstMap
public import Nyll.ProCGroups.Abelian.FirstInnerProjectionEquiv
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-! # Transporting the first realization back to the original geometric base points -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

open AnabelianGeometry.ArithmeticIsomorphisms

/-- Change both paths while keeping the realizing map of schemes. -/
private theorem exists_repointed_fiberIso
    {X Y : Scheme} (u : X ⟶ Y)
    {Ω Ω' Λ Λ' : Type} [Field Ω] [Field Ω'] [Field Λ] [Field Λ']
    {x : Spec (.of Ω) ⟶ X} {x' : Spec (.of Ω') ⟶ X}
    {y : Spec (.of Λ) ⟶ Y} {y' : Spec (.of Λ') ⟶ Y}
    (a : fiber x ≅ fiber x') (b : fiber y ≅ fiber y')
    (s' : fiber (x' ≫ u) ≅ fiber y') :
    ∃ s : fiber (x ≫ u) ≅ fiber y, ∀ g : π₁ᵉᵗ(x),
      continuousConjAut b (continuousConjAut s (fundamentalGroupHom u x g)) =
        continuousConjAut s' (fundamentalGroupHom u x' (continuousConjAut a g)) := by
  let t := (pullbackFiberIso u x).symm ≪≫
    Functor.isoWhiskerLeft (pullback u) a ≪≫ pullbackFiberIso u x'
  let s := (t ≪≫ s') ≪≫ b.symm
  have hs : s ≪≫ b = t ≪≫ s' := by
    dsimp only [s]
    rw [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  refine ⟨s, ?_⟩
  intro g
  change b.conjAut (s.conjAut (fundamentalGroupHom u x g)) =
    s'.conjAut (fundamentalGroupHom u x' (a.conjAut g))
  rw [← Iso.trans_conjAut, hs, Iso.trans_conjAut]
  exact congrArg s'.conjAut (fundamentalGroupHom_conjAut u x x' a g)

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
  {C₁ C₂ U₁ U₂ : Scheme} (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂)
  [IsIntegral U₁] [IsIntegral U₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
  {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
  (x₁ : Spec (.of Ω) ⟶ U₁) (x₂ : Spec (.of Λ) ⟶ U₂)

local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) x₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) x₂

local notation "η₁" => U₁.genericExtensionMorphism (SeparableClosure U₁.functionField)
local notation "η₂" => U₂.genericExtensionMorphism (SeparableClosure U₂.functionField)
local notation "a₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) η₁
local notation "a₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) η₂

/-- A realization for the canonical generic transport induces a realization
of the given marked isomorphism at its two original geometric base points. -/
theorem etaleMixedFirstRealization_of_generic
    (sigma : Set ℕ)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z)
    (hreal :
      let A := genericEtaleMixedTransport k κ (j₁ ≫ c₁) x₁ (j₂ ≫ c₂) x₂ sigma e he
      EtaleMixedFirstRealization k κ c₁ c₂ j₁ j₂ η₁ η₂ sigma A.val A.property) :
    EtaleMixedFirstRealization k κ c₁ c₂ j₁ j₂ x₁ x₂ sigma e he := by
  let A := genericEtaleMixedTransport k κ (j₁ ≫ c₁) x₁ (j₂ ≫ c₂) x₂ sigma e he
  let L := etaleToGenericOverEquiv k κ (j₁ ≫ c₁) x₁
  let R := etaleToGenericOverEquiv k κ (j₂ ≫ c₂) x₂
  let l : π₁ᵉᵗ(x₁) →ₜ* π₁ᵉᵗ(η₁) := ContinuousMonoidHom.ofClass L.val
  let r : π₁ᵉᵗ(x₂) →ₜ* π₁ᵉᵗ(η₂) := ContinuousMonoidHom.ofClass R.val
  let E := firstEquivOfMarked sigma π₁ π₂ e he
  let F := firstEquivOfMarked sigma a₁ a₂ A.val A.property
  have hfirst (z) : F (firstMapOverBase π₁ a₁ l L.property z) =
      firstMapOverBase π₂ a₂ r R.property (E z) :=
    genericEtaleMixedTransport_firstSquare k κ (j₁ ≫ c₁) x₁ (j₂ ≫ c₂) x₂ sigma e he z
  obtain ⟨τ, v, u, hu, hv, hbase, s', _, δ, hδ⟩ := hreal
  let a := (exists_arithmetic_preserving_fiberIso k κ (j₁ ≫ c₁) x₁ η₁).choose
  let b := (exists_arithmetic_preserving_fiberIso k κ (j₂ ≫ c₂) x₂ η₂).choose
  obtain ⟨s, hs⟩ := exists_repointed_fiberIso u.hom a b s'
  let T := fun g => continuousConjAut s (fundamentalGroupHom u.hom x₁ g)
  refine ⟨τ, v, u, hu, hv, hbase, s, ?_⟩
  apply first_geometric_eq_and_inner_of_projection_equiv π₁ π₂ a₂ r R.property
    R.val (fun _ => rfl) E (firstEquivOfMarked_over_base sigma π₁ π₂ e he) T δ
  intro g
  rw [← hfirst]
  exact (congrArg (arithmeticFirstMk (a₂).toMonoidHom.ker) (hs g)).trans (hδ (l g))

end AnabelianGeometry.FiniteField
