/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationFiniteCriterionTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.SourceIsoConjugation
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.FundamentalGroup
public import Nyll.ProCGroups.Abelian.SigmaMixedMap

/-! # Transporting pointed mixed specialization to another source field -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- Changing the source field of the same closed geometric point transports
the relative mixed lift and specialization together. Their two representative
formulas, surjectivity, and the finite criterion are retained. -/
theorem exists_mixedSpecialization_transport_closedPointSourceIso
    {k Ω Λ Λ' : Type} [Field k] [Field Ω] [Field Λ] [Field Λ']
    [IsSepClosed Ω] [IsSepClosed Λ] [IsSepClosed Λ']
    {U V S C : Scheme} [IsIntegral C] [IsIntegral V]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : V ⟶ C) [IsOpenImmersion j] (a : U ⟶ S) (b : V ⟶ S)
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V) (e : Spec (.of Λ') ≅ Spec (.of Λ))
    (t : fiber (x ≫ a) ≅ fiber (y ≫ b)) (sigma : Set ℕ)
    (r : π₁ᵉᵗ(y ≫ b) →ₜ* MixedAbelianProSigma.Quotient (G := π₁ᵗ(c, j, y)) sigma)
    (s : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma →ₜ*
      MixedAbelianProSigma.Quotient (G := π₁ᵗ(c, j, y)) sigma)
    (hr : ∀ v, r (fundamentalGroupHom b y v) = MixedAbelianProSigma.mk sigma
      (tameProjection c j y v))
    (hs : ∀ v, s (MixedAbelianProSigma.mk sigma v) =
      r (t.conjAut (fundamentalGroupHom a x v)))
    (hsurj : Function.Surjective s) (hFin : FiniteSpecializationFactorCriterion s) :
    let y' := e.hom ≫ y
    ∃ (t' : fiber (x ≫ a) ≅ fiber (y' ≫ b))
      (r' : π₁ᵉᵗ(y' ≫ b) →ₜ* MixedAbelianProSigma.Quotient (G := π₁ᵗ(c, j, y')) sigma)
      (s' : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma →ₜ*
        MixedAbelianProSigma.Quotient (G := π₁ᵗ(c, j, y')) sigma),
      (∀ v, r' (fundamentalGroupHom b y' v) = MixedAbelianProSigma.mk sigma
        (tameProjection c j y' v)) ∧
      (∀ v, s' (MixedAbelianProSigma.mk sigma v) =
        r' (t'.conjAut (fundamentalGroupHom a x v))) ∧
      Function.Surjective s' ∧ FiniteSpecializationFactorCriterion s' := by
  intro y'
  let v := fiberSourceIso y e
  let assocPath := eqToIso (congrArg fiber (Category.assoc e.hom y b))
  let p := fiberSourceIso (y ≫ b) e ≪≫ assocPath.symm
  let E := continuousConjAut p
  let q := tameBasepointChange c j v
  let Q := MixedAbelianProSigma.congr sigma q
  let r' := (ContinuousMonoidHom.toContinuousMonoidHom Q).comp
    (r.comp (ContinuousMonoidHom.toContinuousMonoidHom E.symm))
  let s' := (ContinuousMonoidHom.toContinuousMonoidHom Q).comp s
  have hGroup (z : π₁ᵉᵗ(y)) : fundamentalGroupHom b y' (v.conjAut z) =
      E (fundamentalGroupHom b y z) := by
    have h := fundamentalGroupHom_sourceIso y e b z
    change assocPath.conjAut (fundamentalGroupHom b y' (v.conjAut z)) =
      (fiberSourceIso (y ≫ b) e).conjAut (fundamentalGroupHom b y z) at h
    change fundamentalGroupHom b y' (v.conjAut z) =
      (fiberSourceIso (y ≫ b) e ≪≫ assocPath.symm).conjAut (fundamentalGroupHom b y z)
    rw [Iso.trans_conjAut, ← h, ← Iso.trans_conjAut, Iso.self_symm_id]
    rfl
  refine ⟨t ≪≫ p, r', s', ?_, ?_, Q.surjective.comp hsurj,
    finiteSpecializationFactorCriterion_postcomp_equiv s Q hFin⟩
  · intro z
    obtain ⟨u, rfl⟩ := (continuousConjAut v).surjective z
    change Q (r (E.symm (fundamentalGroupHom b y' (v.conjAut u)))) =
      MixedAbelianProSigma.mk sigma (tameProjection c j y' (v.conjAut u))
    rw [hGroup, E.symm_apply_apply, hr, MixedAbelianProSigma.congr_apply_mk]
    exact congrArg (MixedAbelianProSigma.mk sigma) (tameBasepointChange_projection c j v u)
  · intro z
    change Q (s (MixedAbelianProSigma.mk sigma z)) =
      Q (r (E.symm ((t ≪≫ p).conjAut (fundamentalGroupHom a x z))))
    rw [hs, Iso.trans_conjAut]
    exact congrArg (fun h => Q (r h))
      (E.symm_apply_apply (t.conjAut (fundamentalGroupHom a x z))).symm

end AnabelianGeometry.WeightFiltration
