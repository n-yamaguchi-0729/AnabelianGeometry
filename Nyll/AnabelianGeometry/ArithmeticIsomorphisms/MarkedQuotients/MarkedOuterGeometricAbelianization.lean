module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.OuterGeometricPreimageAbelianization
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticAbelianMarked

/-! # Marked isomorphisms on geometric and arithmetic abelianizations -/

public section

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

universe u v

variable (sigma : Set ℕ)
  {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [T2Space P] [TotallyDisconnectedSpace P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]

variable [CompactSpace P]

variable {P' : Type u} [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P']
  [T2Space P'] [TotallyDisconnectedSpace P'] [CompactSpace P']
  (π' : P' →ₜ* Γ) [CompactSpace π'.toMonoidHom.ker]
  (e : MixedAbelianProSigma.ArithmeticQuotient sigma π.toMonoidHom.ker ≃ₜ*
    MixedAbelianProSigma.ArithmeticQuotient sigma π'.toMonoidHom.ker)
  (he : ∀ g, MixedAbelianProSigma.arithmeticProjection sigma π' (e g) =
    MixedAbelianProSigma.arithmeticProjection sigma π g)

/-- The geometric abelian map used by cusp reconstruction and the original
full arithmetic abelian map are induced by the same marked mixed isomorphism. -/
theorem originalAbelianEquivOfMarked_outerUnivGeometric
    (a : AbelianProSigmaQuotient Set.univ π.toMonoidHom.ker) :
    MixedAbelianProSigma.originalAbelianEquivOfMarked sigma π π' e he
        (outerUnivGeometricToOriginalAbelianization sigma π a) =
      outerUnivGeometricToOriginalAbelianization sigma π'
        (abelianGeometricEquivOfMarked sigma Set.univ π π'
          (outerUnivEquivOfMixed sigma π π' e)
          (outerUnivEquivOfMixed_over_base sigma π π' e he) a) := by
  let E := (arithmeticProjection sigma Set.univ π).toMonoidHom.ker
  let A := abelianGeometricKernelEquiv sigma Set.univ π
  let A' := abelianGeometricKernelEquiv sigma Set.univ π'
  let Ψ := outerUnivEquivOfMixed sigma π π' e
  have hΨ := outerUnivEquivOfMixed_over_base sigma π π' e he
  let F := kernelContinuousMulEquiv Ψ
    (arithmeticProjection sigma Set.univ π).toMonoidHom
    (arithmeticProjection sigma Set.univ π').toMonoidHom hΨ
  have hgeom : A' (abelianGeometricEquivOfMarked sigma Set.univ π π' Ψ hΨ a) =
      TopologicalAbelianization.congr F (A a) :=
    A'.apply_symm_apply _
  obtain ⟨d, hd⟩ := TopologicalAbelianization.surjective_mk E (A a)
  change MixedAbelianProSigma.originalAbelianEquivOfMarked sigma π π' e he
      (TopologicalAbelianization.lift _ (A a)) =
    TopologicalAbelianization.lift _
      (A' (abelianGeometricEquivOfMarked sigma Set.univ π π' Ψ hΨ a))
  rw [hgeom, ← hd, TopologicalAbelianization.lift_apply_mk,
    TopologicalAbelianization.congr_apply_mk, TopologicalAbelianization.lift_apply_mk]
  exact originalAbelianEquivOfMarked_outerUnivFirstMk sigma π π' e he d.val

open AnabelianGeometry.FiniteField.ArithmeticSection in
/-- The same original mixed isomorphism preserves the projection of its
fixed geometric abelian group to every original arithmetic preimage.
This supplies the constant-stage inertia square without choosing a new
geometric comparison or a stage-coherence hypothesis. -/
theorem arithmeticPreimageAbelianEquivOfMarked_outerUnivGeometric
    (G : OpenSubgroup Γ) (a : AbelianProSigmaQuotient Set.univ π.toMonoidHom.ker) :
    MixedAbelianProSigma.arithmeticPreimageAbelianEquivOfMarked sigma π π' e he G
        (outerUnivGeometricToPreimageAbelianization sigma π G a) =
      outerUnivGeometricToPreimageAbelianization sigma π' G
        (abelianGeometricEquivOfMarked sigma Set.univ π π'
          (outerUnivEquivOfMixed sigma π π' e)
          (outerUnivEquivOfMixed_over_base sigma π π' e he) a) := by
  let E := (arithmeticProjection sigma Set.univ π).toMonoidHom.ker
  let A := abelianGeometricKernelEquiv sigma Set.univ π
  let A' := abelianGeometricKernelEquiv sigma Set.univ π'
  let Ψ := outerUnivEquivOfMixed sigma π π' e
  have hΨ := outerUnivEquivOfMixed_over_base sigma π π' e he
  let F := kernelContinuousMulEquiv Ψ
    (arithmeticProjection sigma Set.univ π).toMonoidHom
    (arithmeticProjection sigma Set.univ π').toMonoidHom hΨ
  let R := arithmeticPreimageEquiv
    (MixedAbelianProSigma.firstEquivOfMarked sigma π π' e he)
    (MixedAbelianProSigma.firstEquivOfMarked_over_base sigma π π' e he) G
  let b := outerUnivGeometricFirstPreimageMap sigma π G
  let b' := outerUnivGeometricFirstPreimageMap sigma π' G
  have hgeom : A' (abelianGeometricEquivOfMarked sigma Set.univ π π' Ψ hΨ a) =
      TopologicalAbelianization.congr F (A a) := A'.apply_symm_apply _
  have hsquare (d : E) : R (b d) = b' (F d) := by
    apply Subtype.ext
    change MixedAbelianProSigma.firstEquivOfMarked sigma π π' e he
      (MixedAbelianProSigma.firstProjection π.toMonoidHom.ker sigma
        (outerUnivArithmeticEquiv sigma π.toMonoidHom.ker d.val)) =
      MixedAbelianProSigma.firstProjection π'.toMonoidHom.ker sigma
        (outerUnivArithmeticEquiv sigma π'.toMonoidHom.ker (Ψ d.val))
    rw [MixedAbelianProSigma.firstEquivOfMarked_firstProjection,
      outerUnivEquivOfMixed_apply]
  apply (arithmeticPreimageFirstAbelianizationEquiv π' G).injective
  rw [MixedAbelianProSigma.arithmeticPreimageAbelianEquivOfMarked_first,
    outerUnivGeometricToPreimageAbelianization_first,
    outerUnivGeometricToPreimageAbelianization_first]
  change TopologicalAbelianization.congr R (TopologicalAbelianization.map b (A a)) =
    TopologicalAbelianization.map b'
      (A' (abelianGeometricEquivOfMarked sigma Set.univ π π' Ψ hΨ a))
  rw [hgeom]
  obtain ⟨d, hd⟩ := TopologicalAbelianization.surjective_mk E (A a)
  rw [← hd, TopologicalAbelianization.map_apply_mk,
    TopologicalAbelianization.congr_apply_mk, TopologicalAbelianization.congr_apply_mk,
    TopologicalAbelianization.map_apply_mk]
  exact congrArg (TopologicalAbelianization.mk
    (arithmeticPreimage (arithmeticFirstProjection π') G)) (hsquare d)

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
