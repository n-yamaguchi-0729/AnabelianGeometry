module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetAbelianCoverPrimary
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetTopCover

/-! # Primary conjugation on the actual matched top cover subgroups -/

public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

universe u v

variable (sigma sigma' : Set ℕ) {P : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
  (U : OpenNormalSubgroup (ArithmeticAbelianQuotient sigma sigma' π))

local notation "D" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π)
local notation "H" => abelianFirstTopCoverOriginal sigma sigma' π U

/-- The actual geometric subgroup of the top arithmetic cover. -/
abbrev abelianFirstTopCoverGeometric : Subgroup D := (H : Subgroup P).comap (Subgroup.subtype D)

instance abelianFirstTopCoverGeometric_compact :
    CompactSpace (abelianFirstTopCoverGeometric sigma sigma' π U) :=
  ((H).toOpenSubgroup.isClosed.preimage continuous_subtypeVal
    ).isClosedEmbedding_subtypeVal.compactSpace

/-- The original arithmetic group normalizes the actual top geometric subgroup. -/
theorem abelianFirstTopCoverGeometric_normalizes (g : P)
    (b : abelianFirstTopCoverGeometric sigma sigma' π U) :
    Subgroup.conjNormalContinuousMulEquiv D g b.val ∈
      abelianFirstTopCoverGeometric sigma sigma' π U :=
  (H).isNormal'.conj_mem b.val.val b.property g

/-- Action of an original representative on the actual primary top cover group. -/
abbrev abelianFirstTopCoverPrimaryAction (p : ℕ) [Fact p.Prime] (g : P) :=
  AbelianProPQuotient.map p (coverGeometricConjugation D
    (abelianFirstTopCoverGeometric sigma sigma' π U) g
    (abelianFirstTopCoverGeometric_normalizes sigma sigma' π U g))

private theorem exists_topCoverPrimaryComparison_aux
    {P' : Type u} [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P'] [T2Space P']
    [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace P']
    (π' : P' →ₜ* Γ) [CompactSpace π'.toMonoidHom.ker]
    (e : ArithmeticQuotient sigma sigma' π.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma sigma' π'.toMonoidHom.ker)
    (he : ∀ g, arithmeticProjection sigma sigma' π' (e g) = arithmeticProjection sigma sigma' π g)
    (hsub : sigma ⊆ sigma') (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma)
    (B : Subgroup D) (B' : Subgroup π'.toMonoidHom.ker)
    (hB : B = (abelianFirstIntermediateOriginalGeometric sigma sigma' π U
      (geometricCoverOpenNormal (arithmeticAbelianProjection sigma sigma' π) U :
        Subgroup _)).toSubgroup)
    (hB' : B' = (abelianFirstIntermediateOriginalGeometric sigma sigma' π'
      (abelianFirstCoverSectionOfMarked sigma sigma' π π' e he U)
      (abelianFirstIntermediateSubgroupOfMarked sigma sigma' π π' e he
        (geometricCoverOpenNormal (arithmeticAbelianProjection sigma sigma' π) U :
          Subgroup _))).toSubgroup) [CompactSpace B] [CompactSpace B'] :
    ∃ A : AbelianProPQuotient p B ≃ₜ* AbelianProPQuotient p B',
      ∀ (g : P) (g' : P')
        (hg : ∀ b : B, Subgroup.conjNormalContinuousMulEquiv D g b.val ∈ B)
        (hg' : ∀ b : B', Subgroup.conjNormalContinuousMulEquiv π'.toMonoidHom.ker g' b.val ∈ B'),
        e (arithmeticMk sigma sigma' D g) = arithmeticMk sigma sigma' π'.toMonoidHom.ker g' →
        ∀ a, A (AbelianProPQuotient.map p (coverGeometricConjugation D B g hg) a) =
          AbelianProPQuotient.map p
            (coverGeometricConjugation π'.toMonoidHom.ker B' g' hg') (A a) := by
  subst B
  subst B'
  let I : Subgroup (arithmeticAbelianProjection sigma sigma' π).toMonoidHom.ker :=
    geometricCoverOpenNormal (arithmeticAbelianProjection sigma sigma' π) U
  refine ⟨abelianFirstIntermediatePrimaryEquivOfMarked sigma sigma' π π' e he U I
    le_rfl hsub p hp, ?_⟩
  intro g g' hg hg' hm a
  exact abelianFirstIntermediatePrimaryEquivOfMarked_conjugation sigma sigma' π π' e he U I
    le_rfl hsub p hp g g' hm hg hg' a

/-- The marked arithmetic equivalence preserves the primary groups of the
actual top covers and the actions of all corresponding original representatives. -/
theorem exists_topCoverPrimaryComparison_of_marked
    {P' : Type u} [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P'] [T2Space P']
    [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace P']
    (π' : P' →ₜ* Γ) [CompactSpace π'.toMonoidHom.ker]
    (e : ArithmeticQuotient sigma sigma' π.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma sigma' π'.toMonoidHom.ker)
    (he : ∀ g, arithmeticProjection sigma sigma' π' (e g) = arithmeticProjection sigma sigma' π g)
    (hsub : sigma ⊆ sigma') (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma) :
    let V := abelianFirstCoverSectionOfMarked sigma sigma' π π' e he U
    ∃ A : AbelianProPQuotient p (abelianFirstTopCoverGeometric sigma sigma' π U) ≃ₜ*
        AbelianProPQuotient p (abelianFirstTopCoverGeometric sigma sigma' π' V),
      ∀ (g : P) (g' : P'),
        e (arithmeticMk sigma sigma' D g) = arithmeticMk sigma sigma' π'.toMonoidHom.ker g' →
        ∀ a, A (abelianFirstTopCoverPrimaryAction sigma sigma' π U p g a) =
          abelianFirstTopCoverPrimaryAction sigma sigma' π' V p g' (A a) := by
  intro V
  let B := abelianFirstTopCoverGeometric sigma sigma' π U
  let B' := abelianFirstTopCoverGeometric sigma sigma' π' V
  have hB : B = (abelianFirstIntermediateOriginalGeometric sigma sigma' π U
      (geometricCoverOpenNormal (arithmeticAbelianProjection sigma sigma' π) U : Subgroup _)
      ).toSubgroup := by
    exact congrArg (fun W : OpenSubgroup P => (W : Subgroup P).comap (Subgroup.subtype D))
      (abelianFirstTopCoverOriginal_eq_intermediate sigma sigma' π U)
  have hB' : B' = (abelianFirstIntermediateOriginalGeometric sigma sigma' π' V
      (abelianFirstIntermediateSubgroupOfMarked sigma sigma' π π' e he
        (geometricCoverOpenNormal (arithmeticAbelianProjection sigma sigma' π) U : Subgroup _))
      ).toSubgroup := by
    have hi : abelianFirstIntermediateSubgroupOfMarked sigma sigma' π π' e he
        (geometricCoverOpenNormal (arithmeticAbelianProjection sigma sigma' π) U : Subgroup _) =
        (geometricCoverOpenNormal (arithmeticAbelianProjection sigma sigma' π') V : Subgroup _) :=
      abelianFirstCoverSectionOfMarked_geometric sigma sigma' π π' e he U
    rw [hi]
    exact congrArg (fun W : OpenSubgroup P' =>
      (W : Subgroup P').comap π'.toMonoidHom.ker.subtype)
      (abelianFirstTopCoverOriginal_eq_intermediate sigma sigma' π' V)
  obtain ⟨A, hA⟩ := exists_topCoverPrimaryComparison_aux sigma sigma' π U π' e he hsub p hp
    B B' hB hB'
  exact ⟨A, fun g g' => hA g g'
    (abelianFirstTopCoverGeometric_normalizes sigma sigma' π U g)
    (abelianFirstTopCoverGeometric_normalizes sigma sigma' π' V g')⟩

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
