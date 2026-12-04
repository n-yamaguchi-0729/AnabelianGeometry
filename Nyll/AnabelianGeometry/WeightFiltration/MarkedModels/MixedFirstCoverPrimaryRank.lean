module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ProCGroups.Abelian.SigmaCoverFrobenius
public import Nyll.ProCGroups.Abelian.SigmaCoverComparison
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.TameAbelianProPComparison
public import Nyll.ProCGroups.Abelian.AbelianProPModule

/-!
# Actual primary ranks of corresponding mixed first covers

The existing original-cover image equivalence under the given marked mixed
map is reused unchanged. The full Sigma kernel kills no abelian pro-ell
information in these covers when ell belongs to Sigma. Thus the actual
primary quotients, and their canonical p-adic ranks, agree. Rank preservation
is proved from the specified mixed map, not imposed on the original covers.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u v

/-- A continuous group equivalence induces an equivalence of the abelian pro-p quotients. -/
def primaryCongr (p : ℕ) [Fact p.Prime]
    {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [CompactSpace A] [CompactSpace B]
    (e : A ≃ₜ* B) : AbelianProPQuotient p A ≃ₜ* AbelianProPQuotient p B :=
  ContinuousMulEquiv.ofHomInv
    (AbelianProPQuotient.map p (ContinuousMonoidHom.toContinuousMonoidHom e))
    (AbelianProPQuotient.map p (ContinuousMonoidHom.toContinuousMonoidHom e.symm))
    (by
      intro a
      obtain ⟨x, rfl⟩ := AbelianProPQuotient.surjective_mk p A a
      exact congrArg (AbelianProPQuotient.mk p A) (e.symm_apply_apply x))
    (by
      intro b
      obtain ⟨y, rfl⟩ := AbelianProPQuotient.surjective_mk p B b
      exact congrArg (AbelianProPQuotient.mk p B) (e.apply_symm_apply y))

namespace MixedAbelianProSigma

variable (sigma : Set ℕ) (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma)

/-- The original full-Sigma mixed cover quotient retains its actual abelian
pro-p quotient at every p in Sigma. -/
def abelianPrimaryCoverEquiv
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {H : Subgroup G} [CompactSpace H] (hH : Subgroup.closedCommutator G ≤ H) :
    AbelianProPQuotient p H ≃ₜ* AbelianProPQuotient p (CoverQuotient sigma H) := by
  apply AbelianProPQuotient.equivOfSurjectiveKernelLe p (coverMk sigma H)
    (QuotientGroup.mk'_surjective (coverKernel sigma H))
  intro x hx
  have hxSigma : x.val ∈ kernel sigma G :=
    (QuotientGroup.eq_one_iff (N := coverKernel sigma H) x).mp hx
  have hxPrime : x ∈ MixedAbelianProP.coverKernel p H := kernel_le_proP sigma p hp hxSigma
  change AbelianProPQuotient.mk p H x = 1
  exact MixedAbelianProP.coverKernel_le_ker p hH
    (AbelianProPQuotient.mk p H) (AbelianProPQuotient.hasOpenNormalBasisInClass p H) hxPrime

/-- The comparison uses the actual image in the original arithmetic mixed
quotient, retaining its inherited topology. -/
def abelianPrimaryArithmeticImageEquiv
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    (D : Subgroup P) [D.Normal] [CompactSpace D]
    {H : Subgroup D} [CompactSpace H] (hH : Subgroup.closedCommutator D ≤ H) :
    AbelianProPQuotient p H ≃ₜ* AbelianProPQuotient p (coverImage sigma D H) := by
  have hs : Function.Surjective (coverToImage sigma D H) := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have : CompactSpace (coverImage sigma D H) :=
    Function.Surjective.compactSpace (coverToImage sigma D H).continuous hs
  exact (abelianPrimaryCoverEquiv sigma p hp hH).trans
    (primaryCongr p (coverImageEquiv sigma D H))

variable {P P' : Type u} [Group P] [Group P']
  [TopologicalSpace P] [TopologicalSpace P']
  [IsTopologicalGroup P] [IsTopologicalGroup P']
  [CompactSpace P] [CompactSpace P'] [T2Space P] [T2Space P']
  [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace P']
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) (π' : P' →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
  (e : ArithmeticQuotient sigma π.toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma π'.toMonoidHom.ker)
  (he : ∀ g, arithmeticProjection sigma π' (e g) = arithmeticProjection sigma π g)

/-- The actual marked mixed map gives the primary equivalence of the
original corresponding first-cover geometric groups. -/
def firstCoverPrimaryEquivOfMarked
    (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker)) :
    AbelianProPQuotient p (firstCoverGeometricSubgroup π.toMonoidHom.ker H) ≃ₜ*
      AbelianProPQuotient p (firstCoverGeometricSubgroup π'.toMonoidHom.ker
        (transportFirstOpenSubgroup sigma π π' e he H)) := by
  let H' := transportFirstOpenSubgroup sigma π π' e he H
  let A := abelianPrimaryArithmeticImageEquiv sigma p hp π.toMonoidHom.ker
    (closedCommutator_le_firstCoverGeometricSubgroup π.toMonoidHom.ker H)
  let B := abelianPrimaryArithmeticImageEquiv sigma p hp π'.toMonoidHom.ker
    (closedCommutator_le_firstCoverGeometricSubgroup π'.toMonoidHom.ker H')
  have hcompact (D : Subgroup P) [D.Normal] [CompactSpace D]
      (J : Subgroup D) [CompactSpace J] : CompactSpace (coverImage sigma D J) := by
    apply Function.Surjective.compactSpace (coverToImage sigma D J).continuous
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have : CompactSpace (coverImage sigma π.toMonoidHom.ker
      (firstCoverGeometricSubgroup π.toMonoidHom.ker H)) := hcompact _ _
  have : CompactSpace (coverImage sigma π'.toMonoidHom.ker
      (firstCoverGeometricSubgroup π'.toMonoidHom.ker H')) := by
    apply Function.Surjective.compactSpace (coverToImage sigma π'.toMonoidHom.ker
      (firstCoverGeometricSubgroup π'.toMonoidHom.ker H')).continuous
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  exact A.trans ((primaryCongr p (firstCoverImageEquivOfMarked sigma π π' e he H)).trans B.symm)

include hp in
/-- Canonical p-adic ranks of the actual corresponding cover groups agree.
The full Sigma is retained; p is selected only as a member for measurement. -/
theorem firstCover_primary_finrank_eq_of_marked
    (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker)) :
    Module.finrank ℤ_[p]
        (Additive (AbelianProPQuotient p (firstCoverGeometricSubgroup π.toMonoidHom.ker H))) =
      Module.finrank ℤ_[p]
        (Additive (AbelianProPQuotient p (firstCoverGeometricSubgroup π'.toMonoidHom.ker
          (transportFirstOpenSubgroup sigma π π' e he H)))) := by
  let E := firstCoverPrimaryEquivOfMarked sigma p hp π π' e he H
  let L := continuousHom_padicLinearMap p
    (AbelianProPQuotient.hasOpenNormalBasisInClass p _)
    (AbelianProPQuotient.hasOpenNormalBasisInClass p _)
    (ContinuousMonoidHom.toContinuousMonoidHom E)
  exact (LinearEquiv.ofBijective L E.bijective).finrank_eq

end MixedAbelianProSigma
end ProCGroups.Abelian
