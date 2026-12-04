module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.TwoPrimeSetCenter
public import Nyll.ProCGroups.Abelian.SigmaExactSequence
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.ProSigmaPreimageAbelianization

/-! # The exact sequence of the two-prime-set formation quotient -/

@[expose] public section

noncomputable section

open ProCGroups.ProC ProCGroups.FiniteGroupClass

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

universe u

variable (sigma sigma' : Set ℕ)
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

local notation "R" => proCResidualCore (sigmaGroup sigma') G
local notation "S" => G ⧸ R
local notation "M" => MixedAbelianProSigma.Quotient (G := S) sigma
local notation "E" => Quotient (G := G) sigma sigma'

/-- The projection of the mixed formation quotient to the maximal abelian
pro-`sigma'` quotient of the original group. -/
def abelianProjection : E →ₜ* AbelianProSigmaQuotient sigma' G :=
  let a := abelianProSigmaResidualAbelianization (G := G) sigma'
  let e := iteratedEquiv (G := G) sigma sigma'
  (ContinuousMonoidHom.toContinuousMonoidHom a.symm).comp
    ((MixedAbelianProSigma.toAbelianization sigma).comp
      (ContinuousMonoidHom.toContinuousMonoidHom e))

/-- The left-hand map in the mixed exact sequence is induced by the
closed commutator of the actual maximal pro-`sigma'` quotient. -/
def derivedEmbedding : AbelianProSigmaQuotient sigma (Subgroup.closedCommutator S) →ₜ* E := by
  let : IsClosed (R : Set G) := proCResidualCore_isClosed _ _
  let e := iteratedEquiv (G := G) sigma sigma'
  let d := MixedAbelianProSigma.derivedAbelianEquiv (G := S) sigma
  exact (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp
    ((ContinuousMonoidHom.subtype (Subgroup.closedCommutator M)).comp
      (ContinuousMonoidHom.toContinuousMonoidHom d))

/-- The right-hand map applies the original abelian quotient to representatives. -/
@[simp] theorem abelianProjection_apply_mk (x : G) :
    abelianProjection sigma sigma' (mk sigma sigma' x) =
      AbelianProSigmaQuotient.mk sigma' G x := by
  let a := abelianProSigmaResidualAbelianization (G := G) sigma'
  let e := iteratedEquiv (G := G) sigma sigma'
  have hx : e (mk sigma sigma' x) =
      MixedAbelianProSigma.mk sigma (QuotientGroup.mk' R x) :=
    iteratedEquiv_apply_mk sigma sigma' x
  change a.symm (MixedAbelianProSigma.toAbelianization sigma (e (mk sigma sigma' x))) = _
  apply a.injective
  rw [ContinuousMulEquiv.apply_symm_apply, hx]
  rfl

/-- Before the iterated comparison, the embedding applies the original
mixed-quotient projection to closed commutator representatives. -/
@[simp] theorem iteratedEquiv_derivedEmbedding_apply_mk (x : Subgroup.closedCommutator S) :
    iteratedEquiv sigma sigma'
      (derivedEmbedding sigma sigma' (AbelianProSigmaQuotient.mk sigma _ x)) =
      MixedAbelianProSigma.mk sigma x.val := by
  let : IsClosed (R : Set G) := proCResidualCore_isClosed _ _
  let e := iteratedEquiv (G := G) sigma sigma'
  let d := MixedAbelianProSigma.derivedAbelianEquiv (G := S) sigma
  change e (e.symm (d (AbelianProSigmaQuotient.mk sigma _ x)).val) = _
  rw [ContinuousMulEquiv.apply_symm_apply,
    MixedAbelianProSigma.derivedAbelianEquiv_apply_mk]
  rfl

/-- The short exact sequence for the two-prime-set quotient, with both maps induced by the
original quotient projections. -/
theorem exactSequence :
    Function.Injective (derivedEmbedding (G := G) sigma sigma') ∧
      (derivedEmbedding (G := G) sigma sigma').toMonoidHom.range =
        (abelianProjection (G := G) sigma sigma').toMonoidHom.ker ∧
      Function.Surjective (abelianProjection (G := G) sigma sigma') := by
  let : IsClosed (R : Set G) := proCResidualCore_isClosed _ _
  let e := iteratedEquiv (G := G) sigma sigma'
  let a := abelianProSigmaResidualAbelianization (G := G) sigma'
  let d := MixedAbelianProSigma.derivedAbelianEquiv (G := S) sigma
  let f := derivedEmbedding (G := G) sigma sigma'
  let q := abelianProjection (G := G) sigma sigma'
  let π := MixedAbelianProSigma.toAbelianization (G := S) sigma
  have hπ : π.toMonoidHom.ker = Subgroup.closedCommutator M :=
    MixedAbelianProSigma.ker_toAbelianization sigma
  have hq (x : E) : x ∈ q.toMonoidHom.ker ↔ e x ∈ Subgroup.closedCommutator M := by
    rw [← hπ]
    change a.symm (π (e x)) = 1 ↔ π (e x) = 1
    rw [← map_one a.symm, a.symm.injective.eq_iff]
  refine ⟨e.symm.injective.comp (Subtype.val_injective.comp d.injective), ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      apply (hq (f y)).mpr
      change e (e.symm (d y).val) ∈ Subgroup.closedCommutator M
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact (d y).property
    · intro hx
      let y : Subgroup.closedCommutator M := ⟨e x, (hq x).mp hx⟩
      refine ⟨d.symm y, ?_⟩
      change e.symm (d (d.symm y)).val = x
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact e.symm_apply_apply x
  · exact a.symm.surjective.comp
      ((MixedAbelianProSigma.toAbelianization_surjective (G := S) sigma).comp e.surjective)

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
