module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticCoverKernel
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetAbelianCoverPrimary

/-! # Primary conjugation on the arithmetic groups of actual covers -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

universe u v w

variable {P T R : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  [TotallyDisconnectedSpace R] [T2Space R] [T2Space P]
  {Γ : Type v} [Group Γ] {Γ' : Type w} [Group Γ']
  (π : P →* Γ) (πt : T →* Γ) (t : P →* T)
  (U : Subgroup T) (q : R →* Γ') [CompactSpace q.ker]
  (e : R ≃ₜ* U.comap t) (h : ∀ g, q g = 1 ↔ π (e g).val = 1)
  (p : ℕ) [Fact p.Prime]

local notation "B" => Subgroup.comap (Subgroup.subtype (MonoidHom.ker π)) (Subgroup.comap t U)
local notation "C" => Subgroup.comap (Subgroup.subtype (MonoidHom.ker πt)) U

variable (E : AbelianProPQuotient p ((U.comap t).comap π.ker.subtype) ≃ₜ*
  AbelianProPQuotient p (U.comap πt.ker.subtype))

/-- Compose the original arithmetic cover kernel with the primary comparison
induced by the original tame projection. -/
def arithmeticModelCoverPrimaryEquiv : AbelianProPQuotient p q.ker ≃ₜ* AbelianProPQuotient p C :=
  (primaryCongr p (arithmeticCoverKernelEquiv π q (U.comap t) e h)).trans E

variable (hE : ∀ d : (U.comap t).comap π.ker.subtype, ∃ b : U.comap πt.ker.subtype,
  b.val.val = t d.val.val ∧ E (AbelianProPQuotient.mk p _ d) = AbelianProPQuotient.mk p _ b)

include hE in
/-- The representative in the actual tame cover is the image of the original
representative under the tame projection. -/
theorem arithmeticModelCoverPrimaryEquiv_apply_mk (g : q.ker) :
    ∃ b : C, b.val.val = t (e g.val).val ∧
      arithmeticModelCoverPrimaryEquiv π πt t U q e h p E
          (AbelianProPQuotient.mk p q.ker g) = AbelianProPQuotient.mk p C b := by
  let a := arithmeticCoverKernelEquiv π q (U.comap t) e h g
  obtain ⟨b, hb, hEb⟩ := hE a
  refine ⟨b, hb, ?_⟩
  change E (primaryCongr p (arithmeticCoverKernelEquiv π q (U.comap t) e h)
    (AbelianProPQuotient.mk p q.ker g)) = _
  rw [primaryCongr_apply_mk]
  exact hEb

omit [IsTopologicalGroup P] [IsTopologicalGroup R] [TotallyDisconnectedSpace R]
  [T2Space R] [T2Space P] in
/-- The image of an original cover element normalizes the geometric part of
that cover. -/
theorem arithmeticModelCover_tame_normalizes (g : R) (d : C) :
    Subgroup.conjNormalContinuousMulEquiv πt.ker (t (e g).val) d.val ∈ C := by
  have hg : t (e g).val ∈ U := (e g).property
  change t (e g).val * d.val.val * (t (e g).val)⁻¹ ∈ U
  exact U.mul_mem (U.mul_mem hg d.property) (U.inv_mem hg)

include hE in
/-- The primary comparison intertwines actual conjugation by corresponding
representatives in the original model and in the retained group. -/
theorem arithmeticModelCoverPrimaryEquiv_conjugation [CompactSpace C] (g : R)
    (a : AbelianProPQuotient p q.ker) :
    let A := arithmeticModelCoverPrimaryEquiv π πt t U q e h p E
    let cg := coverGeometricConjugation πt.ker C (t (e g).val)
      (arithmeticModelCover_tame_normalizes πt t U e g)
    A (primaryConjugation p q.ker g a) = AbelianProPQuotient.map p cg (A a) := by
  intro A cg
  obtain ⟨d, rfl⟩ := AbelianProPQuotient.surjective_mk p q.ker a
  rw [primaryConjugation_apply_mk]
  let d' := Subgroup.conjNormalContinuousMulEquiv q.ker g d
  obtain ⟨b, hb, hEb⟩ := arithmeticModelCoverPrimaryEquiv_apply_mk π πt t U q e h p E hE d
  obtain ⟨b', hb', hEb'⟩ := arithmeticModelCoverPrimaryEquiv_apply_mk π πt t U q e h p E hE d'
  change A (AbelianProPQuotient.mk p q.ker d') = AbelianProPQuotient.map p cg
    (A (AbelianProPQuotient.mk p q.ker d))
  rw [show A (AbelianProPQuotient.mk p q.ker d) = _ from hEb,
    show A (AbelianProPQuotient.mk p q.ker d') = _ from hEb', AbelianProPQuotient.map_apply_mk]
  apply congrArg (AbelianProPQuotient.mk p C)
  apply Subtype.ext
  apply Subtype.ext
  change b'.val.val = t (e g).val * b.val.val * (t (e g).val)⁻¹
  rw [hb, hb']
  change t (e (g * d.val * g⁻¹)).val = _
  simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
