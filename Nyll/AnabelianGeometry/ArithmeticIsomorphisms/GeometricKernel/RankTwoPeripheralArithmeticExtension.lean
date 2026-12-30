/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.MarkedPeripheralArithmeticExtension
public import Nyll.ProCGroups.FreeProC.RankTwoMaxSolvPeripheral
public import Nyll.ProCGroups.FreeProC.FreeProfiniteRankTwoMatrixLifts

/-! # Arithmetic extension for marked rank-two free profinite metabelian kernels -/

@[expose] public section

noncomputable section

open CrowellExactSequence
open ProCGroups ProCGroups.Abelian ProCGroups.FreeProC ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

variable (D : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u} FiniteGroupClass.allFinite)
  (hr : Cardinal.mk D.basis = 2)

local notation "F" => D.carrier
local notation "M" => MaxSolvQuot F 2
local notation "L" => rankTwoMaxSolvPeripheral D hr

/-- Every continuous abelian equivalence of the marked free metabelian group is
induced by a peripheral-preserving equivalence. -/
theorem exists_rankTwoPeripheralLift_of_abelianEquiv
    (v : TopologicalAbelianization M ≃ₜ* TopologicalAbelianization M) :
    ∃ f : M ≃ₜ* M, (L).map f.toMulEquiv.toMonoidHom = L ∧
      TopologicalAbelianization.congr f = v := by
  let hμ := isFreeProfiniteChosenFamilyOfBasisCard D hr
  obtain ⟨c, hc⟩ := exists_freeProfiniteAbelianizationCoordinates hμ
  let b := metabelianAbelianizationEquiv F
  let w := (b.trans v).trans b.symm
  obtain ⟨f, hf, hfL⟩ := exists_freeProfinite_metabelianPeripheralLift_of_abelianEquiv hμ c hc w
  refine ⟨f, hfL, ?_⟩
  apply ContinuousMulEquiv.ext
  intro y
  have he := congrArg b (DFunLike.congr_fun hf (b.symm y))
  change b (b.symm (TopologicalAbelianization.congr f (b (b.symm y)))) =
    b (b.symm (v (b (b.symm y)))) at he
  simpa only [b.apply_symm_apply] using he

/-- The arithmetic extension for two marked full metabelian kernels follows from a
Galois-equivariant equivalence of their abelianizations and normalizing lifts of every label. -/
theorem exists_overQuotientEquiv_of_rankTwoPeripheralMarkings
    {G H Q : Type*} [Group G] [Group H] [Group Q]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Q]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [CompactSpace G] [CompactSpace H] [T2Space H] [T2Space Q]
    (p : G →ₜ* Q) (q : H →ₜ* Q)
    (I : Subgroup p.toMonoidHom.ker) (J : Subgroup q.toMonoidHom.ker)
    (m : M ≃ₜ* p.toMonoidHom.ker) (n : M ≃ₜ* q.toMonoidHom.ker)
    (hm : (L).map m.toMulEquiv.toMonoidHom = I) (hn : (L).map n.toMulEquiv.toMonoidHom = J)
    (hp : ∀ z, ∃ a, p a = z ∧ I.map (MulAut.conjNormal a).toMonoidHom = I)
    (hq : ∀ z, ∃ b, q b = z ∧ J.map (MulAut.conjNormal b).toMonoidHom = J)
    (v : TopologicalAbelianization p.toMonoidHom.ker ≃ₜ*
      TopologicalAbelianization q.toMonoidHom.ker)
    (hv : ∀ (a : G) (b : H), p a = q b → ∀ x : TopologicalAbelianization p.toMonoidHom.ker,
      v (TopologicalAbelianization.congr
        (Subgroup.conjNormalContinuousMulEquiv p.toMonoidHom.ker a) x) =
      TopologicalAbelianization.congr
        (Subgroup.conjNormalContinuousMulEquiv q.toMonoidHom.ker b) (v x)) :
    ∃ e : p.toMonoidHom.ker ≃ₜ* q.toMonoidHom.ker,
      I.map e.toMulEquiv.toMonoidHom = J ∧ TopologicalAbelianization.congr e = v ∧
      ∃! E : OverQuotientEquiv p.toMonoidHom q.toMonoidHom,
        ∀ x : p.toMonoidHom.ker, E.val x = (e x : H) := by
  let a := TopologicalAbelianization.congr m
  let b := TopologicalAbelianization.congr n
  let w := (a.trans v).trans b.symm
  obtain ⟨f, hfL, hf⟩ := exists_rankTwoPeripheralLift_of_abelianEquiv D hr w
  apply exists_overQuotientEquiv_of_marked_peripheral_abelian_lift p q I J L m n hm hn hp hq
    (center_eq_bot_rankTwoMaxSolv D hr) (exists_conjugation_of_rankTwoMaxSolvPeripheralIA D hr) v hv
  refine ⟨f, hfL, fun x => ?_⟩
  rw [hf]
  change b (b.symm (v (a x))) = v (a x)
  exact b.apply_symm_apply _

end AnabelianGeometry.ArithmeticIsomorphisms
