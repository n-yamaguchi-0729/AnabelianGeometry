/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveProfiniteAbelianCoordinates
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.SinglePunctureDerivedSubgroup
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.OneBoundaryAbelianCoverCharacters
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointStalkInertiaProcyclic
public import Nyll.ProCGroups.Abelian.ProcyclicNormalGeneration
public import Nyll.ProCGroups.Completion.ProfiniteIntegerUnitPivot
public import Nyll.ProCGroups.FreeProC.RankTwoMetabelianCoverMarking

/-! # The native peripheral marking of a genus-one once-punctured curve -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicCurve SchemeTheory ClassFormation
open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open NeronModelInfra
open ProCGroups ProCGroups.Abelian ProCGroups.FreeProC ProCGroups.Completion
open ProCGroups.FiniteStepSolvableQuotients
open scoped commutatorElement IsMulCommutative

namespace AnabelianGeometry.GeometricFundamentalGroup

attribute [local instance] normalizationInertiaImageAction

private theorem exists_metabelianRankTwoCoordinates
    {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    (e : TopologicalAbelianization G ≃ₜ* (Fin 2 → Multiplicative ZHat)) :
    Nonempty (TopologicalAbelianization (MaxSolvQuot G 2) ≃ₜ*
      (ULift.{1} (Fin 2) → ULift.{1} (Multiplicative ProfiniteInteger))) := by
  let p := continuousToMaxSolvQuot G 2
  have hp : Function.Surjective p := continuousToMaxSolvQuot_surjective G 2
  let f := TopologicalAbelianization.map p
  have hf : Function.Bijective f := by
    refine ⟨(TopologicalAbelianization.injective_map_iff_ker_le_closedCommutator p hp).mpr ?_,
      TopologicalAbelianization.surjective_map_of_surjective p hp⟩
    intro a ha
    exact (show topDerivedTop G 2 ≤ Subgroup.closedCommutator G from
      topDerivedTop_antitone (by decide : 1 ≤ 2)) (continuousToMaxSolvQuot_eq_one_iff.mp ha)
  let b := ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous hf
  let c := zHatContinuousMulEquivProfiniteInteger
  let d : (Fin 2 → Multiplicative ZHat) ≃ₜ*
      (ULift.{1} (Fin 2) → ULift.{1} (Multiplicative ProfiniteInteger)) :=
    { toFun := fun a i => ULift.up (c (a i.down))
      invFun := fun a i => c.symm (a (ULift.up i)).down
      left_inv := fun a => funext fun i => c.symm_apply_apply (a i)
      right_inv := fun a => funext fun i => ULift.ext (c.apply_symm_apply (a i).down)
      map_mul' := fun a a' => funext fun i => congrArg ULift.up (map_mul c (a i.down) (a' i.down))
      continuous_toFun := continuous_pi fun i =>
        continuous_uliftUp.comp (c.continuous.comp (continuous_apply i.down))
      continuous_invFun := continuous_pi fun i =>
        c.symm.continuous.comp (continuous_uliftDown.comp (continuous_apply (ULift.up i))) }
  exact ⟨b.symm.trans (e.trans d)⟩

/-- The actual full metabelian quotient admits a free rank-two marking that takes
the basic commutator subgroup to the original normalization inertia image. -/
theorem exists_singlePuncture_metabelianPeripheralMarking
    {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
    (M : CurveModel k F) (hgenus : genusFF k F = 1)
    (P : Spec (.of k) ⟶ M.C) (hP : P ≫ M.toBase = 𝟙 _)
    {U : Scheme} [IsIntegral U] [CompactSpace U]
    (j : U ⟶ M.C) [IsOpenImmersion j]
    (hRange : Set.range j = ({P (IsLocalRing.closedPoint k)} : Set M.C)ᶜ)
    (K Ω : Type) [Field K] [Field Ω]
    [Algebra K Ω] [IsSepClosure K Ω] [IsSepClosed Ω]
    (g : Spec (.of K) ⟶ U) [IsDominant g] [IsPreimmersion g]
    {L : Type 1} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
    {μ : ULift.{1} (Fin 2) → L}
    (hL : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := FiniteGroupClass.allFinite)
      (ULift.{1} (Fin 2)) L μ) :
    let : IsDominant j := j.isDominant_of_isOpenImmersion
    let A := M.C.presheaf.stalk (P (IsLocalRing.closedPoint k))
    let : Algebra A K := genericFieldSourceStalkAlgebra (g ≫ j) _
    let : IsFractionRing A K := genericFieldSourceStalk_isFractionRing (g ≫ j) _
    let : Algebra A Ω := ((algebraMap K Ω).comp (algebraMap A K)).toAlgebra
    let : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq' rfl
    let π := continuousToMaxSolvQuot (π₁ᵉᵗ(Spec.algebraMap K Ω ≫ g)) 2
    let q := continuousToMaxSolvQuot L 2
    let J := (Subgroup.zpowers ⁅q (μ (ULift.up 0)), q (μ (ULift.up 1))⁆).topologicalClosure
    ∀ (Q : Ideal (integralClosure A Ω)) [Q.IsMaximal],
      ∃ e : MaxSolvQuot L 2 ≃ₜ* MaxSolvQuot (π₁ᵉᵗ(Spec.algebraMap K Ω ≫ g)) 2,
        J.map e.toMulEquiv.toMonoidHom =
          ((Q.inertia Gal(Ω/K)).map (fieldSourceAbsoluteGaloisHom K Ω g).toMonoidHom).map
            π.toMonoidHom := by
  intro hDom A hAK hFrac hAΩ hTower π q J Q hQ
  let u := Spec.algebraMap K Ω ≫ g
  let G := π₁ᵉᵗ(u)
  let H := MaxSolvQuot G 2
  let : TotallyDisconnectedSpace H :=
    totallyDisconnectedSpace_quotient_closedNormal (topDerivedTop G 2) inferInstance
  let I := (Q.inertia Gal(Ω/K)).map (fieldSourceAbsoluteGaloisHom K Ω g).toMonoidHom
  let ε : SchemeHomOver (𝟙 (Spec (.of k))) M.toBase := ⟨P, hP⟩
  let p := pointEquivClosedPoint M.toBase ⟨P, hP⟩
  have hp : Set.range (fun _ : Unit => p.val) = (Set.range j)ᶜ := by
    rw [hRange, compl_compl]
    simp only [Set.range_const, p, pointEquivClosedPoint_apply_coe]
  obtain ⟨τ, _⟩ := M.exists_openBoundaryPlaces_equiv_of_closedPointFamily j (fun _ : Unit => p)
    (fun a b _ => Subsingleton.elim a b) hp
  have hb : Nat.card (M.openBoundaryPlaces j) = 1 := by
    rw [← Nat.card_congr τ, Nat.card_eq_fintype_card]
    decide
  obtain ⟨c⟩ := exists_profiniteIntegerProductEquiv_genusOneAbelianization M j hgenus hb.le u
  obtain ⟨cH⟩ := exists_metabelianRankTwoCoordinates c
  have hD := singlePuncture_closedCommutator_eq_cuspNormalClosure M hgenus P hP j hRange K Ω g Q
  have hPclosed : IsClosed ({P (IsLocalRing.closedPoint k)} : Set M.C) := p.prop
  obtain ⟨z, hz⟩ := closedPointStalkInertia_eq_topologicalClosure_zpowers_of_charZero
    M.toBase j _ hPclosed K Ω g Q
  obtain ⟨hNormal, hImage⟩ := closedCommutator_eq_normalClosure_of_procyclic_cusp
    π (continuousToMaxSolvQuot_surjective G 2) I z hD hz.symm
  have hMet : topDerivedTop H 2 = ⊥ := topDerivedTop_eq_bot_maxSolvQuot (G := G) 2
  let : IsMulCommutative (Subgroup.closedCommutator H) := by
    apply Subgroup.commutator_self_eq_bot_iff.mp
    change (⁅Subgroup.closedCommutator H, Subgroup.closedCommutator H⁆).topologicalClosure =
      ⊥ at hMet
    exact bot_unique (hMet ▸ Subgroup.le_topologicalClosure _)
  let : IsCurveOver k F := isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one
    M.toBase M.ffEquiv M.ffEquiv_algebraMap
  let : Algebra k M.C.functionField := M.functionFieldAlgebra
  let : Algebra.EssFiniteType k F := (Algebra.EssFiniteType.iff_of_algEquiv M.ffAlgEquiv).mpr
    (essFiniteType_functionField M.toBase)
  obtain ⟨e, he⟩ := exists_rankTwoMetabelianMarking_of_abelianCoverCharacters
    hL cH hMet (π z) hNormal (by
      intro V hV l hl n
      have hcard := WeightFiltration.natCard_primePowerCharacters_oneBoundary_maxMetabelian
        M ε (by rw [hgenus]) j j.denseRange_of_isOpenImmersion hb u V hV l n
      simpa only [hgenus, mul_one, show 2 * 1 - 1 = 1 from rfl] using hcard)
  exact ⟨e, he.trans hImage.symm⟩

end AnabelianGeometry.GeometricFundamentalGroup
