/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.PrimeToCharResidues
public import Nyll.AnabelianGeometry.WeightFiltration.FiniteResidueSequence
public import Nyll.AlgebraicCurves.Models.Points.RationalPointExistence
public import Nyll.ProCGroups.ProC.MaximalQuotients.SubgroupComparison
public import Nyll.ProCGroups.ProP.ContinuousH1
public import Nyll.ProCGroups.ProC.InverseLimits.Predicates

/-!
# Actual boundary inertia has primitive image in the maximal pro-p group

A boundary residue with values 1 and -1 at two distinct cusps produces a genuine finite
étale character nontrivial on the original inertia. Its factorization through the actual
maximal pro-p quotient detects an inertia element outside the Frattini subgroup. This
supplies primitivity from the curve, rather than assuming an inertia basis or a faithful
model.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicCurve
open SchemeTheory EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Cohomology
open ProCGroups ProCGroups.ProC ClassFieldTower.ProP
open AnabelianGeometry.FiniteField

namespace AnabelianGeometry.WeightFiltration

/-- With a second cusp, the original boundary inertia contains an element whose image
in the actual maximal pro-p quotient is nonzero modulo p-th powers and commutators. -/
theorem exists_boundaryInertia_image_not_mem_powerCommutator
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] (M : CurveModel K F)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra F X.functionField]
    (hfield : algebraMap F X.functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra X.functionField Ω] [Algebra F Ω]
    [IsScalarTower F X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω] [IsSepClosure F Ω]
    (v w : M.openBoundaryPlaces j) (hvw : v ≠ w)
    [Algebra v.val.toValuationSubring Ω] [IsScalarTower v.val.toValuationSubring F Ω]
    [Algebra K Ω] [IsScalarTower K v.val.toValuationSubring Ω]
    (Q : Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω)) [Q.IsMaximal]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    (P : Type 1) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] :
    let η := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω))
    let ξ := η ≫ X.fromSpecStalk (genericPoint X)
    ∀ (π : Aut (FiniteEtale.fiber ξ) →ₜ* P),
      IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom →
      ∃ g : P, g ∈ (genericPlaceInertia X v.val Q).map π.toMonoidHom ∧
        g ∉ closedPowerCommutator p P := by
  classical
  intro η ξ π hπ
  let : Fintype (M.openBoundaryPlaces j) := (M.openBoundaryPlaces_finite j).fintype
  let n : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
  let a : M.openBoundaryPlaces j → ZMod p := Pi.single v 1 - Pi.single w 1
  have ha : ∑ z, a z = 0 := by
    simp only [a, Pi.sub_apply, Finset.sum_sub_distrib, Fintype.sum_pi_single', sub_self]
  obtain ⟨ε⟩ := M.nonempty_rationalPoint
  obtain ⟨c, hc⟩ := exists_finiteH1_of_sum_eq_zero M n j hj hp ξ ε v a ha
  have hcv : finiteResidue M n j hj hp ξ c v = 1 := by
    rw [hc]
    simp only [a, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hvw, sub_zero]
    rfl
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let : NeZero (p : K) := ⟨hp.ne_zero⟩
  let : TopologicalSpace (rootsOfUnity p K) := ⊥
  let : DiscreteTopology (rootsOfUnity p K) := ⟨rfl⟩
  let C := AddCommGrpCat.of (Additive (rootsOfUnity p K))
  let χ₀ : Aut (FiniteEtale.fiber ξ) →ₜ* Multiplicative C := h1Character C ξ c
  have hnontrivial : ¬ genericPlaceInertia X v.val Q ≤ χ₀.toMonoidHom.ker := by
    intro h
    have hz := (finiteResidue_apply_eq_zero_iff_inertia_le_ker_of_isUnit
      M n j hj hp hfield v Q c).mpr h
    exact (one_ne_zero : (1 : ZMod p) ≠ 0) (hcv.symm.trans hz)
  obtain ⟨g, hg, hχg⟩ : ∃ g ∈ genericPlaceInertia X v.val Q, χ₀ g ≠ 1 := by
    by_contra h
    apply hnontrivial
    intro g hg
    by_contra hχg
    exact h ⟨g, hg, hχg⟩
  let e : Multiplicative C ≃* Multiplicative (ZMod p) :=
    mulEquivOfCyclicCardEq (by
      change Nat.card (rootsOfUnity p K) = Nat.card (ZMod p)
      rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity, Nat.card_zmod])
  let ec : Multiplicative C →ₜ* Multiplicative (ZMod p) :=
    ⟨e.toMonoidHom, continuous_of_discreteTopology⟩
  let χ := ec.comp χ₀
  let liftC : Multiplicative (ZMod p) →ₜ* ULift.{1} (Multiplicative (ZMod p)) :=
    ⟨{ toFun := ULift.up, map_one' := rfl, map_mul' := fun _ _ => rfl }, continuous_uliftUp⟩
  let lowerC : ULift.{1} (Multiplicative (ZMod p)) →ₜ* Multiplicative (ZMod p) :=
    ⟨MulEquiv.ulift.toMonoidHom, continuous_uliftDown⟩
  have hC : HasPGroupOpenNormalBasis p (ULift.{1} (Multiplicative (ZMod p))) :=
    HasOpenNormalBasisInClass.of_finite_discrete
      (FiniteGroupClass.pGroup_formation p).quotientClosed
      ⟨inferInstance, IsPGroup.of_card (n := 1) (by
        simp only [Nat.card_eq_fintype_card, Fintype.card_ulift,
          Fintype.card_multiplicative, ZMod.card, pow_one])⟩
  obtain ⟨ψ, hψ, _⟩ := hπ.existsUnique_lift hC
    (liftC.comp χ).toMonoidHom (liftC.comp χ).continuous_toFun
  let ψc : P →ₜ* Multiplicative (ZMod p) := lowerC.comp ⟨ψ, hψ.1⟩
  have hfac : ψc (π g) = χ g :=
    congrArg lowerC (DFunLike.congr_fun hψ.2 g)
  refine ⟨π g, ⟨g, hg, rfl⟩, ?_⟩
  intro hmem
  have hzero : ψc (π g) = 1 := closedPowerCommutator_le_character_ker ψc hmem
  apply hχg
  apply e.injective
  change χ g = e 1
  rw [← hfac, hzero, map_one]

end AnabelianGeometry.WeightFiltration
