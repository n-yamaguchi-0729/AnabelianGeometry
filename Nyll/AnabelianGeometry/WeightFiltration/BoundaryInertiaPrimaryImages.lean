module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Models.Points.RationalPointExistence
public import Nyll.AnabelianGeometry.FiniteField.BoundaryPermutationTrace
public import Nyll.AnabelianGeometry.WeightFiltration.PrimeToCharResidues
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualPowerDetection
public import Nyll.ProCGroups.Abelian.ProSigmaPrimarySeparation

/-! # Separation of boundary inertia by abelian pro-Σ and primary characters -/

public section

noncomputable section

namespace AnabelianGeometry.WeightFiltration

open AlgebraicGeometry CategoryTheory AlgebraicCurve
open SchemeTheory EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Cohomology
open AnabelianGeometry.FiniteField ProCGroups ProCGroups.Abelian ProCGroups.ProC

/-- A sum-zero Kummer residue vector separates the images of distinct boundary
inertia groups in the actual abelian pro-Σ quotient. Its exponent can be any
invertible prime in Σ, in any characteristic. -/
theorem boundaryInertia_proSigmaImage_injective
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra F X.functionField]
    (hfield : algebraMap F X.functionField = (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra X.functionField Ω] [Algebra F Ω]
    [IsScalarTower F X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω] [IsSepClosure F Ω]
    [∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower v.val.toValuationSubring F Ω]
    [Algebra K Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower K v.val.toValuationSubring Ω]
    (Q : ∀ v : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
    [∀ v, (Q v).IsMaximal] [Finite (M.openBoundaryPlaces j)]
    (sigma : Set ℕ) (ℓ : ℕ) [Fact ℓ.Prime] (hmem : ℓ ∈ sigma) (hℓ : IsUnit (ℓ : K))
    (hcard : 3 ≤ Nat.card (M.openBoundaryPlaces j)) :
    let η := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω))
    let ξ := η ≫ X.fromSpecStalk (genericPoint X)
    let ab := (AbelianProSigmaQuotient.mk sigma (Aut (FiniteEtale.fiber ξ))).toMonoidHom
    Function.Injective (fun v : M.openBoundaryPlaces j =>
      (genericPlaceInertia X v.val (Q v)).map ab) := by
  classical
  let B := M.openBoundaryPlaces j
  let : Fintype B := Fintype.ofFinite B
  intro η ξ ab p q heq
  by_contra hpq
  have hlt : ({p, q} : Finset B).card < (Finset.univ : Finset B).card := by
    rw [Finset.card_pair hpq, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hcard
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hpr : p ≠ r := by
    intro h
    apply hr
    rw [← h]
    exact Finset.mem_insert_self p {q}
  have hqr : q ≠ r := by
    intro h
    apply hr
    rw [← h]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  let n : ℕ+ := ⟨ℓ, (Fact.out : ℓ.Prime).pos⟩
  have hn : IsUnit ((n : ℕ) : K) := hℓ
  let a : B → ZMod ℓ := Pi.single p 1 - Pi.single r 1
  have ha : ∑ v, a v = 0 := by
    simp only [a, Pi.sub_apply, Finset.sum_sub_distrib, Fintype.sum_pi_single', sub_self]
  obtain ⟨ε⟩ := M.nonempty_rationalPoint
  obtain ⟨c, hc⟩ := exists_finiteH1_of_sum_eq_zero M n j hj hn ξ ε p a ha
  have hcp : finiteResidue M n j hj hn ξ c p = 1 := by
    rw [hc]
    change a p = (1 : ZMod ℓ)
    simp only [a, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hpr, sub_zero]
  have hcq : finiteResidue M n j hj hn ξ c q = 0 := by
    rw [hc]
    change a q = (0 : ZMod ℓ)
    simp only [a, Pi.sub_apply, Pi.single_eq_of_ne (Ne.symm hpq), Pi.single_eq_of_ne hqr, sub_self]
  let : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  let : TopologicalSpace (rootsOfUnity ℓ K) := ⊥
  let : DiscreteTopology (rootsOfUnity ℓ K) := ⟨rfl⟩
  let C := AddCommGrpCat.of (Additive (rootsOfUnity ℓ K))
  let χ : Aut (FiniteEtale.fiber ξ) →ₜ* rootsOfUnity ℓ K := h1Character C ξ c
  have hsigma : FiniteGroupClass.IsSigmaNumber sigma ℓ := by
    intro p hp hnot hdiv
    have he := (Nat.prime_dvd_prime_iff_eq hp (Fact.out : ℓ.Prime)).mp hdiv
    exact hnot (he.symm ▸ hmem)
  have hpow (t : rootsOfUnity ℓ K) : t ^ ℓ = 1 := by
    apply Subtype.ext
    apply Units.ext
    exact (mem_rootsOfUnity' ℓ _).mp t.property
  let R := proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
    (TopologicalAbelianization (Aut (FiniteEtale.fiber ξ)))
  let χab := TopologicalAbelianization.lift χ
  let ψ := QuotientGroup.liftₜ R χab
    (proCResidualCore_le_ker_of_finite_exponent sigma χab ℓ hsigma hpow)
  have hψ (g : Aut (FiniteEtale.fiber ξ)) : ψ (ab g) = χ g := rfl
  have hq : genericPlaceInertia X q.val (Q q) ≤ χ.toMonoidHom.ker :=
    (finiteResidue_apply_eq_zero_iff_inertia_le_ker_of_isUnit
      M n j hj hn hfield q (Q q) c).mp hcq
  have hp : genericPlaceInertia X p.val (Q p) ≤ χ.toMonoidHom.ker := by
    intro g hg
    have hImage : ab g ∈ (genericPlaceInertia X p.val (Q p)).map ab := ⟨g, hg, rfl⟩
    change (genericPlaceInertia X p.val (Q p)).map ab =
      (genericPlaceInertia X q.val (Q q)).map ab at heq
    rw [heq] at hImage
    obtain ⟨t, ht, he⟩ := hImage
    change χ g = 1
    calc
      χ g = ψ (ab g) := (hψ g).symm
      _ = ψ (ab t) := congrArg ψ he.symm
      _ = χ t := hψ t
      _ = 1 := hq ht
  have hz := (finiteResidue_apply_eq_zero_iff_inertia_le_ker_of_isUnit
    M n j hj hn hfield p (Q p) c).mpr hp
  let : Fact (1 < (n : ℕ)) := ⟨(Fact.out : ℓ.Prime).one_lt⟩
  exact (one_ne_zero : (1 : ZMod (n : ℕ)) ≠ 0) (hcp.symm.trans hz)

/-- The prime-level separation uses the identical geometric Kummer classes. -/
theorem boundaryInertia_proPrimaryImage_injective
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra F X.functionField]
    (hfield : algebraMap F X.functionField = (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra X.functionField Ω] [Algebra F Ω]
    [IsScalarTower F X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω] [IsSepClosure F Ω]
    [∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower v.val.toValuationSubring F Ω]
    [Algebra K Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower K v.val.toValuationSubring Ω]
    (Q : ∀ v : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
    [∀ v, (Q v).IsMaximal] [Finite (M.openBoundaryPlaces j)]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))
    (hcard : 3 ≤ Nat.card (M.openBoundaryPlaces j)) :
    let η := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω))
    let ξ := η ≫ X.fromSpecStalk (genericPoint X)
    let ab := (AbelianProPQuotient.mk ℓ (Aut (FiniteEtale.fiber ξ))).toMonoidHom
    Function.Injective (fun v : M.openBoundaryPlaces j =>
      (genericPlaceInertia X v.val (Q v)).map ab) := by
  intro η ξ ab
  let G := Aut (FiniteEtale.fiber ξ)
  let P (C : FiniteGroupClass) : Prop :=
    Function.Injective (fun v : M.openBoundaryPlaces j =>
      (genericPlaceInertia X v.val (Q v)).map
        ((QuotientGroup.mk' (proCResidualCore C (TopologicalAbelianization G))).comp
          (TopologicalAbelianization.mk G)))
  change P (FiniteGroupClass.pGroup ℓ)
  rw [← FiniteGroupClass.sigmaGroup_singleton_eq_pGroup]
  exact boundaryInertia_proSigmaImage_injective M j hj hfield Q {ℓ} ℓ (Set.mem_singleton ℓ) hℓ hcard

end AnabelianGeometry.WeightFiltration
