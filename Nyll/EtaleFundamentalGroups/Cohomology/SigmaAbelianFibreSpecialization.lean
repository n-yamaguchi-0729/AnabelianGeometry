/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1Comparison
public import Nyll.EtaleFundamentalGroups.Cohomology.KummerCoefficientCoordinates
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1ProperSpecialization
public import Nyll.ProCGroups.Abelian.MaximalAbelianProSigma
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint
public import Nyll.ProCGroups.Abelian.RootsOfUnityCharacterCriterion

/-! # Comparing the original abelian pro-Σ quotient by finite étale H¹ -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.Abelian ProCGroups.Duality ProCGroups.ProC

namespace EtaleFundamentalGroups.Cohomology

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

universe u

/-- Bijective pullback of the actual finite H¹ classes identifies the
abelian pro-Σ fundamental groups under the original fibre map. -/
theorem exists_abelianProSigmaComparison_of_finiteH1_bijective
    {X U : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace U]
    (g : X ⟶ U) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (K : Type u) [Field K] [IsSepClosed K] (sigma : Set ℕ)
    (hI : ∀ n : sigmaTorsionIndices sigma, IsUnit ((n.val : ℕ) : K))
    (hH1 : ∀ n : sigmaTorsionIndices sigma, Function.Bijective
      (constantCohomologyPullback g
        (AddCommGrpCat.of (Additive (rootsOfUnity (n.val : ℕ) K))) 1)) :
    ∃ e : AbelianProSigmaQuotient sigma (Aut (FiniteEtale.fiber x)) ≃ₜ*
      AbelianProSigmaQuotient sigma (Aut (FiniteEtale.fiber (x ≫ g))),
      ∀ v : Aut (FiniteEtale.fiber x),
        e (AbelianProSigmaQuotient.mk sigma _ v) =
          AbelianProSigmaQuotient.mk sigma _ (FiniteEtale.fundamentalGroupHom g x v) := by
  let y := x ≫ g
  let φ := FiniteEtale.fundamentalGroupHom g x
  let f := TopologicalAbelianization.map φ
  let : TotallyDisconnectedSpace (TopologicalAbelianization (Aut (FiniteEtale.fiber x))) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator _) (Subgroup.isClosed_closedCommutator _)
  let : TotallyDisconnectedSpace (TopologicalAbelianization (Aut (FiniteEtale.fiber y))) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator _) (Subgroup.isClosed_closedCommutator _)
  have hChars (n : sigmaTorsionIndices sigma) :
      let : TopologicalSpace (rootsOfUnity (n.val : ℕ) K) := ⊥
      let : DiscreteTopology (rootsOfUnity (n.val : ℕ) K) := ⟨rfl⟩
      Function.Bijective (f.compLeft (rootsOfUnity (n.val : ℕ) K)) := by
    intro t d
    let B := rootsOfUnity (n.val : ℕ) K
    let A := AddCommGrpCat.of (Additive B)
    let : TopologicalSpace (Multiplicative A) := ⊥
    let : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
    let eX := (finiteH1AbelianCharacterEquiv A x).toEquiv.trans Additive.toMul
    let eU := (finiteH1AbelianCharacterEquiv A y).toEquiv.trans Additive.toMul
    have hNat : eX ∘ constantCohomologyPullback g A 1 = f.compLeft B ∘ eU := by
      funext a
      apply TopologicalAbelianization.hom_ext
      intro v
      change h1AbelianCharacter A x (constantCohomologyPullback g A 1 a)
          (TopologicalAbelianization.mk _ v) =
        h1AbelianCharacter A y a (TopologicalAbelianization.mk _ (φ v))
      rw [h1AbelianCharacter_apply_mk, h1AbelianCharacter_apply_mk]
      exact (DFunLike.congr_fun (h1Character_schemePullback g A x a) v).symm
    have hb := eX.bijective.comp (hH1 n)
    rw [hNat] at hb
    exact (Function.Bijective.of_comp_iff (f.compLeft B) eU.bijective).mp hb
  refine ⟨residualEquivOfBijectiveSigmaRootsOfUnityPullback K sigma hI f hChars, ?_⟩
  intro v
  rfl

/-- The same actual comparison follows from cyclic coefficients of the
original orders, using their isomorphisms with roots of unity. -/
theorem exists_abelianProSigmaComparison_of_cyclicH1_bijective
    {X U : Scheme} [ConnectedSpace X] [ConnectedSpace U]
    (g : X ⟶ U) {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (K : Type) [Field K] [IsAlgClosed K] (sigma : Set ℕ)
    (hI : ∀ n : sigmaTorsionIndices sigma, IsUnit ((n.val : ℕ) : K))
    (hH1 : ∀ n : sigmaTorsionIndices sigma,
      Function.Bijective (constantCohomologyPullback g (AddCommGrpCat.of (ZMod (n.val : ℕ))) 1)) :
    ∃ e : AbelianProSigmaQuotient sigma (Aut (FiniteEtale.fiber x)) ≃ₜ*
      AbelianProSigmaQuotient sigma (Aut (FiniteEtale.fiber (x ≫ g))),
      ∀ v : Aut (FiniteEtale.fiber x),
        e (AbelianProSigmaQuotient.mk sigma _ v) =
          AbelianProSigmaQuotient.mk sigma _ (FiniteEtale.fundamentalGroupHom g x v) := by
  apply exists_abelianProSigmaComparison_of_finiteH1_bijective g x K sigma hI
  intro n
  let A := AddCommGrpCat.of (ZMod (n.val : ℕ))
  let B := AddCommGrpCat.of (Additive (rootsOfUnity (n.val : ℕ) K))
  let e : A ≅ B := (primeToRootsCoordinate K ⟨n.val, hI n⟩).toAddCommGrpIso
  let H (Y : Scheme) := constantSheaf Y.smallEtaleTopology AddCommGrpCat ⋙
    Sheaf.functorH Y.smallEtaleTopology 1
  let eX := ((H X).mapIso e).addCommGroupIsoToAddEquiv
  let eU := ((H U).mapIso e).addCommGroupIsoToAddEquiv
  have hNat : eX ∘ constantCohomologyPullback g A 1 =
      constantCohomologyPullback g B 1 ∘ eU :=
    funext (constantCohomologyPullback_naturality g A B e.hom 1)
  have hb := eX.bijective.comp (hH1 n)
  rw [hNat] at hb
  exact (Function.Bijective.of_comp_iff _ eU.bijective).mp hb

/-- When the two actual cyclic pullbacks are bijective, the common
relative fibre functor gives the specialization equivalence of the two
original abelian pro-Σ groups. The square uses the supplied geometric path. -/
theorem exists_abelianProSigmaSpecialization_of_cyclicH1_bijective
    {U X Y : Scheme} [ConnectedSpace U] [ConnectedSpace X] [ConnectedSpace Y]
    (g : X ⟶ U) (h : Y ⟶ U)
    {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)
    (t : FiniteEtale.fiber (x ≫ g) ≅ FiniteEtale.fiber (y ≫ h))
    (K : Type) [Field K] [IsAlgClosed K] (sigma : Set ℕ)
    (hI : ∀ n : sigmaTorsionIndices sigma, IsUnit ((n.val : ℕ) : K))
    (hg : ∀ n : sigmaTorsionIndices sigma,
      Function.Bijective (constantCohomologyPullback g (AddCommGrpCat.of (ZMod (n.val : ℕ))) 1))
    (hh : ∀ n : sigmaTorsionIndices sigma,
      Function.Bijective (constantCohomologyPullback h (AddCommGrpCat.of (ZMod (n.val : ℕ))) 1)) :
    ∃ (e : AbelianProSigmaQuotient sigma (Aut (FiniteEtale.fiber y)) ≃ₜ*
          AbelianProSigmaQuotient sigma (Aut (FiniteEtale.fiber (y ≫ h))))
      (sp : AbelianProSigmaQuotient sigma (Aut (FiniteEtale.fiber x)) ≃ₜ*
          AbelianProSigmaQuotient sigma (Aut (FiniteEtale.fiber y))),
      (∀ v : Aut (FiniteEtale.fiber y), e (AbelianProSigmaQuotient.mk sigma _ v) =
        AbelianProSigmaQuotient.mk sigma _ (FiniteEtale.fundamentalGroupHom h y v)) ∧
      ∀ v : Aut (FiniteEtale.fiber x), e (sp (AbelianProSigmaQuotient.mk sigma _ v)) =
        AbelianProSigmaQuotient.mk sigma _
          ((continuousConjAut t) (FiniteEtale.fundamentalGroupHom g x v)) := by
  obtain ⟨ex, hx⟩ := exists_abelianProSigmaComparison_of_cyclicH1_bijective g x K sigma hI hg
  obtain ⟨ey, hy⟩ := exists_abelianProSigmaComparison_of_cyclicH1_bijective h y K sigma hI hh
  let d := continuousConjAut t
  let a := AbelianProSigmaQuotient.map sigma (ContinuousMonoidHom.ofClass d)
  let b := AbelianProSigmaQuotient.map sigma (ContinuousMonoidHom.ofClass d.symm)
  have ha : Function.Bijective a := by
    have hab : Function.LeftInverse b a := by
      intro z
      obtain ⟨v, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma _ z
      change AbelianProSigmaQuotient.mk sigma _ (d.symm (d v)) =
        AbelianProSigmaQuotient.mk sigma _ v
      rw [d.symm_apply_apply]
    have hba : Function.RightInverse b a := by
      intro z
      obtain ⟨v, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma _ z
      change AbelianProSigmaQuotient.mk sigma _ (d (d.symm v)) =
        AbelianProSigmaQuotient.mk sigma _ v
      rw [d.apply_symm_apply]
    exact ⟨hab.injective, hba.surjective⟩
  let D := ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
    a.toMonoidHom a.continuous_toFun ha
  refine ⟨ey, ex.trans (D.trans ey.symm), hy, fun v ↦ ?_⟩
  change ey (ey.symm (D (ex (AbelianProSigmaQuotient.mk sigma _ v)))) = _
  rw [ey.apply_symm_apply, hx]
  rfl

end EtaleFundamentalGroups.Cohomology
