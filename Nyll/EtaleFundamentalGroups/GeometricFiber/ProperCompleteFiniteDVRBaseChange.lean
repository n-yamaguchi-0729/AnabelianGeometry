/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteSpecializationNaturality
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.HenselianFinite

/-! # Proper finite étale covers after finite strict DVR base extension -/

public section

open CategoryTheory CategoryTheory.Limits
open ValuationTheory.DiscreteValuationField

namespace AlgebraicGeometry.FiniteEtale

universe u

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

/-- Proper base change between complete local rings with separably closed
residue fields induces an equivalence on the actual finite étale categories. -/
theorem pullback_isEquivalence_of_completeStrictLocalBaseChange
    {A R : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [IsSepClosed (IsLocalRing.ResidueField A)]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsSepClosed (IsLocalRing.ResidueField R)]
    (φ : A →+* R) [IsLocalHom φ] {Y X : Scheme.{u}}
    (g : Y ⟶ Spec (.of A)) [IsProper g] (f : X ⟶ Spec (.of R)) (a : X ⟶ Y)
    (ha : IsPullback a f g (Spec.map (CommRingCat.ofHom φ))) :
    (pullback a).IsEquivalence := by
  let r := pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  let s := pullback.fst g (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))
  let b := properClosedFiberMapOfLocalHom R f φ g a ha.w
  let : IsProper f := MorphismProperty.of_isPullback (P := @IsProper) ha inferInstance
  let : (pullback r).IsEquivalence :=
    pullback_isEquivalence_closedFiber_of_isProper_of_isAdicComplete R f
  let : (pullback s).IsEquivalence :=
    pullback_isEquivalence_closedFiber_of_isProper_of_isAdicComplete A g
  let : (pullback b).IsEquivalence :=
    pullback_properClosedFiberMapOfLocalHom_isEquivalence R f φ g a ha.w ha
  have heq : b ≫ s = r ≫ a := properClosedFiberMapOfLocalHom_fst R f φ g a ha.w
  let c : pullback (r ≫ a) ≅ pullback a ⋙ pullback r :=
    MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤) r a _ rfl
  let d : pullback (r ≫ a) ≅ pullback s ⋙ pullback b :=
    MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤) b s _ heq.symm
  let : (pullback a ⋙ pullback r).IsEquivalence :=
    Functor.isEquivalence_of_iso (c.symm ≪≫ d).symm
  exact Functor.isEquivalence_of_comp_right (pullback a) (pullback r)

/-- An actual finite extension of a complete strict DVR has the same proper
finite étale covers, with the pullback given by the original family map. -/
theorem pullback_isEquivalence_of_finiteCompleteStrictDVRBaseChange
    {A R : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [IsSepClosed (IsLocalRing.ResidueField A)]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    [Algebra A R] [Module.Finite A R] (hι : Function.Injective (algebraMap A R))
    {Y X : Scheme.{u}} (g : Y ⟶ Spec (.of A)) [IsProper g]
    (f : X ⟶ Spec (.of R)) (a : X ⟶ Y)
    (ha : IsPullback a f g (Spec.map (CommRingCat.ofHom (algebraMap A R)))) :
    (pullback a).IsEquivalence := by
  let ι := algebraMap A R
  have hcontract : (IsLocalRing.maximalIdeal R).under A = IsLocalRing.maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) (IsLocalRing.maximalIdeal R))
  let : IsLocalHom ι := ((IsLocalRing.local_hom_tfae ι).out 1 5).mpr hcontract
  let I := IsLocalRing.maximalIdeal A
  let J := IsLocalRing.maximalIdeal R
  let IR := I.map ι
  have hIR : IR ≤ J := Ideal.map_le_iff_le_comap.mpr (le_of_eq hcontract.symm)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hπI : π ∈ I := (IsLocalRing.mem_maximalIdeal π).2 hπ.not_isUnit
  have hIR₀ : IR ≠ ⊥ := by
    intro he
    have hm : ι π ∈ IR := Ideal.mem_map_of_mem ι hπI
    rw [he, Ideal.mem_bot] at hm
    exact hπ.ne_zero (hι (hm.trans ι.map_zero.symm))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hIR₀ hϖ
  have hnJ : IR = J ^ n := by
    have hJ : J = Ideal.span {ϖ} := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
    rw [hn, ← Ideal.span_singleton_pow, ← hJ]
  have hnpos : 0 < n := by
    by_contra h
    have hn₀ := Nat.eq_zero_of_not_pos h
    rw [hnJ, hn₀, pow_zero, Ideal.one_eq_top] at hIR
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp hIR)
  have hA : IsAdicComplete I R := isAdicComplete_of_moduleFinite I
  have hR : IsAdicComplete IR R := (isAdicComplete_map_algebraMap_iff (I := I) (S := R)).mpr hA
  let : IsAdicComplete (J ^ n) R := hnJ ▸ hR
  let : IsAdicComplete J R := isAdicComplete_of_isAdicComplete_pow (M := R) J hnpos
  exact pullback_isEquivalence_of_completeStrictLocalBaseChange ι g f a ha

end AlgebraicGeometry.FiniteEtale
