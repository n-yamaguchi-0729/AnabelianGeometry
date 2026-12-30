/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.ActualWildResidualCore
public import Nyll.EtaleFundamentalGroups.Inertia.InertiaConjugateImage
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPointOrbits
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildQuotient
public import Nyll.SchemeTheory.Normalization.NativeNormalizationPrime

/-! # Detecting the wild image at one normalization prime -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory TopologicalSpace SchemeTheory NeronModelInfra ProCGroups
open scoped Pointwise

namespace EtaleFundamentalGroups.Tame

universe u v

attribute [local instance] AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion
attribute [local instance] Inertia.normalizationCommAlgGaloisAction

variable (k F Ω : Type u) [Field k] [Field F] [Field Ω]
  [Algebra F Ω] [IsSepClosure F Ω] [IsSepClosed Ω]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]
  (p : Spec (.of F) ⟶ U) [IsDominant p] [IsPreimmersion p]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]

/-- The wild images at all primes above a closed point vanish if and only if the
image of inertia at any one maximal prime has trivial prime-to-characteristic
residual core. Conjugacy transports the test to every other prime. -/
theorem normalizationWildImageAt_le_ker_iff_residualCore
    (r : ℕ) [Fact r.Prime] [CharP k r]
    (a : π₁ᵉᵗ(ξ F Ω ≫ p) →ₜ* H) (x : X) (hx : IsClosed ({x} : Set X)) :
    let A := X.presheaf.stalk x
    let _ : Algebra A F := genericFieldSourceStalkAlgebra (p ≫ j) x
    let _ : IsFractionRing A F := genericFieldSourceStalk_isFractionRing (p ≫ j) x
    let _ : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
    let _ : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ Q : Ideal (normalizationCommAlgCat A Ω), Q.IsMaximal →
      (normalizationWildImageAt k F Ω c j p x hx ≤ a.toMonoidHom.ker ↔
        let I := (Q.inertia Gal(Ω/F)).map
          (a.comp (fieldSourceAbsoluteGaloisHom F Ω p)).toMonoidHom
        (ProC.proCResidualCore (FiniteGroupClass.sigmaGroup ({r}ᶜ)) I).map I.subtype = ⊥) := by
  intro A instAF instFrac instAΩ instTower Q hQ
  have : IsDiscreteValuationRing A :=
    SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x hx
  let : Algebra k A := NeronModelInfra.stalkAlgebra c x
  have : CharP (IsLocalRing.ResidueField A) r :=
    charP_of_injective_ringHom
      ((IsLocalRing.residue A).comp (algebraMap k A)).injective r
  let q := fieldSourceAbsoluteGaloisHom F Ω p
  let m := a.comp q
  let f (R : Ideal (normalizationCommAlgCat A Ω)) :
      (Inertia.actualNormalizationInertiaGroup A F Ω R).carrier →ₜ* H :=
    { toMonoidHom := m.toMonoidHom.comp
        (Inertia.actualNormalizationInertiaInclusion A F Ω R).hom'
      continuous_toFun := m.continuous.comp continuous_subtypeVal }
  have hf (R : Ideal (normalizationCommAlgCat A Ω)) :
      (f R).toMonoidHom.range = (R.inertia Gal(Ω/F)).map m.toMonoidHom := by
    change (m.toMonoidHom.comp (R.inertia Gal(Ω/F)).subtype).range = _
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  let W (R : MaximalSpectrum (normalizationCommAlgCat A Ω)) :
      Subgroup π₁ᵉᵗ(ξ F Ω ≫ p) :=
    let : R.asIdeal.IsMaximal := R.isMaximal
    (Inertia.actualNormalizationWildSubgroup A F Ω R.asIdeal).map
      (q.toMonoidHom.comp (Inertia.actualNormalizationInertiaInclusion A F Ω R.asIdeal).hom')
  have hm (R : MaximalSpectrum (normalizationCommAlgCat A Ω)) :
      let _ : R.asIdeal.IsMaximal := R.isMaximal
      (W R).map a.toMonoidHom =
        (Inertia.actualNormalizationWildSubgroup A F Ω R.asIdeal).map
          (f R.asIdeal).toMonoidHom := by
    intro hR
    exact Subgroup.map_map _ _ _
  let Q₀ : MaximalSpectrum (normalizationCommAlgCat A Ω) := ⟨Q, hQ⟩
  let core (I : Subgroup H) :=
    (ProC.proCResidualCore (FiniteGroupClass.sigmaGroup ({r}ᶜ)) I).map I.subtype
  have hQ₀ : (W Q₀).map a.toMonoidHom = core ((Q.inertia Gal(Ω/F)).map m.toMonoidHom) :=
    (hm Q₀).trans ((Inertia.actualNormalizationWildSubgroup_map_eq_rangeResidualCore
      A F Ω Q r (f Q)).trans (congrArg core (hf Q)))
  change (⨆ R, W R) ≤ a.toMonoidHom.ker ↔ core ((Q.inertia Gal(Ω/F)).map m.toMonoidHom) = ⊥
  rw [← hQ₀]
  constructor
  · intro h
    exact (Subgroup.map_eq_bot_iff _).mpr ((le_iSup W Q₀).trans h)
  intro h
  apply iSup_le
  intro R
  have : R.asIdeal.IsMaximal := R.isMaximal
  have : Q.LiesOver (IsLocalRing.maximalIdeal A) :=
    normalizationCommAlgCat_liesOver_maximalIdeal Q
  have : R.asIdeal.LiesOver (IsLocalRing.maximalIdeal A) :=
    normalizationCommAlgCat_liesOver_maximalIdeal R.asIdeal
  have hu : Q.under A = R.asIdeal.under A :=
    (Ideal.over_def Q (IsLocalRing.maximalIdeal A)).symm.trans
      (Ideal.over_def R.asIdeal (IsLocalRing.maximalIdeal A))
  obtain ⟨σ, hσ⟩ := Inertia.normalizationPrime_exists_smul_of_base_eq A F Ω
    ⟨Q, hQ.isPrime⟩ ⟨R.asIdeal, R.isMaximal.isPrime⟩ (PrimeSpectrum.ext hu)
  have hs : σ • Q = R.asIdeal := congrArg PrimeSpectrum.asIdeal hσ
  let cg : H →ₜ* H :=
    { toMonoidHom := (MulAut.conj (m σ)).toMonoidHom
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const }
  have hI : (f Q).toMonoidHom.range.map cg.toMonoidHom =
      (f R.asIdeal).toMonoidHom.range := by
    rw [hf, hf, ← hs]
    exact (Inertia.inertia_smul_map Q σ m.toMonoidHom).symm
  have hw : ((W Q₀).map a.toMonoidHom).map cg.toMonoidHom = (W R).map a.toMonoidHom := by
    rw [hm Q₀, hm R]
    exact Inertia.actualNormalizationWildSubgroup_map_map_eq_of_inertiaRange_map
      A F Ω Q r A F Ω R.asIdeal (f Q) (f R.asIdeal) cg hI
  rw [← Subgroup.map_eq_bot_iff, ← hw, h, Subgroup.map_bot]

end EtaleFundamentalGroups.Tame
