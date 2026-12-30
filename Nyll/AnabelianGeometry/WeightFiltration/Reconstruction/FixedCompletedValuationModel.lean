/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FinitePlaceCompleteValuationModel
public import Nyll.ValuedFieldTheory.Valuation.Completion.FixedCompletedDVRResidueAction
public import Nyll.ValuedFieldTheory.Valuation.Completion.HenselianCompatibleClosureActions
public import StacksFrontier.RingTheory.Valuation.StrictlyHenselian

/-! # The fixed completed valuation model for decomposition-group actions -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open ValuationTheory ValuationTheory.DiscreteValuationField IsLocalRing
open RamificationTheory.HilbertRamification.ValuationSubring
open EtaleFundamentalGroups.StrictHenselian

namespace AnabelianGeometry.WeightFiltration

universe u

private theorem fractionAction_fixes_base_of_ringAction_fixes_base
    {A F O E : Type*} [CommRing A] [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F]
    [CommRing O] [Field E] (i : A →+* O) (j : O →+* E) (b : F →+* E)
    (t : O ≃+* O) (τ : E ≃+* E)
    (hb : j.comp i = b.comp (algebraMap A F)) (ht : t.toRingHom.comp i = i)
    (hτ : τ.toRingHom.comp j = j.comp t.toRingHom) : τ.toRingHom.comp b = b := by
  apply IsFractionRing.ringHom_ext (A := A)
  intro z
  change τ (b (algebraMap A F z)) = b (algebraMap A F z)
  have hz : j (i z) = b (algebraMap A F z) := RingHom.congr_fun hb z
  rw [← hz]
  exact (RingHom.congr_fun hτ (i z)).trans (congrArg j (RingHom.congr_fun ht z))

private theorem fractionAction_intertwines_of_ringAction
    {D B K : Type*} [CommRing D] [IsDomain D] [Field B] [Algebra D B] [IsFractionRing D B]
    [Field K] [Algebra B K] (j : D →+* K)
    (hj : (algebraMap B K).comp (algebraMap D B) = j)
    (T : D ≃+* D) (σ : K ≃+* K)
    (hT : σ.toRingHom.comp j = j.comp T.toRingHom) :
    σ.toRingHom.comp (algebraMap B K) =
      (algebraMap B K).comp (IsFractionRing.ringEquivOfRingEquiv T : B ≃+* B).toRingHom := by
  apply IsFractionRing.ringHom_ext (A := D)
  intro z
  change σ (algebraMap B K (algebraMap D B z)) =
    algebraMap B K (IsFractionRing.ringEquivOfRingEquiv T (algebraMap D B z))
  exact (congrArg σ (RingHom.congr_fun hj z)).trans
    ((RingHom.congr_fun hT z).trans ((RingHom.congr_fun hj (T z)).symm.trans
      (congrArg (algebraMap B K) (IsFractionRing.ringEquivOfRingEquiv_algebraMap T z).symm)))

private theorem compare_fixed_residueActions
    {D O V : Type*} [CommRing D] [IsLocalRing D] [CommRing O] [IsLocalRing O]
    [CommRing V] [IsLocalRing V]
    (e₀ : ResidueField D ≃+* ResidueField O) (r : ResidueField O ≃+* ResidueField V)
    (ev : D → ResidueField V) (T : D ≃+* D) (t : O ≃+* O) (d : ResidueField V ≃+* ResidueField V)
    (hEval : ∀ z : D, r (e₀ (residue D z)) = ev z)
    (hT : ∀ z : D, ev (T z) = d (ev z))
    (hRes : e₀.trans (ResidueField.mapEquiv t) = (ResidueField.mapEquiv T).trans e₀) :
    r.trans d = (ResidueField.mapEquiv t).trans r := by
  apply RingEquiv.ext
  intro y
  obtain ⟨z, rfl⟩ := e₀.surjective y
  obtain ⟨a, rfl⟩ := residue_surjective z
  let : IsLocalHom T.toRingHom :=
    isLocalHom_of_leftInverse T.symm.toRingHom T.symm_apply_apply
  have hmap : (ResidueField.mapEquiv T) (residue D a) = residue D (T a) :=
    ResidueField.map_residue T.toRingHom a
  calc
    _ = d (ev a) := congrArg d (hEval a)
    _ = ev (T a) := (hT a).symm
    _ = r (e₀ (residue D (T a))) := (hEval (T a)).symm
    _ = r (e₀ ((ResidueField.mapEquiv T) (residue D a))) := congrArg (r ∘ e₀) hmap.symm
    _ = _ := congrArg (fun f : ResidueField D ≃+* ResidueField O =>
      r (f (residue D a))) hRes.symm

private theorem completedDVR_actions_of_stalk
    {A F D B K V : Type u} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field B] [Algebra D B] [IsFractionRing D B] [HenselianRing D (maximalIdeal D)]
    [Field K] [Algebra B K] [CommRing V] [IsLocalRing V]
    (φ : A →+* D) (j : D →+* K) (b₀ : F →+* B)
    (hjB : (algebraMap B K).comp (algebraMap D B) = j) :
    let W := henselianDVFOfFractionRing D B
    let E := W.valuation.Completion
    let w : Valuation E W.ValueGroup := Valued.v
    let O := w.valuationSubring
    let b := (algebraMap B E).comp b₀
    ∀ (i₀ : D →+* O) (e₀ : ResidueField D ≃+* ResidueField O)
      (r : ResidueField O ≃+* ResidueField V) (ev : D → ResidueField V),
      let i := i₀.comp φ
      O.subtype.comp i = b.comp (algebraMap A F) →
      (∀ z : D, r (e₀ (residue D z)) = ev z) →
      (∀ T : D ≃+* D,
        let ρ : B ≃+* B := IsFractionRing.ringEquivOfRingEquiv T
        let hρ := dvr_fractionRingEquiv_isEquiv D B T
        let t := W.toDVF.completionValuationSubringEquiv ρ hρ
        t.toRingHom.comp i₀ = i₀.comp T.toRingHom ∧
          e₀.trans (ResidueField.mapEquiv t) = (ResidueField.mapEquiv T).trans e₀) →
      ∀ (T : D ≃+* D) (σ : K ≃+* K) (d : ResidueField V ≃+* ResidueField V),
        (∀ z : A, T (φ z) = φ z) →
        (∀ z : D, ev (T z) = d (ev z)) →
        σ.toRingHom.comp j = j.comp T.toRingHom →
        ∃ (t : O ≃+* O) (τ : E ≃+* E) (ρ : B ≃+* B),
          t.toRingHom.comp i = i ∧
          τ.toRingHom.comp O.subtype = O.subtype.comp t.toRingHom ∧
          τ.toRingHom.comp b = b ∧
          r.trans d = (ResidueField.mapEquiv t).trans r ∧
          τ.toRingHom.comp (algebraMap B E) = (algebraMap B E).comp ρ.toRingHom ∧
          σ.toRingHom.comp (algebraMap B K) = (algebraMap B K).comp ρ.toRingHom := by
  intro W E w O b i₀ e₀ r ev i hbI hEval hFixed T σ d hT hTres hσj
  let ρ : B ≃+* B := IsFractionRing.ringEquivOfRingEquiv T
  let hρ := dvr_fractionRingEquiv_isEquiv D B T
  let τ := W.toDVF.completionRingEquiv W.toDVF ρ hρ
  let t := W.toDVF.completionValuationSubringEquiv ρ hρ
  obtain ⟨hInt, hRes⟩ := hFixed T
  have ht : t.toRingHom.comp i = i := by
    apply RingHom.ext
    intro z
    exact (RingHom.congr_fun hInt (φ z)).trans (congrArg i₀ (hT z))
  have hτ : τ.toRingHom.comp O.subtype = O.subtype.comp t.toRingHom :=
    RingHom.ext fun z => (DVF.completionValuationSubringEquiv_coe W.toDVF ρ hρ z).symm
  have hbτ : τ.toRingHom.comp b = b :=
    fractionAction_fixes_base_of_ringAction_fixes_base i O.subtype b t τ hbI ht hτ
  have hrσ : r.trans d = (ResidueField.mapEquiv t).trans r :=
    compare_fixed_residueActions e₀ r ev T t d hEval hTres hRes
  have hτB : τ.toRingHom.comp (algebraMap B E) = (algebraMap B E).comp ρ.toRingHom :=
    RingHom.ext (DVF.completionRingEquiv_algebraMap W.toDVF W.toDVF ρ hρ)
  have hσB := fractionAction_intertwines_of_ringAction j hjB T σ hσj
  exact ⟨t, τ, ρ, ht, hτ, hbτ, hrσ, hτB, hσB⟩

/-- The strict-stalk completion has fixed original coefficients,
residue comparison, and inertia. The action on its valuation ring and
fraction field is compatible with every original decomposition element. -/
theorem exists_fixed_completedValuationRingComparison
    (A F K : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra F K] [IsAlgClosed K] [Algebra.IsAlgebraic F K]
    (V : ValuationSubring K) [Algebra A V] [Algebra A K]
    [IsScalarTower A V K] [IsScalarTower A F K] [IsLocalHom (algebraMap A V)]
    [Algebra (ResidueField A) (ResidueField V)]
    [Algebra.IsSeparable (ResidueField A) (ResidueField V)]
    (hResidue : algebraMap (ResidueField A) (ResidueField V) =
      ResidueField.map (algebraMap A V)) :
    ∃ (B : Type u) (_ : Field B) (_ : Algebra B K) (_ : IsSepClosure B K)
      (W : HenselianDVF.{u, 0} B),
      let E := W.valuation.Completion
      ∃ (C : CompleteDVF.{u, 0} E) (i : A →+* C.valuationSubring) (_ : IsLocalHom i)
        (b₀ : F →+* B) (r : ResidueField C.valuationSubring ≃+* ResidueField V)
        (eI : V.inertiaSubgroup F ≃* (K ≃ₐ[B] K)),
        let b := (algebraMap B E).comp b₀
        C.valuation.valuationSubring.subtype.comp i = b.comp (algebraMap A F) ∧
        r.toRingHom.comp (ResidueField.map i) = ResidueField.map (algebraMap A V) ∧
        (algebraMap B K).comp b₀ = algebraMap F K ∧
        (∀ s z, eI s z = s.val.val z) ∧
        ∀ σ : decompositionGroup F V,
          let Dσ := MulSemiringAction.toRingAut (decompositionGroup F V) V σ
          ∃ (t : C.valuationSubring ≃+* C.valuationSubring) (τ : E ≃+* E) (ρ : B ≃+* B),
            t.toRingHom.comp i = i ∧
            τ.toRingHom.comp C.valuation.valuationSubring.subtype =
              C.valuation.valuationSubring.subtype.comp t.toRingHom ∧
            τ.toRingHom.comp b = b ∧
            r.trans (ResidueField.mapEquiv Dσ) = (ResidueField.mapEquiv t).trans r ∧
            τ.toRingHom.comp (algebraMap B E) = (algebraMap B E).comp ρ.toRingHom ∧
            σ.val.toRingHom.comp (algebraMap B K) = (algebraMap B K).comp ρ.toRingHom := by
  let : HenselianLocalRing V :=
    (strictlyHenselianLocalRing_of_isIntegrallyClosed (↥V) K).toHenselianLocalRing
  let : IsAlgClosed (ResidueField V) :=
    IsLocalRing.isAlgClosed_residueField_of_isIntegrallyClosed (↥V) K
  let h := algebraMap A V
  let δ := (residue V).comp h
  let : IsLocalHom δ := RingHom.isLocalHom_comp _ _
  let s := Spec.map (CommRingCat.ofHom δ)
  let D := geometricStalk s
  let φ := geometricStalkStructureMap δ
  let j := (algebraMap V K).comp (geometricStalkToHenselian h)
  let : IsDiscreteValuationRing D := geometricStalk_isDiscreteValuationRing δ
  obtain ⟨hj, hSep, eI, heI⟩ := exists_geometricStalk_inertiaFractionEquiv A F K V
  let B := FractionRing D
  let jB : B →+* K := IsFractionRing.lift hj
  let : Algebra B K := jB.toAlgebra
  let : IsSepClosure B K := hSep
  let W := henselianDVFOfFractionRing D B
  let E := W.valuation.Completion
  let C : CompleteDVF.{u, 0} E :=
    { ValueGroup := W.ValueGroup
      valuation := Valued.v
      instCompleteDiscrete := Valuation.completion_isCompleteDiscrete W.valuation }
  obtain ⟨i₀, hi₀, e₀, hFrac, he₀, hFixed⟩ :=
    exists_fixed_valuationCompletion_localRing_residue_action D B
  let : IsLocalHom i₀ := hi₀
  let : IsLocalHom φ := geometricStalkStructureMap_isLocalHom δ
  let i := i₀.comp φ
  let : IsLocalHom i := RingHom.isLocalHom_comp _ _
  have hφj : j.comp φ = (algebraMap F K).comp (algebraMap A F) := by
    rw [RingHom.comp_assoc, geometricStalkToHenselian_comp_structure,
      ← IsScalarTower.algebraMap_eq A V K, IsScalarTower.algebraMap_eq A F K]
  have hφ : Function.Injective φ := by
    intro a b he
    have hInj : Function.Injective (j.comp φ) :=
      hφj.symm ▸ (algebraMap F K).injective.comp (IsFractionRing.injective A F)
    exact hInj (congrArg j he)
  let hAB := (algebraMap D B).comp φ
  have hABinj : Function.Injective hAB := (IsFractionRing.injective D B).comp hφ
  let b₀ : F →+* B := IsFractionRing.lift hABinj
  let b := (algebraMap B E).comp b₀
  have hb₀ (z : A) : b₀ (algebraMap A F z) = hAB z :=
    IsFractionRing.lift_algebraMap hABinj z
  have hbI : C.valuation.valuationSubring.subtype.comp i = b.comp (algebraMap A F) := by
    apply RingHom.ext
    intro z
    exact (RingHom.congr_fun hFrac (φ z)).trans (congrArg (algebraMap B E) (hb₀ z).symm)
  have hBase : (algebraMap B K).comp b₀ = algebraMap F K := by
    apply IsFractionRing.ringHom_ext (A := A)
    intro z
    change jB (b₀ (algebraMap A F z)) = algebraMap F K (algebraMap A F z)
    rw [hb₀ z]
    exact (IsFractionRing.lift_algebraMap (K := B) hj (φ z)).trans (RingHom.congr_fun hφj z)
  have hδ : (algebraMap (ResidueField A) (ResidueField V)).comp (residue A) = δ := by
    rw [hResidue]
    exact RingHom.ext (ResidueField.map_residue h)
  let e₁ := RingEquiv.ofBijective (geometricStalkResidueEmbedding s) (by
    change Function.Bijective (geometricStalkResidueEmbedding (Spec.map (CommRingCat.ofHom δ)))
    rw [← hδ]
    exact geometricStalkResidueEmbedding_bijective A (ResidueField V))
  let r := e₀.symm.trans e₁
  have hEval (z : D) : e₁ (residue D z) = geometricStalkEvaluation s z :=
    ResidueField.lift_residue_apply _ _
  have hEval₀ (z : D) : e₀ (residue D z) = residue C.valuationSubring (i₀ z) :=
    (RingHom.congr_fun he₀ (residue D z)).trans (ResidueField.map_residue i₀ z)
  have hr (z : D) : r (residue C.valuationSubring (i₀ z)) = geometricStalkEvaluation s z :=
    (congrArg r (hEval₀ z).symm).trans
      ((congrArg e₁ (e₀.symm_apply_apply (residue D z))).trans (hEval z))
  have hri : r.toRingHom.comp (ResidueField.map i) = ResidueField.map h := by
    apply RingHom.ext
    intro y
    obtain ⟨z, rfl⟩ := residue_surjective y
    exact (congrArg r (ResidueField.map_residue i z)).trans
      ((hr (φ z)).trans ((geometricStalkStructureMap_evaluation_apply δ z).trans
        (ResidueField.map_residue h z).symm))
  refine ⟨B, inferInstance, inferInstance, hSep, W, C, i, inferInstance,
    b₀, r, eI, hbI, hri, hBase, heI, ?_⟩
  intro σ Dσ
  have hDBase : Dσ.toRingHom.comp h = h := by
    apply RingHom.ext
    intro z
    apply Subtype.ext
    change σ.val (algebraMap V K (algebraMap A V z)) =
      algebraMap V K (algebraMap A V z)
    rw [← IsScalarTower.algebraMap_apply A V K, IsScalarTower.algebraMap_apply A F K]
    exact σ.val.commutes (algebraMap A F z)
  let : IsLocalHom Dσ.toRingHom :=
    isLocalHom_of_leftInverse Dσ.symm.toRingHom Dσ.symm_apply_apply
  let d := ResidueField.mapEquiv Dσ
  have hd : (residue V).comp Dσ.toRingHom = d.toRingHom.comp (residue V) :=
    RingHom.ext fun z => (ResidueField.map_residue Dσ.toRingHom z).symm
  obtain ⟨T, hT, hTres, hTEquiv⟩ :=
    exists_geometricStalkEquiv_intertwiningHenselian h Dσ d hDBase hd
  have hjB : (algebraMap B K).comp (algebraMap D B) = j :=
    RingHom.ext fun z => IsFractionRing.lift_algebraMap (K := B) hj z
  have hσj : σ.val.toRingHom.comp j = j.comp T.toRingHom := by
    apply RingHom.ext
    intro z
    change algebraMap V K (Dσ (geometricStalkToHenselian h z)) =
      algebraMap V K (geometricStalkToHenselian h (T z))
    exact congrArg (algebraMap V K) (RingHom.congr_fun hTEquiv z)
  exact completedDVR_actions_of_stalk φ j b₀ hjB i₀ e₀ r
    (fun z => geometricStalkEvaluation s z) hbI
    (fun z => (congrArg r (hEval₀ z)).trans (hr z)) hFixed T σ.val.toRingEquiv d hT hTres hσj

/-- At a chosen extension of a discrete valuation, the completed strict DVR,
its algebraic closure and the maps from the original fields can be chosen
once. Every original decomposition-group element then supplies its own
compatible fraction-field, valuation-ring and residue actions on these
fixed objects. -/
theorem exists_fixed_completedValuationComparison
    (A F K : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra F K] [IsAlgClosed K] [Algebra.IsAlgebraic F K]
    (V : ValuationSubring K) [Algebra A V] [Algebra A K]
    [IsScalarTower A V K] [IsScalarTower A F K] [IsLocalHom (algebraMap A V)]
    [Algebra (ResidueField A) (ResidueField V)]
    [Algebra.IsSeparable (ResidueField A) (ResidueField V)]
    (hResidue : algebraMap (ResidueField A) (ResidueField V) =
      ResidueField.map (algebraMap A V)) :
    ∃ (E : Type u) (_ : Field E) (C : CompleteDVF.{u, 0} E)
      (i : A →+* C.valuationSubring) (_ : IsLocalHom i) (b : F →+* E)
      (r : ResidueField C.valuationSubring ≃+* ResidueField V),
      C.valuation.valuationSubring.subtype.comp i = b.comp (algebraMap A F) ∧
      r.toRingHom.comp (ResidueField.map i) = ResidueField.map (algebraMap A V) ∧
      ∃ (Z : Type u) (_ : Field Z) (_ : Algebra E Z) (_ : IsAlgClosure E Z)
        (g : K →+* Z) (e : V.inertiaSubgroup F ≃* (Z ≃ₐ[E] Z)),
        (algebraMap E Z).comp b = g.comp (algebraMap F K) ∧
        (∀ s z, e s (g z) = g (s.val.val z)) ∧
        ∀ σ : decompositionGroup F V,
          let Dσ := MulSemiringAction.toRingAut (decompositionGroup F V) V σ
          ∃ (t : C.valuationSubring ≃+* C.valuationSubring) (τ : E ≃+* E) (α : Z ≃+* Z),
            t.toRingHom.comp i = i ∧
            τ.toRingHom.comp C.valuation.valuationSubring.subtype =
              C.valuation.valuationSubring.subtype.comp t.toRingHom ∧
            τ.toRingHom.comp b = b ∧
            r.trans (ResidueField.mapEquiv Dσ) = (ResidueField.mapEquiv t).trans r ∧
            α.toRingHom.comp (algebraMap E Z) = (algebraMap E Z).comp τ.toRingHom ∧
            α.toRingHom.comp g = g.comp σ.val.toRingHom := by
  obtain ⟨B, hB, hBK, hSep, W, C, i, hi, b₀, r, eI, hbI, hri, hBase, heI, hActions⟩ :=
    exists_fixed_completedValuationRingComparison A F K V hResidue
  let : Field B := hB
  let : Algebra B K := hBK
  let : IsSepClosure B K := hSep
  let : IsLocalHom i := hi
  let E := W.valuation.Completion
  let b := (algebraMap B E).comp b₀
  let : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective A F)
  let : CharZero E := charZero_of_injective_ringHom b.injective
  let Z := AlgebraicClosure E
  let g : K →ₐ[B] Z := IsAlgClosed.lift
  let : IsSepClosure E Z := ⟨inferInstance, inferInstance⟩
  let : Module.IsTorsionFree E Z := DivisionSemiring.to_moduleIsTorsionFree
  let e := W.separableClosureAutContinuousEquiv g
  have hField : (algebraMap E Z).comp b = g.toRingHom.comp (algebraMap F K) := by
    apply RingHom.ext
    intro z
    change algebraMap E Z (algebraMap B E (b₀ z)) = g (algebraMap F K z)
    rw [← IsScalarTower.algebraMap_apply B E Z, ← g.commutes]
    exact congrArg g (RingHom.congr_fun hBase z)
  refine ⟨E, inferInstance, C, i, hi, b, r, hbI, hri,
    Z, inferInstance, inferInstance, inferInstance, g.toRingHom, eI.trans e.toMulEquiv, hField,
    fun a z => (W.separableClosureAutContinuousEquiv_apply g (eI a) z).trans
      (congrArg g (heI a z)), ?_⟩
  intro σ Dσ
  obtain ⟨t, τ, ρ, ht, hτ, hbτ, hrσ, hτB, hσB⟩ := hActions σ
  obtain ⟨α, hα, hσ⟩ :=
    W.exists_completionClosure_ringEquiv_of_compatible g ρ σ.val.toRingEquiv τ
      (RingHom.congr_fun hσB) (RingHom.congr_fun hτB)
  exact ⟨t, τ, α, ht, hτ, hbτ, hrσ, RingHom.ext hα, RingHom.ext hσ⟩

end AnabelianGeometry.WeightFiltration
