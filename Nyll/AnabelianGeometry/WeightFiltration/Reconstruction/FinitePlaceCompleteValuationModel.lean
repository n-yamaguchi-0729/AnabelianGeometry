/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FinitePlaceStrictStalkCompletion
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FinitePlaceOriginalResidueFrobenius
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimeValuationFrobenius
public import Nyll.EtaleFundamentalGroups.StrictHenselian.EquivariantCommonField
public import Nyll.ValuedFieldTheory.Valuation.Completion.CompletedDVRResidueAction
public import Nyll.ValuedFieldTheory.Valuation.Completion.DiscreteValuedCompletion
public import Nyll.ValuedFieldTheory.Valuation.Completion.HenselianSeparableClosureTopology
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkInertiaFraction
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.ChevalleyExtension
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.SepClosedResidueInertia
public import Mathlib.FieldTheory.Finite.Basic
public import StacksFrontier.RingTheory.Valuation.StrictlyHenselian

/-! # Complete valuation models with the original coefficient action -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open ValuationTheory ValuationTheory.DiscreteValuationField IsLocalRing NumberField IsDedekindDomain
open ClassFieldTower.Martinet.Shafarevich
open RamificationTheory.HilbertRamification.ValuationSubring
open EtaleFundamentalGroups.StrictHenselian
open scoped NumberField

namespace AnabelianGeometry.WeightFiltration

/-- The residue isomorphism of the completion respects both the original
coefficients and the action on the geometric residue. -/
private theorem compareResidueActions
    {A D R V : Type} [CommRing A] [CommRing D] [CommRing R] [CommRing V]
    [IsLocalRing A] [IsLocalRing D] [IsLocalRing R] [IsLocalRing V]
    (φ : A →+* D) [IsLocalHom φ] (i : D →+* R) [IsLocalHom i]
    (h : A →+* V) [IsLocalHom h]
    (T : D ≃+* D) (t : R ≃+* R) (d : ResidueField V ≃+* ResidueField V)
    (e₀ : ResidueField D ≃+* ResidueField R) (e₁ : ResidueField D ≃+* ResidueField V)
    (h₀ : e₀.toRingHom = ResidueField.map i)
    (h₁ : ∀ a, e₁ (residue D (φ a)) = residue V (h a))
    (hT : t.toRingHom.comp i = i.comp T.toRingHom)
    (hE : ∀ z, e₁ (residue D (T z)) = d (e₁ (residue D z))) :
    let r := e₀.symm.trans e₁
    r.toRingHom.comp (ResidueField.map (i.comp φ)) = ResidueField.map h ∧
      r.trans d = (ResidueField.mapEquiv t).trans r := by
  intro r
  have he₀ (x : D) : e₀ (residue D x) = residue R (i x) :=
    (RingHom.congr_fun h₀ (residue D x)).trans (ResidueField.map_residue i x)
  have hr (x : D) : r (residue R (i x)) = e₁ (residue D x) :=
    (congrArg r (he₀ x).symm).trans (congrArg e₁ (e₀.symm_apply_apply _))
  constructor
  · apply RingHom.ext
    intro x
    obtain ⟨z, rfl⟩ := residue_surjective x
    change r (ResidueField.map (i.comp φ) (residue A z)) = ResidueField.map h (residue A z)
    exact (congrArg r (ResidueField.map_residue (i.comp φ) z)).trans
      ((hr (φ z)).trans ((h₁ z).trans (ResidueField.map_residue h z).symm))
  · ext y
    obtain ⟨x, rfl⟩ := e₀.surjective y
    obtain ⟨z, rfl⟩ := residue_surjective (R := D) x
    let u := ResidueField.mapEquiv t
    have hu : u (residue R (i z)) = residue R (i (T z)) := by
      let _ : IsLocalHom t.toRingHom :=
        isLocalHom_of_leftInverse t.symm.toRingHom t.symm_apply_apply
      exact (ResidueField.map_residue t.toRingHom (i z)).trans
        (congrArg (residue R) (RingHom.congr_fun hT z))
    calc
      _ = d (r (residue R (i z))) := congrArg (d ∘ r) (he₀ z)
      _ = d (e₁ (residue D z)) := congrArg d (hr z)
      _ = e₁ (residue D (T z)) := (hE z).symm
      _ = r (residue R (i (T z))) := (hr (T z)).symm
      _ = r (u (residue R (i z))) := congrArg r hu.symm
      _ = _ := congrArg (r ∘ u) (he₀ z).symm

private theorem exists_completedActions
    {K L Ω I : Type} [Field K] [Field L] [Field Ω] [IsAlgClosed Ω]
    [Algebra K L] [IsSepClosure K L] [IsSepClosed L] [Group I] (W : HenselianDVF K)
    (f : W.valuation.Completion →+* Ω) (g : L →+* Ω)
    (τ : W.valuation.Completion ≃+* W.valuation.Completion)
    (σ : L ≃+* L) (a : Ω ≃+* Ω)
    (hg : f.comp (algebraMap K W.valuation.Completion) = g.comp (algebraMap K L))
    (hτ : a.toRingHom.comp f = f.comp τ.toRingHom)
    (hσ : a.toRingHom.comp g = g.comp σ.toRingHom)
    (eI : I ≃* (L ≃ₐ[K] L)) :
    let E := W.valuation.Completion
    let _ : Field E := inferInstance
    ∀ [CharZero E],
      ∃ (Z : Type) (_ : Field Z) (_ : Algebra E Z) (_ : IsAlgClosed Z)
        (_ : Algebra.IsAlgebraic E Z) (g' : L →+* Z) (a' : Z ≃+* Z),
        (algebraMap E Z).comp (algebraMap K E) = g'.comp (algebraMap K L) ∧
        a'.toRingHom.comp (algebraMap E Z) = (algebraMap E Z).comp τ.toRingHom ∧
        a'.toRingHom.comp g' = g'.comp σ.toRingHom ∧
        ∃ e : I ≃* (Z ≃ₐ[E] Z), ∀ s z, e s (g' z) = g' (eI s z) := by
  intro E hField hChar
  let _ : Algebra.IsAlgebraic K L := inferInstance
  obtain ⟨g', a', hh, hlocal, hglobal⟩ :=
    exists_equivariantAlgebraicClosureComparison (algebraMap K E) f g τ σ a hg hτ hσ
  let _ : Algebra E Ω := f.toAlgebra
  let Z := algebraicClosure E Ω
  let _ : Module.IsTorsionFree E Z := DivisionSemiring.to_moduleIsTorsionFree
  let hZ : IsAlgClosure E Z := algebraicClosure.isAlgClosure E Ω
  let _ : IsAlgClosed Z := hZ.isAlgClosed
  let _ : Algebra.IsAlgebraic E Z := hZ.isAlgebraic
  let _ : Algebra K Z := ((algebraMap E Z).comp (algebraMap K E)).toAlgebra
  let _ : IsScalarTower K E Z := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let gZ : L →ₐ[K] Z := { g' with commutes' := fun x => (RingHom.congr_fun hh x).symm }
  let _ : IsSepClosure E Z := ⟨inferInstance, inferInstance⟩
  let e := W.separableClosureAutContinuousEquiv gZ
  refine ⟨Z, inferInstance, inferInstance, hZ.isAlgClosed, hZ.isAlgebraic, g', a',
    hh, hlocal, hglobal, eI.trans e.toMulEquiv, fun s z => ?_⟩
  exact W.separableClosureAutContinuousEquiv_apply gZ (eI s) z

/-- The original valuation ring at a degree-one place maps to a complete DVR
with algebraically closed residue. The coefficient action on the completion
and the action on the original algebraic closure agree in a common field,
and the induced action on the residue is the original residue label.
On the same local algebraic closure the original inertia acts over the
completed generic field with its original action on the global coefficients. -/
theorem exists_finitePlace_completeValuationComparison
    (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) [Fact p.Prime]
    (hprime : Nonempty (ResidueField (v.valuation F).valuationSubring ≃+* ZMod p))
    (σ : finitePlaceAbsoluteDecompositionGroup F v) :
    let A := (v.valuation F).valuationSubring
    let V := finitePlaceAbsoluteValuationSubring F v
    let _ : IsLocalHom (finitePlaceValuationRingToAbsolute F v) :=
      finitePlaceValuationRingToAbsolute_isLocalHom F v
    ∃ (E : Type) (_ : Field E) (C : CompleteDVF.{0, 0} E)
      (i : A →+* C.valuationSubring) (_ : IsLocalHom i) (b : F →+* E)
      (t : C.valuationSubring ≃+* C.valuationSubring) (τ : E ≃+* E)
      (r : ResidueField C.valuationSubring ≃+* ResidueField V),
      (C.valuation.valuationSubring.subtype).comp i = b.comp A.subtype ∧
      t.toRingHom.comp i = i ∧
      τ.toRingHom.comp C.valuation.valuationSubring.subtype =
        C.valuation.valuationSubring.subtype.comp t.toRingHom ∧
      r.toRingHom.comp (ResidueField.map i) = ResidueField.map (R := A) (S := V)
        (finitePlaceValuationRingToAbsolute F v) ∧
      r.trans (finitePlaceOriginalResidueHom F v σ).toRingEquiv =
        (ResidueField.mapEquiv t).trans r ∧
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra E Ω) (_ : IsAlgClosure E Ω)
        (g : AlgebraicClosure F →+* Ω) (a : Ω ≃+* Ω),
        (algebraMap E Ω).comp b = g.comp (algebraMap F (AlgebraicClosure F)) ∧
        a.toRingHom.comp (algebraMap E Ω) = (algebraMap E Ω).comp τ.toRingHom ∧
        a.toRingHom.comp g = g.comp σ.val.toRingHom ∧
        ∃ e : finitePlaceAbsoluteInertiaSubgroup F v ≃* (Ω ≃ₐ[E] Ω),
          ∀ (s : finitePlaceAbsoluteInertiaSubgroup F v) (z : AlgebraicClosure F),
            e s (g z) = g (s.val.val z) := by
  intro A V hlocal
  let L := AlgebraicClosure F
  let h := finitePlaceValuationRingToAbsolute F v
  let _ : IsLocalHom h := finitePlaceValuationRingToAbsolute_isLocalHom F v
  let _ : HenselianLocalRing V :=
    (strictlyHenselianLocalRing_of_isIntegrallyClosed (↥V)
      (AlgebraicClosure F)).toHenselianLocalRing
  let _ : IsAlgClosed (ResidueField V) :=
    IsLocalRing.isAlgClosed_residueField_of_isIntegrallyClosed (↥V) (AlgebraicClosure F)
  let δ := (residue V).comp h
  let s := Spec.map (CommRingCat.ofHom δ)
  let D := geometricStalk s
  let φ := geometricStalkStructureMap δ
  let j := (algebraMap V L).comp (geometricStalkToHenselian h)
  let _ : IsLocalHom δ := RingHom.isLocalHom_comp _ _
  let _ : IsDiscreteValuationRing D := geometricStalk_isDiscreteValuationRing δ
  obtain ⟨hj, T, hT, hTres, hΩ⟩ :=
    exists_finitePlace_equivariantStrictStalkCompletion F v σ
  let K := FractionRing D
  let W := henselianDVFOfFractionRing D K
  let E := W.valuation.Completion
  let C : CompleteDVF.{0, 0} E :=
    { ValueGroup := W.ValueGroup
      valuation := Valued.v
      instCompleteDiscrete := Valuation.completion_isCompleteDiscrete W.valuation }
  let Dρ : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv T
  let hρ := dvr_fractionRingEquiv_isEquiv D K T
  let τ := W.toDVF.completionRingEquiv W.toDVF Dρ hρ
  let t := W.toDVF.completionValuationSubringEquiv Dρ hρ
  obtain ⟨i₀, hi₀, e₀, hFrac, hInt, hb, _⟩ :=
    exists_valuationCompletion_localRing_residue_action D K T
  let _ : IsLocalHom φ := geometricStalkStructureMap_isLocalHom δ
  let i := i₀.comp φ
  let _ : IsLocalHom i := RingHom.isLocalHom_comp _ _
  have hφj : j.comp φ = (algebraMap F L).comp A.subtype := by
    rw [RingHom.comp_assoc, geometricStalkToHenselian_comp_structure]
    rfl
  have hφ : Function.Injective φ := by
    intro a b he
    have hInj : Function.Injective (j.comp φ) :=
      hφj.symm ▸ (algebraMap F L).injective.comp A.subtype_injective
    exact hInj (congrArg j he)
  let hAE := (algebraMap K E).comp ((algebraMap D K).comp φ)
  have hAEinj : Function.Injective hAE :=
    (algebraMap K E).injective.comp ((IsFractionRing.injective D K).comp hφ)
  let b : F →+* E := IsFractionRing.lift hAEinj
  let e₁ := RingEquiv.ofBijective (geometricStalkResidueEmbedding s)
    (finitePlaceStrictStalk_residueEmbedding_bijective F v p hprime)
  let r := e₀.symm.trans e₁
  have hEval (z : D) : e₁ (residue D z) = geometricStalkEvaluation s z :=
    IsLocalRing.ResidueField.lift_residue_apply _ _
  have h₁ (z : A) : e₁ (residue D (φ z)) = residue V (h z) :=
    (hEval (φ z)).trans (geometricStalkStructureMap_evaluation_apply δ z)
  let d := (finitePlaceOriginalResidueHom F v σ).toRingEquiv
  have hE (z : D) : e₁ (residue D (T z)) = d (e₁ (residue D z)) :=
    (hEval (T z)).trans ((hTres z).trans
      (congrArg (fun e : ResidueField V ≃+* ResidueField V => e (geometricStalkEvaluation s z))
        (finitePlaceOriginalResidueHom_toRingEquiv F v σ).symm |>.trans
          (congrArg d (hEval z).symm)))
  obtain ⟨hri, hr⟩ := compareResidueActions φ i₀ h T t d e₀ e₁ hb h₁ hInt hE
  have hτ : τ.toRingHom.comp C.valuation.valuationSubring.subtype =
      C.valuation.valuationSubring.subtype.comp t.toRingHom := by
    apply RingHom.ext
    intro x
    exact (DVF.completionValuationSubringEquiv_coe W.toDVF Dρ hρ x).symm
  have ht : t.toRingHom.comp i = i := by
    apply RingHom.ext
    intro z
    change t (i₀ (φ z)) = i₀ (φ z)
    exact (RingHom.congr_fun hInt (φ z)).trans (congrArg i₀ (hT z))
  have hb (z : A) : b (z : F) = hAE z :=
    IsFractionRing.lift_algebraMap (A := A) (K := F) hAEinj z
  have hbI : C.valuation.valuationSubring.subtype.comp i = b.comp A.subtype := by
    apply RingHom.ext
    intro z
    exact (RingHom.congr_fun hFrac (φ z)).trans (hb z).symm
  refine ⟨E, inferInstance, C, i, inferInstance, b, t, τ, r, hbI, ht, hτ, hri, hr, ?_⟩
  obtain ⟨Ω, hField, hAlg, f, g, a, hco, ha, hg⟩ := hΩ
  let _ : IsDiscreteValuationRing A := by
    change IsDiscreteValuationRing ↥(v.valuation F).valuationSubring
    rw [← v.valuationSubringAtPrime_eq_valuationSubring]
    exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      (𝓞 F) v.ne_bot (v.valuationSubringAtPrime F)
  let _ : Algebra A V := h.toAlgebra
  let tower : IsScalarTower A V L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hj', hSep, eI, heI⟩ :=
    @exists_geometricStalk_inertiaFractionEquiv A F L _ _ _ _ _ _ _ _ _ _ _ V _ _ tower _ _
  let jK : K →+* L := IsFractionRing.lift hj
  let _ : Algebra K L := jK.toAlgebra
  let _ : IsSepClosure K L := hSep
  let D₀ := finitePlaceAbsoluteDecompositionValuationEquiv F v
  let I := finitePlaceAbsoluteInertiaSubgroup F v
  let I₀ := V.inertiaSubgroup F
  let l : I →* I₀ :=
    { toFun := fun u => ⟨D₀ u.val, u.property⟩
      map_one' := Subtype.ext D₀.map_one
      map_mul' := fun x y => Subtype.ext (D₀.map_mul x.val y.val) }
  have hl : Function.Bijective l := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      exact D₀.injective (congrArg Subtype.val hxy)
    · intro x
      obtain ⟨y, hy⟩ := D₀.surjective x.val
      refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
      change D₀ y ∈ I₀
      rw [hy]
      exact x.property
  let eOrig := (MulEquiv.ofBijective l hl).trans eI
  let _ : CharZero E := charZero_of_injective_ringHom b.injective
  obtain ⟨Z, hFieldZ, hAlgEZ, hAlgClosedZ, hAlgebraicZ, g', a', hh, hlocal, hglobal, e, he⟩ :=
    exists_completedActions W f g τ σ.val.toRingEquiv a hco ha hg eOrig
  have hbase : (algebraMap E Z).comp b = g'.comp (algebraMap F L) := by
    apply IsFractionRing.ringHom_ext (A := A)
    intro z
    change algebraMap E Z (b (z : F)) = g' (algebraMap F L (z : F))
    have h₀ : algebraMap E Z (b (z : F)) =
        algebraMap E Z (algebraMap K E (algebraMap D K (φ z))) :=
      congrArg (algebraMap E Z) (hb z)
    have h₁ : algebraMap E Z (algebraMap K E (algebraMap D K (φ z))) =
        g' (jK (algebraMap D K (φ z))) :=
      RingHom.congr_fun hh (algebraMap D K (φ z))
    have h₂ : jK (algebraMap D K (φ z)) = j (φ z) :=
      IsFractionRing.lift_algebraMap (K := K) hj (φ z)
    exact h₀.trans (h₁.trans (congrArg g' (h₂.trans (RingHom.congr_fun hφj z))))
  refine ⟨Z, hFieldZ, hAlgEZ, ⟨hAlgClosedZ, hAlgebraicZ⟩,
    g', a', hbase, hlocal, hglobal, e, fun s z => ?_⟩
  exact (he s z).trans (congrArg g' (heI (l s) z))
/-- The compatible automorphisms of the completed valuation ring and its
geometric generic and residue fields give the actual coefficient squares
of the two fibres over the original valuation ring. -/
theorem completedDVR_fibreCoefficientSquares
    {A R E L : Type} [CommRing A] [CommRing R] [IsLocalRing R] [Field E] [Field L] [Algebra E L]
    (i : A →+* R) (j : R →+* E)
    (t : R ≃+* R) (τ : E ≃+* E) (a : L ≃+* L)
    (hi : t.toRingHom.comp i = i)
    (ht : τ.toRingHom.comp j = j.comp t.toRingHom)
    (hτ : a.toRingHom.comp (algebraMap E L) = (algebraMap E L).comp τ.toRingHom) :
    let b := Spec.map (CommRingCat.ofHom i)
    let g := Spec.map (CommRingCat.ofHom ((algebraMap E L).comp j))
    let s := Spec.map (CommRingCat.ofHom (residue R))
    let T := Scheme.Spec.mapIso t.toCommRingCatIso.op
    let Tη := Scheme.Spec.mapIso a.toCommRingCatIso.op
    let Tₛ := Scheme.Spec.mapIso (ResidueField.mapEquiv t).toCommRingCatIso.op
    T.hom ≫ b = b ∧ Tη.hom ≫ g = g ≫ T.hom ∧ Tₛ.hom ≫ s = s ≫ T.hom := by
  intro b g s T Tη Tₛ
  have hgen : a.toRingHom.comp ((algebraMap E L).comp j) =
      ((algebraMap E L).comp j).comp t.toRingHom := by
    rw [← RingHom.comp_assoc, hτ, RingHom.comp_assoc, ht, ← RingHom.comp_assoc]
  have hclosed : (ResidueField.mapEquiv t).toRingHom.comp (residue R) =
      (residue R).comp t.toRingHom := by
    apply RingHom.ext
    intro x
    change ResidueField.mapEquiv t (residue R x) = residue R (t x)
    rw [ResidueField.mapEquiv_apply, ResidueField.map_residue]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · change Spec.map (CommRingCat.ofHom t.toRingHom) ≫ Spec.map (CommRingCat.ofHom i) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hi]
  · change Spec.map (CommRingCat.ofHom a.toRingHom) ≫
      Spec.map (CommRingCat.ofHom ((algebraMap E L).comp j)) =
      Spec.map (CommRingCat.ofHom ((algebraMap E L).comp j)) ≫
        Spec.map (CommRingCat.ofHom t.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hgen]
  · change Spec.map (CommRingCat.ofHom (ResidueField.mapEquiv t).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (residue R)) =
      Spec.map (CommRingCat.ofHom (residue R)) ≫ Spec.map (CommRingCat.ofHom t.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      hclosed]

/-- The extension valuation over the strict complete ring has a local
coefficient map, and its inertia maps onto the local absolute Galois group. -/
theorem exists_extensionValuation_inertia_surjective
    {E L Γ : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation E Γ)
    [HenselianRing v.valuationSubring (IsLocalRing.maximalIdeal v.valuationSubring)]
    [IsSepClosed (IsLocalRing.ResidueField v.valuationSubring)] :
    ∃ (V : ValuationSubring L) (j : v.valuationSubring →+* V),
      IsLocalHom j ∧ V.subtype.comp j = algebraMap v.valuationSubring L ∧
      Function.Surjective ((V.decompositionSubgroup E).subtype.comp
        (V.inertiaSubgroup E).subtype) := by
  obtain ⟨V, hV, hlocal, _, hExt⟩ :=
    Valuation.exists_extension_valuationSubring_with_hasExtension (L := L) v
  let j := (algebraMap v.valuationSubring L).codRestrict V.toSubring hV
  let _ : v.HasExtension V.valuation := hExt
  refine ⟨V, j, hlocal, rfl, ?_⟩
  intro σ
  have hσ : ∃ a : inertiaGroup E V.valuation.valuationSubring,
      ((a : decompositionGroup E V.valuation.valuationSubring) : L ≃ₐ[E] L) = σ :=
    ⟨henselianGalToInertia v V.valuation σ, rfl⟩
  rw [ValuationSubring.valuationSubring_valuation] at hσ
  exact hσ

/-- The residue of the complete valuation ring has the original finite scalar
field, and the actual induced automorphism is the Frobenius of that field. -/
private theorem exists_completedDVR_residueFrobenius
    {A R V k : Type} [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R]
    [CommRing V] [IsLocalRing V] [Field k] [Fintype k]
    [Algebra k (ResidueField V)] [Algebra.IsAlgebraic k (ResidueField V)]
    [IsAlgClosed (ResidueField V)]
    (i : A →+* R) [IsLocalHom i] (j : A →+* V) [IsLocalHom j]
    (e : ResidueField A ≃+* k) (r : ResidueField R ≃+* ResidueField V)
    (t : R ≃+* R)
    (hb : (algebraMap k (ResidueField V)).comp e.toRingHom = ResidueField.map j)
    (hr : r.toRingHom.comp (ResidueField.map i) = ResidueField.map j)
    (hf : r.trans (FiniteField.frobeniusAlgEquivOfAlgebraic k (ResidueField V)).toRingEquiv =
      (ResidueField.mapEquiv t).trans r) :
    ∃ (_ : Algebra k (ResidueField R)) (_ : IsAlgClosed (ResidueField R))
      (_ : Algebra.IsAlgebraic k (ResidueField R)) (_ : IsSepClosure k (ResidueField R)),
      (algebraMap k (ResidueField R)).comp e.toRingHom = ResidueField.map i ∧
      (FiniteField.frobeniusAlgEquivOfAlgebraic k (ResidueField R)).toRingEquiv =
        ResidueField.mapEquiv t := by
  let a := r.symm.toRingHom.comp (algebraMap k (ResidueField V))
  let _ : Algebra k (ResidueField R) := a.toAlgebra
  let E : ResidueField R ≃ₐ[k] ResidueField V :=
    AlgEquiv.ofCommutes r (fun x => r.apply_symm_apply (algebraMap k (ResidueField V) x))
  let _ : IsAlgClosed (ResidueField R) :=
    IsAlgClosed.of_ringEquiv (ResidueField V) (ResidueField R) r.symm
  let _ : Algebra.IsAlgebraic k (ResidueField R) := E.symm.isAlgebraic
  let _ : IsSepClosure k (ResidueField R) := ⟨inferInstance, inferInstance⟩
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · apply RingHom.ext
    intro x
    apply r.injective
    change r (r.symm (algebraMap k (ResidueField V) (e x))) = r (ResidueField.map i x)
    rw [r.apply_symm_apply]
    exact (RingHom.congr_fun hb x).trans (RingHom.congr_fun hr x).symm
  · apply RingEquiv.ext
    intro z
    apply r.injective
    change r (z ^ Fintype.card k) = r (ResidueField.mapEquiv t z)
    rw [map_pow]
    exact congrArg (fun f : ResidueField R ≃+* ResidueField V => f z) hf

/-- Choose a lift of the arithmetic Frobenius on the original residue field
and construct the complete valuation model with the same coefficient action.
The completion and its residue preserve the original fraction and residue maps. -/
theorem exists_finitePlace_completedFrobeniusComparison
    (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) [Fact p.Prime]
    (hprime : Nonempty (ResidueField (v.valuation F).valuationSubring ≃+* ZMod p)) :
    let A := (v.valuation F).valuationSubring
    let V := finitePlaceAbsoluteValuationSubring F v
    let _ : IsLocalHom (finitePlaceValuationRingToAbsolute F v) :=
      finitePlaceValuationRingToAbsolute_isLocalHom F v
    let k := decompositionResidueField F V
    ∃ (_ : Fintype k) (σ : finitePlaceAbsoluteDecompositionGroup F v)
      (E : Type) (_ : Field E) (C : CompleteDVF.{0, 0} E)
      (i : A →+* C.valuationSubring) (_ : IsLocalHom i) (b : F →+* E)
      (t : C.valuationSubring ≃+* C.valuationSubring) (τ : E ≃+* E)
      (r : ResidueField C.valuationSubring ≃+* ResidueField V),
      Nat.card k = p ∧
      (∀ z : ResidueField V, finitePlaceOriginalResidueHom F v σ z = z ^ p) ∧
      τ.toRingHom.comp b = b ∧
      (C.valuation.valuationSubring.subtype).comp i = b.comp A.subtype ∧
      t.toRingHom.comp i = i ∧
      τ.toRingHom.comp C.valuation.valuationSubring.subtype =
        C.valuation.valuationSubring.subtype.comp t.toRingHom ∧
      r.toRingHom.comp (ResidueField.map i) = ResidueField.map (R := A) (S := V)
        (finitePlaceValuationRingToAbsolute F v) ∧
      r.trans (finitePlaceOriginalResidueHom F v σ).toRingEquiv =
        (ResidueField.mapEquiv t).trans r ∧
      ∃ (_ : Algebra k (ResidueField C.valuationSubring))
        (_ : IsAlgClosed (ResidueField C.valuationSubring))
        (_ : Algebra.IsAlgebraic k (ResidueField C.valuationSubring))
        (_ : IsSepClosure k (ResidueField C.valuationSubring)),
        (algebraMap k (ResidueField C.valuationSubring)).comp
          (finitePlaceBaseResidueEquivDecompositionResidue F v).toRingHom = ResidueField.map i ∧
        (FiniteField.frobeniusAlgEquivOfAlgebraic k (ResidueField C.valuationSubring)).toRingEquiv =
          ResidueField.mapEquiv t ∧
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra E Ω) (_ : IsAlgClosure E Ω)
        (g : AlgebraicClosure F →+* Ω) (a : Ω ≃+* Ω),
        (algebraMap E Ω).comp b = g.comp (algebraMap F (AlgebraicClosure F)) ∧
        a.toRingHom.comp (algebraMap E Ω) = (algebraMap E Ω).comp τ.toRingHom ∧
        a.toRingHom.comp g = g.comp σ.val.toRingHom ∧
        ∃ e : finitePlaceAbsoluteInertiaSubgroup F v ≃* (Ω ≃ₐ[E] Ω),
          ∀ (s : finitePlaceAbsoluteInertiaSubgroup F v) (z : AlgebraicClosure F),
            e s (g z) = g (s.val.val z) := by
  intro A V hlocal k
  obtain ⟨e⟩ := hprime
  let d := (finitePlaceBaseResidueEquivDecompositionResidue F v).symm.trans e
  let _ : Finite k := Finite.of_injective d d.injective
  let _ : Fintype k := Fintype.ofFinite k
  let _ : IsAlgClosed (ResidueField V) :=
    IsLocalRing.isAlgClosed_residueField_of_isIntegrallyClosed (↥V) (AlgebraicClosure F)
  let _ : Algebra.IsAlgebraic k (ResidueField V) :=
    (decompositionResidueExtension_normal (K := F) V).toIsAlgebraic
  have hsurj : Function.Surjective (finitePlaceOriginalResidueHom F v) :=
    (decompositionGroupResidueAction_surjective F V).comp
      (finitePlaceAbsoluteDecompositionValuationEquiv F v).surjective
  obtain ⟨σ, hσ⟩ := hsurj (FiniteField.frobeniusAlgEquivOfAlgebraic k (ResidueField V))
  obtain ⟨E, hE, C, i, hi, b, t, τ, r, hb, ht, hτ, hr, hres, hΩ⟩ :=
    exists_finitePlace_completeValuationComparison F v p ⟨e⟩ σ
  let _ : IsLocalHom i := hi
  have hcard : Nat.card k = p := (Nat.card_congr d.toEquiv).trans (Nat.card_zmod p)
  have hσp (z : ResidueField V) : finitePlaceOriginalResidueHom F v σ z = z ^ p := by
    rw [hσ]
    change z ^ Fintype.card k = z ^ p
    exact congrArg (z ^ ·) (Nat.card_eq_fintype_card.symm.trans hcard)
  have hbτ : τ.toRingHom.comp b = b := by
    apply IsFractionRing.ringHom_ext (A := A)
    intro x
    change τ (b (x : F)) = b (x : F)
    have hx : C.valuation.valuationSubring.subtype (i x) = b (x : F) :=
      RingHom.congr_fun hb x
    rw [← hx]
    exact (RingHom.congr_fun hτ (i x)).trans
      (congrArg C.valuation.valuationSubring.subtype (RingHom.congr_fun ht x))
  have hf : r.trans (FiniteField.frobeniusAlgEquivOfAlgebraic k (ResidueField V)).toRingEquiv =
      (ResidueField.mapEquiv t).trans r := by
    rw [← hσ]
    exact hres
  obtain ⟨hk, hclosed, halg, hsep, hmap, hfrob⟩ := exists_completedDVR_residueFrobenius
    i (finitePlaceValuationRingToAbsolute F v) (finitePlaceBaseResidueEquivDecompositionResidue F v)
    r t (finitePlaceResidueDecomposition_baseMap F v p ⟨e⟩) hr hf
  exact ⟨inferInstance, σ, E, hE, C, i, hi, b, t, τ, r, hcard, hσp, hbτ, hb, ht, hτ, hr, hres,
    hk, hclosed, halg, hsep, hmap, hfrob, hΩ⟩

/-- Complete the actual geometric stalk at a chosen discrete valuation.
The fraction-field and residue actions keep the original closure and inertia
representatives. -/
theorem exists_primeValuation_completeValuationComparison
    {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    [IsAlgClosed K] [Algebra.IsAlgebraic F K]
    (v : Valuation F (WithZero (Multiplicative ℤ))) [v.IsRankOneDiscrete]
    (V : ValuationSubring K) (h : v.valuationSubring →+* V) [IsLocalHom h]
    (hBase : V.subtype.comp h = (algebraMap F K).comp v.valuationSubring.subtype)
    [Algebra (ResidueField v.valuationSubring) (ResidueField V)]
    [Algebra.IsSeparable (ResidueField v.valuationSubring) (ResidueField V)]
    (hResidue : algebraMap (ResidueField v.valuationSubring) (ResidueField V) = ResidueField.map h)
    (σ : decompositionGroup F V) :
    let A := v.valuationSubring
    let D := MulSemiringAction.toRingAut (decompositionGroup F V) V σ
    ∃ (E : Type) (_ : Field E) (C : CompleteDVF.{0, 0} E)
      (i : A →+* C.valuationSubring) (_ : IsLocalHom i) (b : F →+* E)
      (t : C.valuationSubring ≃+* C.valuationSubring) (τ : E ≃+* E)
      (r : ResidueField C.valuationSubring ≃+* ResidueField V),
      (C.valuation.valuationSubring.subtype).comp i = b.comp A.subtype ∧
      t.toRingHom.comp i = i ∧
      τ.toRingHom.comp C.valuation.valuationSubring.subtype =
        C.valuation.valuationSubring.subtype.comp t.toRingHom ∧
      r.toRingHom.comp (ResidueField.map i) = ResidueField.map (R := A) (S := V)
        h ∧
      r.trans (ResidueField.mapEquiv D) =
        (ResidueField.mapEquiv t).trans r ∧
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra E Ω) (_ : IsAlgClosure E Ω)
        (g : K →+* Ω) (a : Ω ≃+* Ω),
        (algebraMap E Ω).comp b = g.comp (algebraMap F K) ∧
        a.toRingHom.comp (algebraMap E Ω) = (algebraMap E Ω).comp τ.toRingHom ∧
        a.toRingHom.comp g = g.comp σ.val.toRingHom ∧
        ∃ e : V.inertiaSubgroup F ≃* (Ω ≃ₐ[E] Ω),
          ∀ (s : V.inertiaSubgroup F) (z : K),
            e s (g z) = g (s.val.val z) := by
  intro A D
  let _ : HenselianLocalRing V :=
    (strictlyHenselianLocalRing_of_isIntegrallyClosed (↥V) K).toHenselianLocalRing
  let _ : IsAlgClosed (ResidueField V) :=
    IsLocalRing.isAlgClosed_residueField_of_isIntegrallyClosed (↥V) K
  let δ := (residue V).comp h
  let s := Spec.map (CommRingCat.ofHom δ)
  let T₀ := geometricStalk s
  let φ := geometricStalkStructureMap δ
  let j := (algebraMap V K).comp (geometricStalkToHenselian h)
  let _ : IsLocalHom δ := RingHom.isLocalHom_comp _ _
  let _ : IsDiscreteValuationRing T₀ := geometricStalk_isDiscreteValuationRing δ
  let _ : Algebra A V := h.toAlgebra
  let _ : Algebra A K := ((algebraMap F K).comp A.subtype).toAlgebra
  let _ : IsScalarTower A V K := IsScalarTower.of_algebraMap_eq' hBase.symm
  let _ : IsScalarTower A F K := IsScalarTower.of_algebraMap_eq' rfl
  have hDBase : D.toRingHom.comp (algebraMap A V) = algebraMap A V := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    change σ.val (V.subtype (h x)) = V.subtype (h x)
    have hx := RingHom.congr_fun hBase x
    change V.subtype (h x) = algebraMap F K (x : F) at hx
    rw [hx]
    exact σ.val.commutes (x : F)
  have hσ : σ.val.toRingHom.comp (algebraMap V K) = (algebraMap V K).comp D.toRingHom := rfl
  obtain ⟨hj, T, hT, hTres, hΩ⟩ :=
    exists_strictStalk_valuationEquivariant_completionField A F K V D σ.val.toRingEquiv hDBase hσ
  let B := FractionRing T₀
  let W := henselianDVFOfFractionRing T₀ B
  let E := W.valuation.Completion
  let C : CompleteDVF.{0, 0} E :=
    { ValueGroup := W.ValueGroup
      valuation := Valued.v
      instCompleteDiscrete := Valuation.completion_isCompleteDiscrete W.valuation }
  let Dρ : B ≃+* B := IsFractionRing.ringEquivOfRingEquiv T
  let hρ := dvr_fractionRingEquiv_isEquiv T₀ B T
  let τ := W.toDVF.completionRingEquiv W.toDVF Dρ hρ
  let t := W.toDVF.completionValuationSubringEquiv Dρ hρ
  obtain ⟨i₀, hi₀, e₀, hFrac, hInt, hb, _⟩ :=
    exists_valuationCompletion_localRing_residue_action T₀ B T
  let _ : IsLocalHom φ := geometricStalkStructureMap_isLocalHom δ
  let i := i₀.comp φ
  let _ : IsLocalHom i := RingHom.isLocalHom_comp _ _
  have hφj : j.comp φ = (algebraMap F K).comp A.subtype := by
    rw [RingHom.comp_assoc, geometricStalkToHenselian_comp_structure]
    exact hBase
  have hφ : Function.Injective φ := by
    intro a b he
    have hInj : Function.Injective (j.comp φ) :=
      hφj.symm ▸ (algebraMap F K).injective.comp A.subtype_injective
    exact hInj (congrArg j he)
  let hAE := (algebraMap B E).comp ((algebraMap T₀ B).comp φ)
  have hAEinj : Function.Injective hAE :=
    (algebraMap B E).injective.comp ((IsFractionRing.injective T₀ B).comp hφ)
  let b : F →+* E := IsFractionRing.lift hAEinj
  have hδ : (algebraMap (ResidueField A) (ResidueField V)).comp (residue A) = δ := by
    rw [hResidue]
    apply RingHom.ext
    intro x
    exact ResidueField.map_residue h x
  let e₁ := RingEquiv.ofBijective (geometricStalkResidueEmbedding s) (by
    change Function.Bijective (geometricStalkResidueEmbedding (Spec.map (CommRingCat.ofHom δ)))
    rw [← hδ]
    exact geometricStalkResidueEmbedding_bijective A (ResidueField V))
  let r := e₀.symm.trans e₁
  have hEval (z : T₀) : e₁ (residue T₀ z) = geometricStalkEvaluation s z :=
    IsLocalRing.ResidueField.lift_residue_apply _ _
  have h₁ (z : A) : e₁ (residue T₀ (φ z)) = residue V (h z) :=
    (hEval (φ z)).trans (geometricStalkStructureMap_evaluation_apply δ z)
  let d := ResidueField.mapEquiv D
  have hE (z : T₀) : e₁ (residue T₀ (T z)) = d (e₁ (residue T₀ z)) :=
    (hEval (T z)).trans ((hTres z).trans (congrArg d (hEval z).symm))
  obtain ⟨hri, hr⟩ := compareResidueActions φ i₀ h T t d e₀ e₁ hb h₁ hInt hE
  have hτ : τ.toRingHom.comp C.valuation.valuationSubring.subtype =
      C.valuation.valuationSubring.subtype.comp t.toRingHom := by
    apply RingHom.ext
    intro x
    exact (DVF.completionValuationSubringEquiv_coe W.toDVF Dρ hρ x).symm
  have ht : t.toRingHom.comp i = i := by
    apply RingHom.ext
    intro z
    change t (i₀ (φ z)) = i₀ (φ z)
    exact (RingHom.congr_fun hInt (φ z)).trans (congrArg i₀ (hT z))
  have hb (z : A) : b (z : F) = hAE z :=
    IsFractionRing.lift_algebraMap (A := A) (K := F) hAEinj z
  have hbI : C.valuation.valuationSubring.subtype.comp i = b.comp A.subtype := by
    apply RingHom.ext
    intro z
    exact (RingHom.congr_fun hFrac (φ z)).trans (hb z).symm
  refine ⟨E, inferInstance, C, i, inferInstance, b, t, τ, r, hbI, ht, hτ, hri, hr, ?_⟩
  obtain ⟨Ω, hField, hAlg, f, g, a, hco, ha, hg⟩ := hΩ
  obtain ⟨hj', hSep, eI, heI⟩ := exists_geometricStalk_inertiaFractionEquiv A F K V
  let jK : B →+* K := IsFractionRing.lift hj
  let _ : Algebra B K := jK.toAlgebra
  let _ : IsSepClosure B K := hSep
  let _ : CharZero E := charZero_of_injective_ringHom b.injective
  obtain ⟨Z, hFieldZ, hAlgEZ, hAlgClosedZ, hAlgebraicZ, g', a', hh, hlocal, hglobal, e, he⟩ :=
    exists_completedActions W f g τ σ.val.toRingEquiv a hco ha hg eI
  have hbase : (algebraMap E Z).comp b = g'.comp (algebraMap F K) := by
    apply IsFractionRing.ringHom_ext (A := A)
    intro z
    change algebraMap E Z (b (z : F)) = g' (algebraMap F K (z : F))
    have h₀ : algebraMap E Z (b (z : F)) =
        algebraMap E Z (algebraMap B E (algebraMap T₀ B (φ z))) :=
      congrArg (algebraMap E Z) (hb z)
    have h₁ : algebraMap E Z (algebraMap B E (algebraMap T₀ B (φ z))) =
        g' (jK (algebraMap T₀ B (φ z))) :=
      RingHom.congr_fun hh (algebraMap T₀ B (φ z))
    have h₂ : jK (algebraMap T₀ B (φ z)) = j (φ z) :=
      IsFractionRing.lift_algebraMap (K := B) hj (φ z)
    exact h₀.trans (h₁.trans (congrArg g' (h₂.trans (RingHom.congr_fun hφj z))))
  refine ⟨Z, hFieldZ, hAlgEZ, ⟨hAlgClosedZ, hAlgebraicZ⟩,
    g', a', hbase, hlocal, hglobal, e, fun s z => ?_⟩
  exact (he s z).trans (congrArg g' (heI s z))

/-- Complete the original prime-residue valuation with its arithmetic
Frobenius action and its inertia group on the given algebraic closure. -/
theorem exists_primeValuation_completedFrobeniusComparison
    {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    [IsAlgClosed K] [Algebra.IsAlgebraic F K]
    (v : Valuation F (WithZero (Multiplicative ℤ))) [v.IsRankOneDiscrete]
    (p : ℕ) [Fact p.Prime] (e : ResidueField v.valuationSubring ≃+* ZMod p) :
    let A := v.valuationSubring
    let kₛ := ResidueField A
    ∃ (_ : Fintype kₛ) (_ : CharP kₛ p) (V : ValuationSubring K) (σ : decompositionGroup F V)
      (E : Type) (_ : Field E) (FC : CompleteDVF.{0, 0} E)
      (i : A →+* FC.valuationSubring) (_ : IsLocalHom i) (b : F →+* E)
      (t : FC.valuationSubring ≃+* FC.valuationSubring) (τ : E ≃+* E),
      let R := FC.valuationSubring
      let κ := ResidueField R
      (FC.valuation.valuationSubring.subtype).comp i = b.comp A.subtype ∧
      t.toRingHom.comp i = i ∧
      τ.toRingHom.comp FC.valuation.valuationSubring.subtype =
        FC.valuation.valuationSubring.subtype.comp t.toRingHom ∧
      ∃ (_ : Algebra kₛ κ) (_ : IsAlgClosed κ)
        (_ : Algebra.IsAlgebraic kₛ κ) (_ : IsSepClosure kₛ κ),
        algebraMap kₛ κ = ResidueField.map i ∧
        (FiniteField.frobeniusAlgEquivOfAlgebraic kₛ κ).toRingEquiv =
          ResidueField.mapEquiv t ∧
        ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra E Ω) (_ : IsAlgClosure E Ω)
          (g : K →+* Ω) (a : Ω ≃+* Ω),
          (algebraMap E Ω).comp b = g.comp (algebraMap F K) ∧
          a.toRingHom.comp (algebraMap E Ω) = (algebraMap E Ω).comp τ.toRingHom ∧
          a.toRingHom.comp g = g.comp σ.val.toRingHom ∧
          ∃ e : V.inertiaSubgroup F ≃* (Ω ≃ₐ[E] Ω),
            ∀ (s : V.inertiaSubgroup F) (z : K),
              e s (g z) = g (s.val.val z) := by
  intro A kₛ
  obtain ⟨V, h, hi, hFinite, hChar, hAlg, hClosed, hAlgebraic, σ, hBase, hRes, hFrob⟩ :=
    exists_primeValuation_originalFrobenius (K := K) v p e
  let _ : IsLocalHom h := hi
  let _ : Fintype kₛ := hFinite
  let _ : CharP kₛ p := hChar
  let _ : Algebra kₛ (ResidueField V) := hAlg
  let _ : IsAlgClosed (ResidueField V) := hClosed
  let _ : Algebra.IsAlgebraic kₛ (ResidueField V) := hAlgebraic
  obtain ⟨E, hE, FC, i, hi, b, t, τ, r, hb, ht, hτ, hr, ha, hΩ⟩ :=
    exists_primeValuation_completeValuationComparison v V h hBase hRes σ
  let _ : IsLocalHom i := hi
  have hf : r.trans (FiniteField.frobeniusAlgEquivOfAlgebraic kₛ (ResidueField V)).toRingEquiv =
      (ResidueField.mapEquiv t).trans r := by
    rw [← hFrob]
    exact ha
  obtain ⟨hk, hClosed, hAlgκ, hSepκ, hMap, hFrobκ⟩ := exists_completedDVR_residueFrobenius
    i h (RingEquiv.refl kₛ) r t ((RingHom.comp_id _).trans hRes) hr hf
  have hMap' : algebraMap kₛ (ResidueField FC.valuationSubring) = ResidueField.map i :=
    (RingHom.comp_id _).symm.trans hMap
  exact ⟨hFinite, hChar, V, σ, E, hE, FC, i, hi, b, t, τ, hb, ht, hτ,
    hk, hClosed, hAlgκ, hSepκ, hMap', hFrobκ, hΩ⟩

end AnabelianGeometry.WeightFiltration
