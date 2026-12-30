/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueComparison.ChosenPlaceComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedOriginalPrimeValuationScalars

/-! # Geometric comparison at the actual prime-residue valuation -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame IsLocalRing
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.ArithmeticIsomorphisms
open ClassFieldTower.Martinet.Shafarevich ValuationTheory ValuationTheory.DiscreteValuationField

namespace AnabelianGeometry.WeightFiltration

section

variable {k K F : Type} [Field k] [Field K] [Field F] [CharZero F]
  [Algebra k K] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
  [IsSepClosure k K] [IsAlgClosed K] [CharZero K]
  (v : Valuation F (WithZero (Multiplicative ℤ))) [v.IsRankOneDiscrete]
  {X Y CX CY XF YF C₁A C₂A : Scheme}
  [IsIntegral X] [IsIntegral Y] [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  (cX : CX ⟶ Spec (.of k)) (cY : CY ⟶ Spec (.of k))
  [IsProper cX] [IsProper cY] [SmoothOfRelativeDimension 1 cX]
  [SmoothOfRelativeDimension 1 cY] [GeometricallyIntegral cX] [GeometricallyIntegral cY]
  (jX : X ⟶ CX) (jY : Y ⟶ CY) [IsOpenImmersion jX] [IsOpenImmersion jY]
  [hIntX : IsIntegral (pullback (Spec.algebraMap k K) (jX ≫ cX) : Scheme)]
  [hIntY : IsIntegral (pullback (Spec.algebraMap k K) (jY ≫ cY) : Scheme)]
  (markX : TameGenericMarking k K (jX ≫ cX)) (markY : TameGenericMarking k K (jY ≫ cY))
  (gXF : XF ⟶ Spec (.of F)) (gYF : YF ⟶ Spec (.of F))
  (pXF : XF ⟶ X) (pYF : YF ⟶ Y)
  (hFX : IsPullback gXF pXF (Spec.algebraMap k F) (jX ≫ cX))
  (hFY : IsPullback gYF pYF (Spec.algebraMap k F) (jY ≫ cY))
  (c₁A : C₁A ⟶ Spec (.of v.valuationSubring))
  (c₂A : C₂A ⟶ Spec (.of v.valuationSubring))
  [IsProper c₁A] [SmoothOfRelativeDimension 1 c₁A] [GeometricallyConnected c₁A]
  [IsProper c₂A] [SmoothOfRelativeDimension 1 c₂A] [GeometricallyConnected c₂A]
  (I₁ : C₁A.IdealSheafData) (I₂ : C₂A.IdealSheafData)
  [IsFiniteEtale (I₁.subschemeι ≫ c₁A)] [IsFiniteEtale (I₂.subschemeι ≫ c₂A)]
  (u₁ : XF ⟶ (I₁.supportComplement : Scheme)) (u₂ : YF ⟶ (I₂.supportComplement : Scheme))
  (hCart₁ : IsPullback gXF u₁
    (Spec.algebraMap v.valuationSubring F)
    (I₁.supportComplement.ι ≫ c₁A))
  (hCart₂ : IsPullback gYF u₂
    (Spec.algebraMap v.valuationSubring F)
    (I₂.supportComplement.ι ≫ c₂A))

include hFX hFY hCart₁ hCart₂ in
/-- Prime valuation specialization in every hyperbolic type
outside the once-punctured elliptic exception. -/
theorem exists_primeValuation_geometricIso_modPower_of_hyperbolic
    {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (hHyper₁ : 2 < 2 * SmoothProperCurve.geometricGenus k cX + Nat.card ι₁)
    (hHyper₂ : 2 < 2 * SmoothProperCurve.geometricGenus k cY + Nat.card ι₂)
    (hExc : (SmoothProperCurve.geometricGenus k cX, Nat.card ι₁) ≠ (1, 1))
    (n₁A : ι₁ → (Spec (.of v.valuationSubring) ⟶ C₁A))
    (n₂A : ι₂ → (Spec (.of v.valuationSubring) ⟶ C₂A))
    (_hn₁A : ∀ j, n₁A j ≫ c₁A = 𝟙 _) (_hn₂A : ∀ j, n₂A j ≫ c₂A = 𝟙 _)
    (_hInj₁ : ∀ z : Spec (.of v.valuationSubring), Function.Injective (fun j => n₁A j z))
    (_hInj₂ : ∀ z : Spec (.of v.valuationSubring), Function.Injective (fun j => n₂A j z))
    (_hI₁ : (I₁.support : Set C₁A) = ⋃ j, Set.range (n₁A j))
    (_hI₂ : (I₂.support : Set C₂A) = ⋃ j, Set.range (n₂A j))
    (p ℓ N : ℕ) [Fact p.Prime] (_hℓ : ℓ.Prime)
    (_e : ResidueField v.valuationSubring ≃+* ZMod p) (_hℓp : ℓ ≠ p) (_hpN : ¬ p ∣ N) :
    let f := jX ≫ cX
    let g := jY ≫ cY
    let A := v.valuationSubring
    let s := Spec.map (CommRingCat.ofHom (residue A))
    MarkedResidueOpenIsomorphismsLift s c₁A c₂A
      I₁.supportComplement.ι I₂.supportComplement.ι →
    let b := Spec.algebraMap k K
    let Xbar := pullback b f
    let Ybar := pullback b g
    let ΩX := SeparableClosure X.functionField
    let ΩY := SeparableClosure Y.functionField
    let _ : IrreducibleSpace Xbar := @irreducibleSpace_of_isIntegral Xbar hIntX
    let _ : IrreducibleSpace Ybar := @irreducibleSpace_of_isIntegral Ybar hIntY
    let _ : Algebra Xbar.functionField ΩX := markX.fieldAlgebra
    let _ : Algebra Ybar.functionField ΩY := markY.fieldAlgebra
    let x := Xbar.genericExtensionMorphism ΩX
    let y := Ybar.genericExtensionMorphism ΩY
    let πX := arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd b f)
    let πY := arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd b g)
    let sigma : Set ℕ := {ℓ}
    ∀ (Φ : ArithmeticQuotient sigma πX.ker ≃ₜ* ArithmeticQuotient sigma πY.ker)
      (hΦ : ∀ z, arithmeticProjection sigma πY (Φ z) = arithmeticProjection sigma πX z),
    ∀ [Finite (abelianModPower (Aut (fiber y)) N)],
    (∀ σ : Gal(K/F), ∀ z : TopologicalAbelianization (Aut (fiber y)),
      let q := QuotientGroup.mk' (powMonoidHom N).range
      q (geometricAbelianGaloisAction k K Y g y (σ.restrictScalars k) z) = q z) →
      let bF := Spec.algebraMap k F
      ∃ (I : pullback bF f ≅ pullback bF g)
        (hI : I.hom ≫ pullback.fst bF g = pullback.fst bF f),
        let B := constantCoverIsoScalarExtension k F K f g I hI
        ∃ t : fiber (x ≫ B.hom) ≅ fiber y, ∀ z,
          let P := QuotientGroup.mk'
            (powMonoidHom (α := TopologicalAbelianization (Aut (fiber y))) N).range
          P (geometricAbelianMap x y B.hom t z) =
            P (geometricAbelianEquivOfMixed k K f g x y sigma Φ hΦ z) := by
  intro f g A s hLift b Xbar Ybar ΩX ΩY hIrrX hIrrY hΩX hΩY x y πX πY sigma Φ hΦ hFin hTrivial bF
  let kₛ := ResidueField v.valuationSubring
  obtain ⟨hFinite, hChar, _, E, hE, FC, i, hLocal, hFE, t, τ,
    hCharE, hkκ, hClosedκ, hCharκ, hSepκ, hAlgκ, hRes, hFrob, hFixA, hτ,
    L, hL, hEL, hAlgL, hSepL, hRAlgebra, hTower, hKL, α, σF, μO, μL,
    hFieldK, hα, hσF, hInertiaO, hGenericK, hRL,
    Vη, hRVη, hRVηL, hVηLocal, hRVηResidue, hTowerVηResidue,
    hκVηResidue, hRκVηResidue, hValuationInertia⟩ :=
    exists_completedOriginalPrimeValuationScalars (k := k) (K := K) v p _e
  let : Fintype kₛ := hFinite
  let : CharP kₛ p := hChar
  let : Field E := hE
  let R := FC.valuation.valuationSubring
  let κ := ResidueField R
  let : IsLocalHom i := hLocal
  let : Algebra F E := hFE
  let : CharZero E := hCharE
  let : Algebra kₛ κ := hkκ
  let : IsAlgClosed κ := hClosedκ
  let : CharP κ p := hCharκ
  let : IsSepClosure kₛ κ := hSepκ
  let : IsAlgClosure kₛ κ := hAlgκ
  let : Field L := hL
  let : Algebra E L := hEL
  let : IsAlgClosure E L := hAlgL
  let : IsSepClosure E L := hSepL
  let : IsAlgClosed L := hAlgL.isAlgClosed
  let : Algebra K L := hKL
  let : Algebra R L := hRAlgebra
  let : IsScalarTower R E L := hTower
  let : IsDiscreteValuationRing R := FC.valuationSubring_isDiscreteValuationRing
  let : HenselianLocalRing R := completedPlace_valuationSubring_henselianLocalRing FC
  let : HenselianRing R (IsLocalRing.maximalIdeal R) := FC.henselianRing
  let : IsAdicComplete (IsLocalRing.maximalIdeal R) R := FC.isAdicComplete
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap E L).injective
  let : IsFractionRing (↥R) E := FC.toDVF.valuationSubring_isFractionRing
  let : CharZero (↥R) := RingHom.charZero R.subtype
  let : Algebra R Vη := hRVη
  let : IsScalarTower R Vη L := hRVηL
  let : IsLocalHom (algebraMap R Vη) := hVηLocal
  let : Algebra R (ResidueField Vη) := hRVηResidue
  let : IsScalarTower R Vη (ResidueField Vη) := hTowerVηResidue
  let : Algebra κ (ResidueField Vη) := hκVηResidue
  let : IsScalarTower R κ (ResidueField Vη) := hRκVηResidue
  have hcard : Nat.card kₛ = p := (Nat.card_congr _e.toEquiv).trans (Nat.card_zmod p)
  have hRes' : (algebraMap kₛ κ).comp (RingEquiv.refl kₛ).toRingHom =
      ResidueField.map i := (RingHom.comp_id _).trans hRes
  have comparison :=
    exists_primeField_geometricIso_modPower_of_completedScalars_of_hyperbolic
      (k := k) (K := K) (F := F) v.valuationSubring (RingEquiv.refl kₛ) cX cY jX jY markX markY
      gXF gYF pXF pYF hFX hFY c₁A c₂A I₁ I₂ u₁ u₂ hCart₁ hCart₂
      hHyper₁ hHyper₂ hExc n₁A n₂A _hn₁A _hn₂A _hInj₁ _hInj₂ _hI₁ _hI₂
      p ℓ N _hℓ hcard _hℓp _hpN (E := E) (L := L) R i t τ α
      hRes' hFrob hFixA hτ hα σF hσF hFieldK hGenericK hRL μO μL hInertiaO Vη hValuationInertia
  exact comparison hLift Φ hΦ hTrivial

include hFX hFY hCart₁ hCart₂ in
/-- Specialization for three or more punctures or type (1,2). -/
theorem exists_primeValuation_geometricIso_modPower_of_three_or_type_one_two
    {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (hChoice : 3 ≤ Nat.card ι₁ ∨ (SmoothProperCurve.geometricGenus k cX, Nat.card ι₁) = (1, 2))
    (hHyper₂ : 2 < 2 * SmoothProperCurve.geometricGenus k cY + Nat.card ι₂)
    (n₁A : ι₁ → (Spec (.of v.valuationSubring) ⟶ C₁A))
    (n₂A : ι₂ → (Spec (.of v.valuationSubring) ⟶ C₂A))
    (_hn₁A : ∀ j, n₁A j ≫ c₁A = 𝟙 _) (_hn₂A : ∀ j, n₂A j ≫ c₂A = 𝟙 _)
    (_hInj₁ : ∀ z : Spec (.of v.valuationSubring), Function.Injective (fun j => n₁A j z))
    (_hInj₂ : ∀ z : Spec (.of v.valuationSubring), Function.Injective (fun j => n₂A j z))
    (_hI₁ : (I₁.support : Set C₁A) = ⋃ j, Set.range (n₁A j))
    (_hI₂ : (I₂.support : Set C₂A) = ⋃ j, Set.range (n₂A j))
    (p ℓ N : ℕ) [Fact p.Prime] (_hℓ : ℓ.Prime)
    (_e : ResidueField v.valuationSubring ≃+* ZMod p) (_hℓp : ℓ ≠ p) (_hpN : ¬ p ∣ N) :
    type_of% (exists_primeValuation_geometricIso_modPower_of_hyperbolic
      (k := k) (K := K) (F := F) v cX cY jX jY markX markY
      gXF gYF pXF pYF hFX hFY c₁A c₂A I₁ I₂ u₁ u₂ hCart₁ hCart₂
      (hyperbolic_of_three_or_type_one_two _ _ hChoice) hHyper₂
      (not_one_one_of_three_or_type_one_two _ _ hChoice)
      n₁A n₂A _hn₁A _hn₂A _hInj₁ _hInj₂ _hI₁ _hI₂
      p ℓ N _hℓ _e _hℓp _hpN) :=
  exists_primeValuation_geometricIso_modPower_of_hyperbolic
    (k := k) (K := K) (F := F) v cX cY jX jY markX markY
    gXF gYF pXF pYF hFX hFY c₁A c₂A I₁ I₂ u₁ u₂ hCart₁ hCart₂
    (hyperbolic_of_three_or_type_one_two _ _ hChoice) hHyper₂
    (not_one_one_of_three_or_type_one_two _ _ hChoice)
    n₁A n₂A _hn₁A _hn₂A _hInj₁ _hInj₂ _hI₁ _hI₂
    p ℓ N _hℓ _e _hℓp _hpN

include hFX hFY hCart₁ hCart₂ in
/-- Specialize at a chosen prime-residue valuation using three or
more geometric marks on each side. -/
public theorem exists_primeValuation_geometricIso_modPower
    {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (_hThree₁ : 3 ≤ Nat.card ι₁) (_hThree₂ : 3 ≤ Nat.card ι₂)
    (n₁A : ι₁ → (Spec (.of v.valuationSubring) ⟶ C₁A))
    (n₂A : ι₂ → (Spec (.of v.valuationSubring) ⟶ C₂A))
    (_hn₁A : ∀ j, n₁A j ≫ c₁A = 𝟙 _) (_hn₂A : ∀ j, n₂A j ≫ c₂A = 𝟙 _)
    (_hInj₁ : ∀ z : Spec (.of v.valuationSubring), Function.Injective (fun j => n₁A j z))
    (_hInj₂ : ∀ z : Spec (.of v.valuationSubring), Function.Injective (fun j => n₂A j z))
    (_hI₁ : (I₁.support : Set C₁A) = ⋃ j, Set.range (n₁A j))
    (_hI₂ : (I₂.support : Set C₂A) = ⋃ j, Set.range (n₂A j))
    (p ℓ N : ℕ) [Fact p.Prime] (_hℓ : ℓ.Prime)
    (_e : ResidueField v.valuationSubring ≃+* ZMod p) (_hℓp : ℓ ≠ p) (_hpN : ¬ p ∣ N) :
    type_of% (exists_primeValuation_geometricIso_modPower_of_three_or_type_one_two
      (k := k) (K := K) (F := F) v cX cY jX jY markX markY
      gXF gYF pXF pYF hFX hFY c₁A c₂A I₁ I₂ u₁ u₂ hCart₁ hCart₂
      (Or.inl _hThree₁)
      (lt_of_lt_of_le (show 2 < Nat.card ι₂ from _hThree₂) (Nat.le_add_left _ _))
      n₁A n₂A _hn₁A _hn₂A _hInj₁ _hInj₂ _hI₁ _hI₂
      p ℓ N _hℓ _e _hℓp _hpN) :=
  exists_primeValuation_geometricIso_modPower_of_three_or_type_one_two
    (k := k) (K := K) (F := F) v cX cY jX jY markX markY
    gXF gYF pXF pYF hFX hFY c₁A c₂A I₁ I₂ u₁ u₂ hCart₁ hCart₂
    (Or.inl _hThree₁)
    (lt_of_lt_of_le (show 2 < Nat.card ι₂ from _hThree₂) (Nat.le_add_left _ _))
    n₁A n₂A _hn₁A _hn₂A _hInj₁ _hInj₂ _hI₁ _hI₂
    p ℓ N _hℓ _e _hℓp _hpN

include hFX hFY hCart₁ hCart₂ in
/-- Specialize at a prime-residue valuation for the twice-punctured
elliptic type, in arbitrary residue characteristic. -/
public theorem exists_primeValuation_geometricIso_modPower_of_type_one_two
    {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (hType₁ : (SmoothProperCurve.geometricGenus k cX, Nat.card ι₁) = (1, 2))
    (hType₂ : (SmoothProperCurve.geometricGenus k cY, Nat.card ι₂) = (1, 2))
    (n₁A : ι₁ → (Spec (.of v.valuationSubring) ⟶ C₁A))
    (n₂A : ι₂ → (Spec (.of v.valuationSubring) ⟶ C₂A))
    (_hn₁A : ∀ j, n₁A j ≫ c₁A = 𝟙 _) (_hn₂A : ∀ j, n₂A j ≫ c₂A = 𝟙 _)
    (_hInj₁ : ∀ z : Spec (.of v.valuationSubring), Function.Injective (fun j => n₁A j z))
    (_hInj₂ : ∀ z : Spec (.of v.valuationSubring), Function.Injective (fun j => n₂A j z))
    (_hI₁ : (I₁.support : Set C₁A) = ⋃ j, Set.range (n₁A j))
    (_hI₂ : (I₂.support : Set C₂A) = ⋃ j, Set.range (n₂A j))
    (p ℓ N : ℕ) [Fact p.Prime] (_hℓ : ℓ.Prime)
    (_e : ResidueField v.valuationSubring ≃+* ZMod p) (_hℓp : ℓ ≠ p) (_hpN : ¬ p ∣ N) :
    type_of% (exists_primeValuation_geometricIso_modPower_of_three_or_type_one_two
      (k := k) (K := K) (F := F) v cX cY jX jY markX markY
      gXF gYF pXF pYF hFX hFY c₁A c₂A I₁ I₂ u₁ u₂ hCart₁ hCart₂
      (Or.inr hType₁) (hyperbolic_of_three_or_type_one_two _ _ (Or.inr hType₂))
      n₁A n₂A _hn₁A _hn₂A _hInj₁ _hInj₂ _hI₁ _hI₂
      p ℓ N _hℓ _e _hℓp _hpN) :=
  exists_primeValuation_geometricIso_modPower_of_three_or_type_one_two
    (k := k) (K := K) (F := F) v cX cY jX jY markX markY
    gXF gYF pXF pYF hFX hFY c₁A c₂A I₁ I₂ u₁ u₂ hCart₁ hCart₂
    (Or.inr hType₁) (hyperbolic_of_three_or_type_one_two _ _ (Or.inr hType₂))
    n₁A n₂A _hn₁A _hn₂A _hInj₁ _hInj₂ _hI₁ _hI₂
    p ℓ N _hℓ _e _hℓp _hpN

end

end AnabelianGeometry.WeightFiltration
