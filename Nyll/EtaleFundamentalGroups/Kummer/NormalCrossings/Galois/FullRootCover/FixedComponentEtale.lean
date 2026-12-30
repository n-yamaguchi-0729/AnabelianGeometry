/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.IntegrallyClosed.Stability
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Away.GenericTensor.HeightOneBaseChange
public import Nyll.SchemeTheory.Normalization.Localization.IntegralClosureAwayEquiv
public import Nyll.EtaleFundamentalGroups.Kummer.LocalGeometry.HeightOne.PrimeOverRootCover
public import Nyll.EtaleFundamentalGroups.Kummer.NormalCrossings.Galois.FullRootCover.OtherBranchEtale
public import Nyll.EtaleFundamentalGroups.Kummer.NormalCrossings.Galois.FullRootCover.SelectedBranchEtale
public import Nyll.EtaleFundamentalGroups.Kummer.NormalCrossings.HeightTwo.GaloisFullRootCoverActualRoot

/-!
# Height-one etaleness for a fixed component of the exact Galois full cover

At a height-two strict-normal-crossings point, use the exact common Galois
ramification index on every active branch.  For one fixed generic tensor
component, selected and actual-root height-one primes are handled by the
active-root descent theorem, while primes away from the boundary are handled
by the original finite-etale normalization.  The output is the literal
localized normalization required by special local purity.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

open Polynomial

universe uA uK uL

theorem
    localization_integralClosure_genericTensorFieldComponent_etale_of_awayMap
    {A : Type uA} {C : Type uL} {D : Type uA}
    {F : Type uK} {E : Type uL} {K : Type uA}
    [CommRing A] [IsDomain A]
    [CommRing C] [IsDomain C] [Algebra A C] [FaithfulSMul A C]
    [Module.Finite A C]
    (f : A) (hf : f ≠ 0)
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field E] [Algebra C E] [IsFractionRing C E]
    [Algebra A E] [IsScalarTower A C E]
    [Algebra F E] [IsScalarTower A F E]
    [CommRing D] [IsDomain D] [IsIntegrallyClosed D] [Algebra A D]
    [Field K] [Algebra D K] [IsFractionRing D K]
    [Algebra A K] [IsScalarTower A D K]
    [Algebra F K] [IsScalarTower A F K]
    (hAway : (Localization.awayMap (algebraMap A C) f).Etale)
    (q : Ideal D) [q.IsPrime]
    (hdisj : Disjoint
      ((Submonoid.powers (algebraMap A D f) : Submonoid D) : Set D)
      (q : Set D))
    (m : Ideal (K ⊗[F] E)) [m.IsMaximal] :
    let M := GenericTensorFieldComponent m
    letI : Algebra D M :=
      genericTensorFieldComponentLeftScalarAlgebra (R := D) m
    letI : SMul D M :=
      (genericTensorFieldComponentLeftScalarAlgebra (R := D) m).toSMul
    letI : IsScalarTower D K M :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let Q := Localization.AtPrime q
    letI : Algebra Q K :=
      localizationAtPrimeToFractionFieldAlgebra (K := K) q
    letI : IsFractionRing Q K :=
      localizationAtPrimeToFractionField_isFractionRing (K := K) q
    letI : Algebra Q M :=
      localizationAtPrimeToExtensionAlgebra (K := K) (L := M) q
    letI : SMul Q M :=
      (localizationAtPrimeToExtensionAlgebra (K := K) (L := M) q).toSMul
    letI : IsScalarTower Q K M :=
      localizationAtPrimeToFractionFieldToExtension_isScalarTower
        (K := K) (L := M) q
    letI : IsScalarTower D Q M :=
      localizationAtPrimeToExtension_isScalarTower (K := K) (L := M) q
    letI := integralClosureLocalizationAlgebra (L := M) q
    Algebra.Etale Q
      (Localization (Algebra.algebraMapSubmonoid
        (integralClosure D M) q.primeCompl)) := by
  let S := Localization.Away f
  let fC : C := algebraMap A C f
  let T := Localization.Away fC
  have hfC : fC ≠ 0 := by
    simpa only [fC, map_zero] using (FaithfulSMul.algebraMap_injective A C).ne hf
  let mapST : S →+* T := Localization.awayMap (algebraMap A C) f
  let : Algebra S T := mapST.toAlgebra
  let : IsScalarTower A C T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower A S T :=
    isScalarTower_localizationAlgebra (Rₘ := S) (Sₘ := T) (Submonoid.powers f) C
  let : Module.Finite S T :=
    Module.Finite.of_isLocalization A C (Submonoid.powers f)
  let : Algebra.Etale S T := hAway.toAlgebra
  let : IsDomain S := IsLocalization.Away.isDomain S hf
  let : IsDomain T := IsLocalization.Away.isDomain T hfC
  let : Algebra S F :=
    localizationAwayToExtensionAlgebra
      (A := A) (K := F) (L := F) f hf
  let : IsScalarTower A S F :=
    localizationAwayToExtension_isScalarTower
      (A := A) (K := F) (L := F) f hf
  let : IsFractionRing S F :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Submonoid.powers f) S F
  let : Algebra T E :=
    localizationAwayToExtensionAlgebra
      (A := C) (K := E) (L := E) fC hfC
  let : IsScalarTower C T E :=
    localizationAwayToExtension_isScalarTower
      (A := C) (K := E) (L := E) fC hfC
  let : IsFractionRing T E :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Submonoid.powers fC) T E
  let : Algebra S E :=
    ((algebraMap T E).comp (algebraMap S T)).toAlgebra
  let : IsScalarTower S T E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A T E := IsScalarTower.to₁₃₄ A C T E
  let : IsScalarTower A S E := IsScalarTower.to₁₂₄ A S T E
  let : IsScalarTower S F E := by
    apply IsScalarTower.of_algebraMap_eq'
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    rw [← IsScalarTower.algebraMap_eq A S E, RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq A S F, ← IsScalarTower.algebraMap_eq A F E]
  exact
    localization_integralClosure_genericTensorFieldComponent_etale_of_base_away
      (A := A) (C := C) (D := D) (F := F) (E := E) (K := K)
      f q hdisj m

/-- For the exact Galois full root cover, every height-one localization of
the normalization in a fixed generic tensor component is etale.  The
permutation, full-cover geometry, ramification divisibilities, residue
characteristic, and all contraction equalities are produced internally. -/
theorem
    splitStrictNormalCrossings_heightTwo_galoisFullRootCover_fixedComponent_heightOne_etale
    {A : Type uA} {K : Type uK} {L : Type uL}
    [CommRing A] [IsDomain A] [IsLocalRing A] [IsRegularRing A]
    [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Module.Finite A (integralClosure A L)]
    {d r : ℕ} {f : A} {t : Fin (d + 1) → A}
    (hNC : IsSplitStrictNormalCrossingsAt f t r)
    (i : Fin (d + 1)) (hi : i.val < r)
    (P : Ideal A) [P.IsPrime] (hP : P.height = 2)
    (htiP : t i ∈ P)
    (hCharZero : ∀ j : Fin (d + 1), j.val < r →
      CharZero (A ⧸ Ideal.span ({t j} : Set A)))
    (hAway : (Localization.awayMap
      (algebraMap A (integralClosure A L)) f).Etale) :
    let e := heightTwoOtherBranchGaloisRamificationIndex
      (K := K) (L := L) t hNC i
    let N := heightTwoSelectedBranchGaloisRamificationIndex
      (K := K) (L := L) t hNC i
    ∃ σ : Equiv.Perm (Fin d),
      let R := Localization.AtPrime P
      let n := heightTwoConditionalOtherExponent t i r P e σ
      let a : Fin d → R := heightTwoConditionalOtherRadicand t i P σ
      let B := iteratedRadical R d n a
      let y : R := algebraMap A R (t i)
      let F : B[X] := X ^ N - C (algebraMap R B y)
      let D := AdjoinRoot F
      ∃ hgeometryD : IsRegularLocalRing D ∧ IsDomain D ∧
          ringKrullDim D = ((2 : ℕ∞) : WithBot ℕ∞),
        letI : IsRegularLocalRing D := hgeometryD.1
        letI : IsDomain D := hgeometryD.2.1
        letI : IsIntegrallyClosed D :=
          _root_.isIntegrallyClosed_of_isRegularLocalRing D
        letI : Algebra R K :=
          localizationAtPrimeToFractionFieldAlgebra (K := K) P
        letI : IsFractionRing R K :=
          localizationAtPrimeToFractionField_isFractionRing (K := K) P
        let K' := FractionRing D
        letI : Algebra K K' :=
          galoisFullRootCoverFractionFieldAlgebra n a
            (heightTwoConditionalOtherExponent_pos_of_pos t i r P e
              (heightTwoOtherBranchGaloisRamificationIndex_pos
                (K := K) (L := L) t hNC i) σ)
            N
            (heightTwoSelectedBranchGaloisRamificationIndex_pos
              (K := K) (L := L) t hNC i) y
        ∀ (m : Ideal (K' ⊗[K] L)) (hm : m.IsMaximal),
          letI : m.IsMaximal := hm
          let M := GenericTensorFieldComponent m
          letI : Algebra D M :=
            genericTensorFieldComponentLeftScalarAlgebra (R := D) m
          letI : SMul D M :=
            (genericTensorFieldComponentLeftScalarAlgebra (R := D) m).toSMul
          letI : IsScalarTower D K' M :=
            IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
          ∀ (q : Ideal D) [q.IsPrime], q.height = 1 →
            let Q := Localization.AtPrime q
            letI : Algebra Q K' :=
              localizationAtPrimeToFractionFieldAlgebra (K := K') q
            letI : IsFractionRing Q K' :=
              localizationAtPrimeToFractionField_isFractionRing (K := K') q
            letI : Algebra Q M :=
              localizationAtPrimeToExtensionAlgebra (K := K') (L := M) q
            letI : SMul Q M :=
              (localizationAtPrimeToExtensionAlgebra
                (K := K') (L := M) q).toSMul
            letI : IsScalarTower Q K' M :=
              localizationAtPrimeToFractionFieldToExtension_isScalarTower
                (K := K') (L := M) q
            letI : IsScalarTower D Q M :=
              localizationAtPrimeToExtension_isScalarTower
                (K := K') (L := M) q
            letI := integralClosureLocalizationAlgebra (L := M) q
            Algebra.Etale Q
              (Localization (Algebra.algebraMapSubmonoid
                (integralClosure D M) q.primeCompl)) := by
  intro e N
  classical
  have he : ∀ k, 0 < e k :=
    heightTwoOtherBranchGaloisRamificationIndex_pos
      (K := K) (L := L) t hNC i
  have hN : 0 < N :=
    heightTwoSelectedBranchGaloisRamificationIndex_pos
      (K := K) (L := L) t hNC i
  rcases
      splitStrictNormalCrossings_heightTwo_fullRootCover_heightOnePrime_trichotomy
        hNC i hi P hP htiP e he N hN with
    ⟨σ, hgeometryB, hn, -, hgeometryD, htrichotomy⟩
  refine ⟨σ, ⟨hgeometryD.1, hgeometryD.2.1, hgeometryD.2.2.1⟩, ?_⟩
  let R := Localization.AtPrime P
  let n := heightTwoConditionalOtherExponent t i r P e σ
  let a : Fin d → R := heightTwoConditionalOtherRadicand t i P σ
  let B := iteratedRadical R d n a
  let y : R := algebraMap A R (t i)
  let F : B[X] := X ^ N - C (algebraMap R B y)
  let D := AdjoinRoot F
  let : IsRegularLocalRing B := hgeometryB.1
  let : IsDomain B := hgeometryB.2.1
  let : IsRegularLocalRing D := hgeometryD.1
  let : IsDomain D := hgeometryD.2.1
  let : IsIntegrallyClosed D :=
    _root_.isIntegrallyClosed_of_isRegularLocalRing D
  let : Algebra R K :=
    localizationAtPrimeToFractionFieldAlgebra (K := K) P
  let : IsScalarTower A R K :=
    localizationAtPrimeToFractionField_isScalarTower (K := K) P
  let : IsFractionRing R K :=
    localizationAtPrimeToFractionField_isFractionRing (K := K) P
  let K' := FractionRing D
  let : Algebra K K' :=
    galoisFullRootCoverFractionFieldAlgebra n a hn N hN y
  let : IsScalarTower R K K' :=
    galoisFullRootCoverFractionField_isScalarTower n a hn N hN y
  let canonicalAK' : Algebra A K' :=
    ((algebraMap K K').comp (algebraMap A K)).toAlgebra
  let : SMul A K' := canonicalAK'.toSMul
  let : IsScalarTower A K K' := IsScalarTower.of_algebraMap_eq' rfl
  intro K'target m hm Mtarget q hqPrime hqHeight
  rcases @htrichotomy q hqPrime hqHeight with
    ⟨-, -, hselected | hother | haway⟩
  · exact
      localization_integralClosure_galoisFullRootCover_selectedBranch_fixedComponent_etale
        (K := K) (L := L) hNC i hi P hP htiP (hCharZero i hi) σ
          hn ⟨hgeometryD.1, hgeometryD.2.1, hgeometryD.2.2.1⟩
          m hm q hqHeight hselected
  · rcases hother with ⟨k, hkActive, htkP, -, -, hunderB⟩
    cases d with
    | zero => exact Fin.elim0 k
    | succ s =>
      exact
        localization_integralClosure_galoisFullRootCover_otherBranch_fixedComponent_etale
          (K := K) (L := L) hNC i P hP htiP σ k hkActive htkP
            (hCharZero (i.succAbove (σ k)) hkActive) hn
            ⟨hgeometryD.1, hgeometryD.2.1, hgeometryD.2.2.1⟩
            m hm q hqHeight hunderB
  · let canonicalAD : Algebra A D :=
      ((algebraMap R D).comp (algebraMap A R)).toAlgebra
    let : SMul A D := canonicalAD.toSMul
    let : IsScalarTower A R D := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower R D K' := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower A R K' := IsScalarTower.to₁₂₄ A R K K'
    let : IsScalarTower A D K' := IsScalarTower.to₁₃₄ A R D K'
    let Cnorm := integralClosure A L
    let : IsFractionRing Cnorm L :=
      IsIntegralClosure.isFractionRing_of_finite_extension A K L Cnorm
    let : FaithfulSMul A Cnorm := FaithfulSMul.of_field_isFractionRing A Cnorm K L
    have hfq : algebraMap A D f ∉ q := by
      rw [IsScalarTower.algebraMap_apply A R D, IsScalarTower.algebraMap_apply R B D]
      change algebraMap R B (algebraMap A R f) ∉ q.under B
      exact Set.disjoint_left.mp haway (Submonoid.mem_powers _)
    have hf : f ≠ 0 := fun h ↦ hfq (by rw [h, map_zero]; exact q.zero_mem)
    exact localization_integralClosure_genericTensorFieldComponent_etale_of_awayMap
      (A := A) (C := Cnorm) (D := D) (F := K) (E := L) (K := K')
      f hf hAway q ((Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hfq) m

end EtaleFundamentalGroups.Kummer

end
