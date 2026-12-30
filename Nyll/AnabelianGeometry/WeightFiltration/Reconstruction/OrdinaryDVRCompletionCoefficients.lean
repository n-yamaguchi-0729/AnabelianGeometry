/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.HenselianFixedCompletedCoefficientActions
public import Nyll.ValuedFieldTheory.Valuation.Completion.HenselianDVRFractionAction

/-! # Completion coefficients for the original Henselian valuation ring -/

public section

noncomputable section

open IsLocalRing ValuationTheory.DiscreteValuationField
open RamificationTheory.HilbertRamification.ValuationSubring

namespace AnabelianGeometry.WeightFiltration

/-- An ordinary Henselian DVR has fixed completion coefficients. Every original
Galois automorphism induces a compatible residue label and coefficient action. -/
theorem exists_ordinaryDVRCompletedCoefficientActions
    (A F K : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [HenselianRing A (maximalIdeal A)] [PerfectField (ResidueField A)]
    [Field F] [CharZero F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra F K] [IsAlgClosed K] [Algebra.IsAlgebraic F K] :
    ∃ (V : ValuationSubring K) (h : A →+* V) (_ : IsLocalHom h)
      (E : Type) (_ : Field E) (_ : CharZero E) (C : CompleteDVF.{0, 0} E)
      (i : A →+* C.valuationSubring) (_ : IsLocalHom i) (b : F →+* E)
      (r : ResidueField C.valuationSubring ≃+* ResidueField V),
      let O := C.valuation.valuationSubring
      let κ := ResidueField O
      let _ : Algebra (ResidueField A) κ := (ResidueField.map i).toAlgebra
      O.subtype.comp i = b.comp (algebraMap A F) ∧
      r.toRingHom.comp (ResidueField.map i) = ResidueField.map h ∧
      ∃ (_ : IsAlgClosed κ) (_ : IsSepClosure (ResidueField A) κ)
        (L : Type) (_ : Field L) (_ : Algebra E L) (_ : IsAlgClosure E L)
        (g : K →+* L) (e : V.inertiaSubgroup F ≃* Gal(L/E)),
        (algebraMap E L).comp b = g.comp (algebraMap F K) ∧
        (∀ s z, e s (g z) = g (s.val.val z)) ∧
        ∃ ρ : Gal(K/F) →* Gal(κ/ResidueField A), Function.Surjective ρ ∧
          ∀ σ : Gal(K/F), ∃ (t : O ≃+* O) (τ : E ≃+* E) (α : L ≃+* L),
            t.toRingHom.comp i = i ∧
            τ.toRingHom.comp O.subtype = O.subtype.comp t.toRingHom ∧
            τ.toRingHom.comp b = b ∧
            (ρ σ).toRingEquiv = ResidueField.mapEquiv t ∧
            α.toRingHom.comp (algebraMap E L) = (algebraMap E L).comp τ.toRingHom ∧
            α.toRingHom.comp g = g.comp σ.toRingHom := by
  let v := (IsDiscreteValuationRing.maximalIdeal A).valuation F
  let N := v.valuationSubring
  let e₀ : A ≃+* N := IsDiscreteValuationRing.equivValuationSubring (A := A) (K := F)
  let eₛ := ResidueField.mapEquiv e₀
  let : IsLocalHom e₀.toRingHom := IsLocalHom.of_surjective e₀.toRingHom e₀.surjective
  let : v.IsRankOneDiscrete := IsDiscreteValuationRing.isRankOneDiscrete A F
  let : HenselianRing N (maximalIdeal N) :=
    ValuationTheory.Henselian.henselianRing_maximalIdeal_of_ringEquiv e₀
  let : PerfectField (ResidueField N) := PerfectField.of_ringEquiv eₛ
  let : IsGalois F K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨Γ, hΓ, w, hw, _⟩ := Valuation.chevalley_exists_extension_valuation_with_pullback
    (L := K) v
  let : v.HasExtension w := hw
  let V := w.valuationSubring
  let h₀ : N →+* V := algebraMap N V
  let : IsLocalHom h₀ := inferInstanceAs (IsLocalHom (algebraMap v.valuationSubring V))
  let h : A →+* V := h₀.comp e₀.toRingHom
  let : IsLocalHom h := inferInstanceAs (IsLocalHom (h₀.comp e₀.toRingHom))
  have hV : algebraMap (ResidueField N) (ResidueField V) = ResidueField.map h₀ := by
    apply RingHom.ext
    intro z
    obtain ⟨x, rfl⟩ := residue_surjective z
    exact (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap v w x).trans
      (ResidueField.map_residue h₀ x).symm
  obtain ⟨E, hE, C, i₀, hi₀, b, r, hb, hr, hAlg, hSep, L, hL, hEL, hC,
    g, e, hField, hInertia, ρ₀, hρ₀, hActions⟩ :=
    exists_henselianFixedCompletedCoefficientActions v w
  let : Field E := hE
  let : IsLocalHom i₀ := hi₀
  let i := i₀.comp e₀.toRingHom
  let : IsLocalHom i := inferInstanceAs (IsLocalHom (i₀.comp e₀.toRingHom))
  let O := C.valuation.valuationSubring
  let κ := ResidueField O
  let : Algebra (ResidueField A) κ := (ResidueField.map i).toAlgebra
  have hi : O.subtype.comp i = b.comp (algebraMap A F) := by
    change O.subtype.comp (i₀.comp e₀.toRingHom) = _
    rw [← RingHom.comp_assoc, hb, RingHom.comp_assoc]
    rfl
  have hr' : r.toRingHom.comp (ResidueField.map i) = ResidueField.map h := by
    change r.toRingHom.comp (ResidueField.map (i₀.comp e₀.toRingHom)) =
      ResidueField.map (h₀.comp e₀.toRingHom)
    change r.toRingHom.comp (ResidueField.map i₀) =
      algebraMap (ResidueField N) (ResidueField V) at hr
    rw [ResidueField.map_comp, ResidueField.map_comp, ← RingHom.comp_assoc, hr, hV]
  let : Algebra (ResidueField N) κ := (ResidueField.map i₀).toAlgebra
  let : Algebra (ResidueField A) (ResidueField N) := eₛ.toRingHom.toAlgebra
  let : IsScalarTower (ResidueField A) (ResidueField N) κ :=
    IsScalarTower.of_algebraMap_eq' (ResidueField.map_comp e₀.toRingHom i₀)
  let : Algebra.IsIntegral (ResidueField A) (ResidueField N) :=
    ⟨fun z => by obtain ⟨y, rfl⟩ := eₛ.surjective z; exact isIntegral_algebraMap⟩
  let : IsAlgClosed κ := hAlg
  let : IsSepClosure (ResidueField N) κ := hSep
  let : Algebra.IsIntegral (ResidueField A) κ :=
    Algebra.IsIntegral.trans (ResidueField N)
  let : IsSepClosure (ResidueField A) κ := ⟨inferInstance, inferInstance⟩
  let : CharZero E := charZero_of_injective_ringHom b.injective
  let galCongr : Gal(κ/ResidueField N) ≃* Gal(κ/ResidueField A) :=
    { toFun := fun σ => σ.restrictScalars (ResidueField A)
      invFun := fun σ =>
        AlgEquiv.ofCommutes σ.toRingEquiv
          fun z => by
            obtain ⟨x, rfl⟩ := eₛ.surjective z
            change σ (algebraMap (ResidueField N) κ (algebraMap (ResidueField A)
              (ResidueField N) x)) = _
            rw [← IsScalarTower.algebraMap_apply, σ.commutes]
            exact IsScalarTower.algebraMap_apply (ResidueField A) (ResidueField N) κ x
      left_inv := fun σ => AlgEquiv.ext fun _ => rfl
      right_inv := fun σ => AlgEquiv.ext fun _ => rfl
      map_mul' := fun σ τ => AlgEquiv.ext fun _ => rfl }
  let ρ : Gal(K/F) →* Gal(κ/ResidueField A) := galCongr.toMonoidHom.comp ρ₀
  refine ⟨V, h, inferInstance, E, hE, inferInstance, C, i, inferInstance, b, r,
    hi, hr', inferInstance, inferInstance, L, hL, hEL, hC, g, e, hField, hInertia,
    ρ, galCongr.surjective.comp hρ₀, ?_⟩
  intro σ
  obtain ⟨t, τ, α, ht, hτ, hbτ, hRes, hα, hK⟩ := hActions σ
  refine ⟨t, τ, α, ?_, hτ, hbτ, hRes, hα, hK⟩
  change t.toRingHom.comp (i₀.comp e₀.toRingHom) = _
  rw [← RingHom.comp_assoc, ht]

/-- An ordinary Henselian DVR has the original residue and generic coefficient
comparisons with the strictly local completion, retaining its actual base map. -/
theorem exists_ordinaryDVRCompletedCoefficients
    (A F K : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [HenselianRing A (maximalIdeal A)] [PerfectField (ResidueField A)]
    [Field F] [CharZero F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra F K] [IsAlgClosed K] [Algebra.IsAlgebraic F K] :
    ∃ (V : ValuationSubring K) (h : A →+* V) (_ : IsLocalHom h)
      (E : Type) (_ : Field E) (_ : CharZero E) (C : CompleteDVF.{0, 0} E)
      (i : A →+* C.valuationSubring) (_ : IsLocalHom i) (b : F →+* E)
      (r : ResidueField C.valuationSubring ≃+* ResidueField V),
      let O := C.valuation.valuationSubring
      let κ := ResidueField O
      let _ : Algebra (ResidueField A) κ := (ResidueField.map i).toAlgebra
      O.subtype.comp i = b.comp (algebraMap A F) ∧
      r.toRingHom.comp (ResidueField.map i) = ResidueField.map h ∧
      ∃ (_ : IsAlgClosed κ) (_ : IsSepClosure (ResidueField A) κ)
        (L : Type) (_ : Field L) (_ : Algebra E L) (_ : IsAlgClosure E L)
        (g : K →+* L) (e : V.inertiaSubgroup F ≃* Gal(L/E)),
        (algebraMap E L).comp b = g.comp (algebraMap F K) ∧
        ∀ s z, e s (g z) = g (s.val.val z) := by
  obtain ⟨V, h, hLocal, E, hE, hZero, C, i, hi, b, r, hBase, hResidue, hAlg, hSep,
    L, hL, hEL, hClosure, g, e, hField, hInertia, _⟩ :=
    exists_ordinaryDVRCompletedCoefficientActions A F K
  exact ⟨V, h, hLocal, E, hE, hZero, C, i, hi, b, r, hBase, hResidue, hAlg, hSep,
    L, hL, hEL, hClosure, g, e, hField, hInertia⟩

end AnabelianGeometry.WeightFiltration
