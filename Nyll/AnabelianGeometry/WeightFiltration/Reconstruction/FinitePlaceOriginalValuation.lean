/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Local.FinitePlaceUnramifiedH1
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.IntegerRingComparison
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.DecompositionFieldLocalization

/-! # The original valuation ring, its decomposition action, and residue field -/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField
open AlgebraicNumberTheory.Valuations

namespace ClassFieldTower.Martinet.Shafarevich

variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

local notation "A" => Valuation.valuationSubring (HeightOneSpectrum.valuation F v)
local notation "V" => finitePlaceAbsoluteValuationSubring F v
local notation "L" => AlgebraicClosure F

/-- The chosen extended valuation restricts to the original valuation ring
at the finite place. -/
theorem finitePlaceAbsoluteValuationSubring_comap :
    (V).comap (algebraMap F L) = A := by
  ext x
  rw [ValuationSubring.mem_comap]
  change algebraMap F L x ∈ absoluteValueValuationSubring
      (finitePlaceAbsoluteValueExtension F v).val
      (finitePlaceAbsoluteValueExtension_nonarchimedean F v) ↔
    v.valuation F x ≤ 1
  rw [mem_absoluteValueValuationSubring_iff, (finitePlaceAbsoluteValueExtension F v).property x,
    HeightOneSpectrum.adicAbv_def]
  exact WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v)

/-- The original finite-place valuation ring maps into its chosen
valuation ring in the algebraic closure. -/
def finitePlaceValuationRingToAbsolute : A →+* V :=
  ((algebraMap F L).comp (A).subtype).codRestrict (V).toSubring fun x => by
    have h : (x : F) ∈ (V).comap (algebraMap F L) :=
      (finitePlaceAbsoluteValuationSubring_comap F v).symm ▸ x.property
    exact h

theorem finitePlaceValuationRingToAbsolute_isLocalHom :
    IsLocalHom (finitePlaceValuationRingToAbsolute F v) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
  have h : algebraMap F L (x : F) * (y : L) = 1 :=
    congrArg Subtype.val hy
  have hx₀ : (x : F) ≠ 0 := by
    intro hn
    rw [hn, map_zero, zero_mul] at h
    exact zero_ne_one h
  have hy' : (y : L) = algebraMap F L ((x : F)⁻¹) := by
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_right h
  have hmem : (x : F)⁻¹ ∈ A := by
    have h' : (x : F)⁻¹ ∈ (V).comap (algebraMap F L) := by
      change algebraMap F L ((x : F)⁻¹) ∈ V
      exact hy' ▸ y.property
    exact (congrArg (fun A' : ValuationSubring F => (x : F)⁻¹ ∈ A')
      (finitePlaceAbsoluteValuationSubring_comap F v)).mp h'
  exact isUnit_iff_exists_inv.mpr ⟨⟨(x : F)⁻¹, hmem⟩, Subtype.ext (mul_inv_cancel₀ hx₀)⟩

/-- The original decomposition automorphism on the valuation ring preserves
the base map and is the given automorphism on the ambient field. -/
theorem finitePlaceValuationRingToAbsolute_decomposition
    (σ : finitePlaceAbsoluteDecompositionGroup F v) :
    let δ := finitePlaceAbsoluteDecompositionValuationEquiv F v σ
    let τ := MulSemiringAction.toRingAut
      (RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup F V) V δ
    τ.toRingHom.comp (finitePlaceValuationRingToAbsolute F v) =
      finitePlaceValuationRingToAbsolute F v ∧
    σ.val.toRingHom.comp (V).subtype = (V).subtype.comp τ.toRingHom := by
  intro δ τ
  constructor
  · apply RingHom.ext
    intro x
    apply Subtype.ext
    change σ.val (algebraMap F L (x : F)) = algebraMap F L (x : F)
    exact σ.val.commutes (x : F)
  · apply RingHom.ext
    intro x
    rfl

end ClassFieldTower.Martinet.Shafarevich

noncomputable section

open NumberField IsDedekindDomain IsLocalRing
open scoped NumberField
open AlgebraicNumberTheory.Valuations HilbertRamification
open RamificationTheory.HilbertRamification.ValuationSubring
open ClassFieldTower.Martinet.Shafarevich

namespace AnabelianGeometry.WeightFiltration

/-- Equality transport between intermediate fields preserves the ambient element. -/
theorem intermediateField_equivOfEq_coe
    {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : IntermediateField K L} (h : A = B) (x : A) :
    (IntermediateField.equivOfEq h x : L) = (x : L) := by
  subst B
  rfl

variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

local notation "A" => Valuation.valuationSubring (HeightOneSpectrum.valuation F v)
local notation "V" => finitePlaceAbsoluteValuationSubring F v
local notation "L" => AlgebraicClosure F

/-- The residue field used for the original decomposition action is the
residue field of the original valuation ring at the finite place. -/
def finitePlaceBaseResidueEquivDecompositionResidue :
    ResidueField A ≃+* decompositionResidueField F V := by
  let v₀ := HeightOneSpectrum.adicAbv F v
  let h₀ : LubinTate.Valuations.NonarchimedeanAbsoluteValue v₀ :=
    (AbsoluteValue.isNonarchimedean_iff_bounded_nat v₀).1
      (HeightOneSpectrum.isNonarchimedean_adicAbv F v)
  let w := finitePlaceAbsoluteValueExtension F v
  let Z := absoluteValueDecompositionField F w.val
  let Z' := decompositionField F V
  let e := finitePlaceAbsoluteDecompositionValuationEquiv F v
  have hZ : Z = Z' := by
    ext x
    rw [mem_absoluteValueDecompositionField_iff, mem_decompositionField_iff]
    constructor
    · intro h σ hσ
      let d : decompositionGroup F V := ⟨σ, hσ⟩
      have hδ : ((e.symm d : finitePlaceAbsoluteDecompositionGroup F v) : L ≃ₐ[F] L) = σ := rfl
      exact hδ ▸ h (e.symm d) (e.symm d).property
    · intro h σ hσ
      let d : finitePlaceAbsoluteDecompositionGroup F v := ⟨σ, hσ⟩
      have hδ : ((e d : decompositionGroup F V) : L ≃ₐ[F] L) = σ := rfl
      exact hδ ▸ h (e d) (e d).property
  let eZ := IntermediateField.equivOfEq hZ
  have heZ (x : Z) : (eZ x : L) = (x : L) := intermediateField_equivOfEq_coe hZ x
  let C := decompositionField_baseValuationSubring v₀ h₀
  let C₁ := decompositionField_decompositionFieldValuationSubring v₀ w h₀
  let C₂ := decompositionFieldValuationSubring F V
  let eA : A ≃+* C := RingEquiv.restrict (RingEquiv.refl F) A C fun x => by
    change v.valuation F x ≤ 1 ↔ x ∈ absoluteValueValuationSubring v₀ h₀
    rw [mem_absoluteValueValuationSubring_iff, HeightOneSpectrum.adicAbv_def]
    exact (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v)).symm
  let eC : C₁ ≃+* C₂ := RingEquiv.restrict eZ.toRingEquiv C₁ C₂ fun x => by
    change (eZ x : L) ∈ V ↔ x ∈ C₁
    rw [heZ]
    change (x : L) ∈ absoluteValueValuationSubring w.val
        (finitePlaceAbsoluteValueExtension_nonarchimedean F v) ↔
      x ∈ absoluteValueValuationSubring _ _
    rw [mem_absoluteValueValuationSubring_iff, mem_absoluteValueValuationSubring_iff]
    rfl
  exact (ResidueField.mapEquiv eA).trans
    ((decompositionField_decompositionField_residueFieldEquiv v₀ (RayClass.adicAbv_isNontrivial v)
      w h₀).trans ((ResidueField.mapEquiv eC).trans (decompositionFieldResidueEquiv F V)))

end AnabelianGeometry.WeightFiltration
