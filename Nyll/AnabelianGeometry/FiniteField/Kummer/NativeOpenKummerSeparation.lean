/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Kummer.NativeOpenKummerFirstQuotient
public import Nyll.AnabelianGeometry.WeightFiltration.PrimeToCharInertia
public import Nyll.JacobianVarieties.Kummer.FiniteFieldRationalRootValue

/-!
# Values and full inertia in the original open Kummer cover

The same original generic radical detects both order-zero values at
rational places and divisibility of orders through full inertia. The
native first-quotient comparison is supplied by the actual normalized
open Kummer cover, including its boundary zeros and poles.
-/

@[expose] public section

universe u

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve SchemeTheory
open EtaleFundamentalGroups.Inertia ProCGroups.Abelian
open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace

namespace AnabelianGeometry.FiniteField.NativeKummer

attribute [local instance] normalizationCommAlgGaloisAction

variable (k K : Type u) [Field k] [Finite k] [Field K] [Algebra k K]
  (M : CurveModel k K) (S : Set (Place k K))
  (w : Pic0.openKummerUnits k K S (finiteDegree k))
  {X : Scheme.{u}} [IsIntegral X] [CompactSpace X]
  (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
  (hi : ∀ (y : X) (x : closedPoints M.C), x.val = j y → M.placeOfPoint x ∉ S)
  (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra X.functionField Ω]
  [IsSepClosure X.functionField Ω] [Algebra k X.functionField] [Algebra k Ω]
  [IsScalarTower k X.functionField Ω]
  {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  (π : π₁ᵉᵗ(ξ X.functionField Ω ≫ X.fromSpecStalk (genericPoint X)) →ₜ* Γ)

local notation "F" => X.functionField
local notation "unit" => openKummerFunctionUnit k K M S w j hj
local notation "qFirst" => MonoidHom.comp
  (ContinuousMonoidHom.toMonoidHom (arithmeticFirstMk π.toMonoidHom.ker))
  (ContinuousMonoidHom.toMonoidHom
    (fieldSourceAbsoluteGaloisHom F Ω (X.fromSpecStalk (genericPoint X))))

omit [CompactSpace X] [IsOpenImmersion j] [IsSepClosure X.functionField Ω]
  [Algebra k X.functionField] [IsScalarTower k X.functionField Ω] in
private theorem exists_openKummer_radical :
    ∃ β : Ω, β ≠ 0 ∧ β ^ Nat.card kˣ = algebraMap F Ω (unit : F) := by
  have : NeZero (Nat.card kˣ : Ω) := ⟨(by
    have hn : IsUnit (Nat.card kˣ : Ω) := finiteDegree_isUnit k Ω
    exact hn.ne_zero)⟩
  obtain ⟨β, hβ⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap F Ω (unit : F)) (Nat.card kˣ)
  refine ⟨β, ?_, hβ⟩
  intro hz
  rw [hz, zero_pow (Nat.card_pos (α := kˣ)).ne'] at hβ
  exact ((unit).isUnit.map (algebraMap F Ω)).ne_zero hβ.symm

private theorem finiteField_primitiveRoot :
    ∃ ζ : k, IsPrimitiveRoot ζ (Nat.card kˣ) := by
  obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := kˣ)
  exact ⟨a, IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr ha)⟩

include hi in
omit [IsScalarTower k X.functionField Ω] in
/-- Equal full native inertia images have the same divisibility test on
the order of the specified open Kummer function. -/
theorem openKummer_placeOrder_dvd_iff_of_firstInertiaImage_eq
    (p p' : Place k F)
    [Algebra p.toValuationSubring Ω] [IsScalarTower p.toValuationSubring F Ω]
    [IsScalarTower k p.toValuationSubring Ω]
    [Algebra p'.toValuationSubring Ω] [IsScalarTower p'.toValuationSubring F Ω]
    [IsScalarTower k p'.toValuationSubring Ω]
    (Q : Ideal (normalizationCommAlgCat p.toValuationSubring Ω)) [Q.IsMaximal]
    (Q' : Ideal (normalizationCommAlgCat p'.toValuationSubring Ω)) [Q'.IsMaximal]
    (hI : (Q.inertia Gal(Ω/F)).map qFirst = (Q'.inertia Gal(Ω/F)).map qFirst) :
    (Nat.card kˣ : ℤ) ∣ p.ord (unit : F) ↔ (Nat.card kˣ : ℤ) ∣ p'.ord (unit : F) := by
  obtain ⟨β, hβ, hpow⟩ := exists_openKummer_radical k K M S w j hj Ω
  have hp := placeInertia_fixes_radical_iff_dvd_of_isUnit k F Ω p Q
    (Nat.card kˣ) Nat.card_pos (finiteDegree_isUnit k k)
    (finiteField_primitiveRoot k) _ (Units.ne_zero unit) β hβ hpow
  have hp' := placeInertia_fixes_radical_iff_dvd_of_isUnit k F Ω p' Q'
    (Nat.card kˣ) Nat.card_pos (finiteDegree_isUnit k k)
    (finiteField_primitiveRoot k) _ (Units.ne_zero unit) β hβ hpow
  rw [← hp, ← hp']
  constructor
  · intro h τ
    have hm : qFirst τ.val ∈ (Q.inertia Gal(Ω/F)).map qFirst :=
      hI.symm ▸ (show qFirst τ.val ∈ (Q'.inertia Gal(Ω/F)).map qFirst
        from ⟨τ.val, τ.property, rfl⟩)
    obtain ⟨σ, hσ, heq⟩ := hm
    have he := openKummer_root_eq_of_fieldSource_firstMk_eq k K M S w j hj hi Ω π
      σ τ.val heq β hpow
    exact he.symm.trans (h ⟨σ, hσ⟩)
  · intro h σ
    have hm : qFirst σ.val ∈ (Q'.inertia Gal(Ω/F)).map qFirst :=
      hI ▸ (show qFirst σ.val ∈ (Q.inertia Gal(Ω/F)).map qFirst
        from ⟨σ.val, σ.property, rfl⟩)
    obtain ⟨τ, hτ, heq⟩ := hm
    have he := openKummer_root_eq_of_fieldSource_firstMk_eq k K M S w j hj hi Ω π
      τ σ.val heq β hpow
    exact he.symm.trans (h ⟨τ, hτ⟩)

include hi in
omit [IsScalarTower k X.functionField Ω] in
/-- Orders one and zero in the same original function distinguish the
full native first-quotient inertia images of two places. -/
theorem openKummer_firstInertiaImage_ne_of_orders
    (hcard : 1 < Nat.card kˣ) (p p' : Place k F)
    [Algebra p.toValuationSubring Ω] [IsScalarTower p.toValuationSubring F Ω]
    [IsScalarTower k p.toValuationSubring Ω]
    [Algebra p'.toValuationSubring Ω] [IsScalarTower p'.toValuationSubring F Ω]
    [IsScalarTower k p'.toValuationSubring Ω]
    (Q : Ideal (normalizationCommAlgCat p.toValuationSubring Ω)) [Q.IsMaximal]
    (Q' : Ideal (normalizationCommAlgCat p'.toValuationSubring Ω)) [Q'.IsMaximal]
    (hp : p.ord (unit : F) = 1) (hp' : p'.ord (unit : F) = 0) :
    (Q.inertia Gal(Ω/F)).map qFirst ≠ (Q'.inertia Gal(Ω/F)).map qFirst := by
  intro hI
  have hd := openKummer_placeOrder_dvd_iff_of_firstInertiaImage_eq
    k K M S w j hj hi Ω π p p' Q Q' hI
  rw [hp, hp'] at hd
  have hn : Nat.card kˣ = 1 :=
    Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (hd.mpr (dvd_zero _)))
  exact (ne_of_gt hcard) hn

variable [Fintype k]
  (κ : Type u) [Field κ] [Algebra k κ] [Algebra κ Ω]
  [IsScalarTower k κ Ω] [IsAlgClosed κ] [Normal k κ]

include hi in
/-- The actual first-quotient comparison forces equal rational values
of the specified function when the original Frobenius lifts match. -/
theorem openKummer_ordZeroValues_eq_of_firstMk_eq
    (p p' : Place k F) (hp : p.IsRational) (hp' : p'.IsRational)
    [Algebra p.toValuationSubring Ω] [IsScalarTower p.toValuationSubring F Ω]
    [IsScalarTower k p.toValuationSubring Ω]
    [Algebra p'.toValuationSubring Ω] [IsScalarTower p'.toValuationSubring F Ω]
    [IsScalarTower k p'.toValuationSubring Ω]
    (Q : Ideal (normalizationCommAlgCat p.toValuationSubring Ω)) [Q.IsMaximal]
    (Q' : Ideal (normalizationCommAlgCat p'.toValuationSubring Ω)) [Q'.IsMaximal]
    (hu : p.ord (unit : F) = 0) (hu' : p'.ord (unit : F) = 0)
    (d : normalizationDecompositionGroup p.toValuationSubring F Ω Q)
    (e : normalizationDecompositionGroup p'.toValuationSubring F Ω Q')
    (hd : (d.val.restrictScalars k).restrictNormal κ =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
    (he : (e.val.restrictScalars k).restrictNormal κ =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
    (heq : qFirst d.val = qFirst e.val) :
    p.ordZeroValue hp unit hu = p'.ordZeroValue hp' unit hu' := by
  obtain ⟨β, hβ, hpow⟩ := exists_openKummer_radical k K M S w j hj Ω
  have hdpow : β ^ Nat.card kˣ = (d.val β) ^ Nat.card kˣ := by
    rw [← map_pow, hpow, d.val.commutes]
  obtain ⟨a, ha, _⟩ := finiteField_rootScale k (algebraMap k Ω) β (d.val β) hβ hdpow
  have hroot := openKummer_root_eq_of_fieldSource_firstMk_eq k K M S w j hj hi Ω π
    d.val e.val heq β hpow
  exact (Place.ordZeroValue_eq_of_frobenius_rootScale k F κ Ω p hp Q unit hu
    β hpow d hd a ha.symm).trans
      (Place.ordZeroValue_eq_of_frobenius_rootScale k F κ Ω p' hp' Q' unit hu'
        β hpow e he a (hroot.symm.trans ha.symm)).symm

end AnabelianGeometry.FiniteField.NativeKummer
