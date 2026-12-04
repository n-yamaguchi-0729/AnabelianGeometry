/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Kummer.NativeOpenKummerFirstQuotient
public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionNeighborhoods
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverArithmeticLifts
public import Nyll.JacobianVarieties.Kummer.FiniteFieldRationalRootValue
public import Nyll.EtaleFundamentalGroups.Cohomology.GenericPointCharacterDetection
public import Nyll.GaloisCohomology.Topology.AlgebraicGaloisOrbits
public import Mathlib.Topology.Separation.Hausdorff

public import Nyll.ProCGroups.Topologies.QuotientMaps

/-!
# Finite Kummer evaluation of actual arithmetic sections

The prescribed open Kummer function gives a continuous character of the
original arithmetic first quotient, with values in the original finite-field
units. The character is constructed from its actual generic radicals. Generic
monodromy surjectivity and the native root comparison supply its descent.

For an actual section whose image lies in the original decomposition image
of a rational place, its Frobenius value is the original order-zero value of
the function. This is a statement about the specified section and quotient;
no quotient of raw section germs by geometric conjugacy is introduced.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale AlgebraicCurve SchemeTheory
open EtaleFundamentalGroups.Inertia ProCGroups.Abelian TopologicalSpace

namespace AnabelianGeometry.FiniteField.NativeKummer

attribute [local instance] normalizationCommAlgGaloisAction

section RootCharacter

variable (k F Ω : Type) [Field k] [Finite k] [Field F] [Field Ω]
  [Algebra k F] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
  [Algebra.IsIntegral F Ω] [TopologicalSpace kˣ]
  (u : Fˣ) (r : Ω) (hr : r ^ Nat.card kˣ = algebraMap F Ω (u : F))

include hr in
omit [Algebra.IsIntegral F Ω] [TopologicalSpace kˣ]
  [Algebra k F] [Algebra k Ω] [IsScalarTower k F Ω] in
private theorem finiteRoot_ne_zero : r ≠ 0 := by
  intro hzero
  rw [hzero, zero_pow (Nat.card_pos (α := kˣ)).ne'] at hr
  exact (u.isUnit.map (algebraMap F Ω)).ne_zero hr.symm

include hr in
omit [Algebra.IsIntegral F Ω] [TopologicalSpace kˣ]
  [Algebra k F] [IsScalarTower k F Ω] in
private theorem finiteRoot_existsUnique_scale (σ : Gal(Ω/F)) :
    ∃! a : kˣ, algebraMap k Ω (a : k) * r = σ r := by
  apply finiteField_rootScale k (algebraMap k Ω) r (σ r)
    (finiteRoot_ne_zero k F Ω u r hr)
  rw [← map_pow, hr, σ.commutes]

private def finiteRootValue (σ : Gal(Ω/F)) : kˣ :=
  (finiteRoot_existsUnique_scale k F Ω u r hr σ).exists.choose

omit [Algebra.IsIntegral F Ω] [TopologicalSpace kˣ]
  [Algebra k F] [IsScalarTower k F Ω] in
private theorem finiteRootValue_mul_root (σ : Gal(Ω/F)) :
    algebraMap k Ω (finiteRootValue k F Ω u r hr σ : k) * r = σ r :=
  (finiteRoot_existsUnique_scale k F Ω u r hr σ).exists.choose_spec

omit [Finite k] [Algebra.IsIntegral F Ω] [TopologicalSpace kˣ] in
private theorem finiteBaseScalar_fixed (σ : Gal(Ω/F)) (a : k) :
    σ (algebraMap k Ω a) = algebraMap k Ω a := by
  rw [IsScalarTower.algebraMap_apply k F Ω, σ.commutes]

private def finiteRootCharacter : Gal(Ω/F) →ₜ* kˣ where
  toFun := finiteRootValue k F Ω u r hr
  map_one' := by
    apply Units.ext
    apply (algebraMap k Ω).injective
    apply mul_right_cancel₀ (finiteRoot_ne_zero k F Ω u r hr)
    rw [Units.val_one, map_one, one_mul]
    exact finiteRootValue_mul_root k F Ω u r hr 1
  map_mul' σ τ := by
    apply Units.ext
    apply (algebraMap k Ω).injective
    apply mul_right_cancel₀ (finiteRoot_ne_zero k F Ω u r hr)
    calc
      _ = (σ * τ) r := finiteRootValue_mul_root k F Ω u r hr (σ * τ)
      _ = σ (algebraMap k Ω (finiteRootValue k F Ω u r hr τ : k) * r) :=
        congrArg σ (finiteRootValue_mul_root k F Ω u r hr τ).symm
      _ = algebraMap k Ω (finiteRootValue k F Ω u r hr τ : k) * σ r := by
        rw [map_mul, finiteBaseScalar_fixed k F Ω]
      _ = algebraMap k Ω (finiteRootValue k F Ω u r hr τ : k) *
          (algebraMap k Ω (finiteRootValue k F Ω u r hr σ : k) * r) :=
        congrArg (algebraMap k Ω (finiteRootValue k F Ω u r hr τ : k) * ·)
          (finiteRootValue_mul_root k F Ω u r hr σ).symm
      _ = _ := by
        rw [Units.val_mul, map_mul]
        ring
  continuous_toFun := by
    apply IsLocallyConstant.continuous
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro σ
    obtain ⟨V, hV, hσ, hconst⟩ :=
      (GaloisCohomology.isLocallyConstant_galois_apply (K := F) r).exists_open σ
    refine ⟨V, hV, hσ, ?_⟩
    intro τ hτ
    apply Units.ext
    apply (algebraMap k Ω).injective
    apply mul_right_cancel₀ (finiteRoot_ne_zero k F Ω u r hr)
    rw [finiteRootValue_mul_root, finiteRootValue_mul_root, hconst τ hτ]

private theorem finiteRootCharacter_mul_root (σ : Gal(Ω/F)) :
    algebraMap k Ω (finiteRootCharacter k F Ω u r hr σ : k) * r = σ r :=
  finiteRootValue_mul_root k F Ω u r hr σ

private theorem finiteRootCharacter_mul_any_root
    (r' : Ω) (hr' : r' ^ Nat.card kˣ = algebraMap F Ω (u : F))
    (σ : Gal(Ω/F)) :
    algebraMap k Ω (finiteRootCharacter k F Ω u r hr σ : k) * r' = σ r' := by
  obtain ⟨a, ha, -⟩ := finiteField_rootScale k (algebraMap k Ω) r r'
    (finiteRoot_ne_zero k F Ω u r hr) (hr.trans hr'.symm)
  rw [← ha, map_mul, finiteBaseScalar_fixed k F Ω,
    ← finiteRootCharacter_mul_root k F Ω u r hr σ]
  ring

omit [Algebra k F] [IsScalarTower k F Ω]
  [Algebra.IsIntegral F Ω] [TopologicalSpace kˣ] in
private theorem exists_finiteRoot [IsSepClosed Ω] :
    ∃ r : Ω, r ^ Nat.card kˣ = algebraMap F Ω (u : F) := by
  have : NeZero (Nat.card kˣ : Ω) := ⟨(finiteDegree_isUnit k Ω).ne_zero⟩
  exact IsSepClosed.exists_pow_nat_eq (algebraMap F Ω (u : F)) (Nat.card kˣ)

end RootCharacter

section OriginalOpenCurve

variable (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K]
  (M : CurveModel k K) (S : Set (Place k K))
  (w : Pic0.openKummerUnits k K S (finiteDegree k))
  {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [CompactSpace X]
  (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
  (hi : ∀ (y : X) (x : closedPoints M.C), x.val = j y → M.placeOfPoint x ∉ S)
  (Ω : Type) [Field Ω] [IsSepClosed Ω] [Algebra X.functionField Ω]
  [IsSepClosure X.functionField Ω] [Algebra k X.functionField] [Algebra k Ω]
  [IsScalarTower k X.functionField Ω] [TopologicalSpace kˣ]
  {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  (π : π₁ᵉᵗ(ξ X.functionField Ω ≫ X.fromSpecStalk (genericPoint X)) →ₜ* Γ)

local notation "F" => X.functionField
local notation "u" => openKummerFunctionUnit k K M S w j hj
local notation "qFirst" => MonoidHom.comp
  (ContinuousMonoidHom.toMonoidHom
    (arithmeticFirstMk (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π))))
  (ContinuousMonoidHom.toMonoidHom
    (fieldSourceAbsoluteGaloisHom F Ω (X.fromSpecStalk (genericPoint X))))

include hi in
/-- The actual generic Kummer root character descends continuously to the
original first quotient. Its value describes the action on every radical
of the original function, independent of the root used in its construction. -/
theorem exists_openKummerFirstCharacter :
    ∃ χ : ArithmeticFirstQuotient π.toMonoidHom.ker →ₜ* kˣ,
      ∀ (σ : Gal(Ω/F)) (r : Ω)
        (_ : r ^ Nat.card kˣ = algebraMap F Ω (u : F)),
        algebraMap k Ω (χ (qFirst σ) : k) * r = σ r := by
  obtain ⟨r, hr⟩ := exists_finiteRoot k F Ω u
  let c := finiteRootCharacter k F Ω u r hr
  let φ := fieldSourceAbsoluteGaloisHom F Ω (X.fromSpecStalk (genericPoint X))
  have hsurj : Function.Surjective φ := by
    intro g
    obtain ⟨σ, hσ⟩ := genericFieldAction_surjective X Ω g
    exact ⟨σ, (fieldSourceAbsoluteGaloisHom_apply_toAut
      (X.fromSpecStalk (genericPoint X)) σ).trans hσ⟩
  have hfixed (σ : Gal(Ω/F)) (hσ : qFirst σ = 1) : c σ = 1 := by
    have heq : arithmeticFirstMk π.toMonoidHom.ker (φ σ) =
        arithmeticFirstMk π.toMonoidHom.ker (φ 1) :=
      hσ.trans (map_one qFirst).symm
    have hroot := openKummer_root_eq_of_fieldSource_firstMk_eq
      k K M S w j hj hi Ω π σ 1 heq r hr
    apply Units.ext
    apply (algebraMap k Ω).injective
    apply mul_right_cancel₀ (finiteRoot_ne_zero k F Ω u r hr)
    rw [Units.val_one, map_one, one_mul]
    exact (finiteRootCharacter_mul_root k F Ω u r hr σ).trans hroot
  have hker : φ.toMonoidHom.ker ≤ c.toMonoidHom.ker := by
    intro σ hσ
    apply MonoidHom.mem_ker.mpr
    apply hfixed σ
    change arithmeticFirstMk π.toMonoidHom.ker (φ σ) = 1
    have hσ' : φ σ = 1 := MonoidHom.mem_ker.mp hσ
    exact (congrArg (arithmeticFirstMk π.toMonoidHom.ker) hσ').trans
      (map_one (arithmeticFirstMk π.toMonoidHom.ker))
  let d := φ.toMonoidHom.liftOfSurjective hsurj ⟨c.toMonoidHom, hker⟩
  have hd (σ : Gal(Ω/F)) : d (φ σ) = c σ :=
    φ.toMonoidHom.liftOfRightInverse_comp_apply
      (Function.surjInv hsurj) (Function.rightInverse_surjInv hsurj)
      ⟨c.toMonoidHom, hker⟩ σ
  have hdcont : Continuous d := by
    have hq : Topology.IsQuotientMap φ :=
      Topology.IsQuotientMap.of_surjective_continuous hsurj φ.continuous
    rw [hq.continuous_iff]
    have hcomp : d ∘ φ = c := funext hd
    rw [hcomp]
    exact c.continuous
  let d' : π₁ᵉᵗ(ξ F Ω ≫ X.fromSpecStalk (genericPoint X)) →ₜ* kˣ := ⟨d, hdcont⟩
  have hN : arithmeticFirstKernel π.toMonoidHom.ker ≤ d'.toMonoidHom.ker := by
    intro g hg
    obtain ⟨σ, rfl⟩ := hsurj g
    apply MonoidHom.mem_ker.mpr
    change d (φ σ) = 1
    rw [hd]
    exact hfixed σ ((QuotientGroup.eq_one_iff
      (N := arithmeticFirstKernel π.toMonoidHom.ker) (φ σ)).mpr hg)
  let χ := ProCGroups.QuotientGroup.liftₜ (arithmeticFirstKernel π.toMonoidHom.ker) d' hN
  refine ⟨χ, ?_⟩
  intro σ r' hr'
  change algebraMap k Ω (d (φ σ) : k) * r' = σ r'
  rw [hd]
  exact finiteRootCharacter_mul_any_root k F Ω u r hr r' hr' σ

/-- The finite scalar character constructed from the original open Kummer
cover and the original arithmetic first quotient. -/
def openKummerFirstCharacter : ArithmeticFirstQuotient π.toMonoidHom.ker →ₜ* kˣ :=
  (exists_openKummerFirstCharacter k K M S w j hj hi Ω π).choose

/-- Evaluating the descended character is the actual scalar by which the
given field automorphism moves any original generic radical. -/
theorem openKummerFirstCharacter_mul_root (σ : Gal(Ω/F)) (r : Ω)
    (hr : r ^ Nat.card kˣ = algebraMap F Ω (u : F)) :
    algebraMap k Ω (openKummerFirstCharacter k K M S w j hj hi Ω π
      (qFirst σ) : k) * r = σ r :=
  (exists_openKummerFirstCharacter k K M S w j hj hi Ω π).choose_spec σ r hr

variable [Fintype k]
  (κ : Type) [Field κ] [Algebra k κ] [Algebra κ Ω]
  [IsScalarTower k κ Ω] [IsAlgClosed κ] [Normal k κ]

/-- The character at an original Frobenius decomposition element is the
literal value of the function at the original rational place. -/
theorem openKummerFirstCharacter_frobenius_value
    (p : Place k F) (hp : p.IsRational)
    [Algebra p.toValuationSubring Ω] [IsScalarTower p.toValuationSubring F Ω]
    [IsScalarTower k p.toValuationSubring Ω]
    (Q : Ideal (normalizationCommAlgCat p.toValuationSubring Ω)) [Q.IsMaximal]
    (hu : p.ord (u : F) = 0)
    (d : normalizationDecompositionGroup p.toValuationSubring F Ω Q)
    (hd : (d.val.restrictScalars k).restrictNormal κ =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ) :
    openKummerFirstCharacter k K M S w j hj hi Ω π (qFirst d.val) =
      p.ordZeroValue hp u hu := by
  obtain ⟨r, hr⟩ := exists_finiteRoot k F Ω u
  exact (Place.ordZeroValue_eq_of_frobenius_rootScale k F κ Ω p hp Q u hu
    r hr d hd (openKummerFirstCharacter k K M S w j hj hi Ω π (qFirst d.val))
    (openKummerFirstCharacter_mul_root k K M S w j hj hi Ω π d.val r hr).symm).symm

end OriginalOpenCurve

section ArithmeticSections

variable (k K κ Ω : Type) [Field k] [Fintype k] [Field K] [Algebra k K]
  (M : CurveModel k K) (S : Set (Place k K))
  (w : Pic0.openKummerUnits k K S (finiteDegree k))
  {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [CompactSpace X]
  (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
  (hi : ∀ (y : X) (x : closedPoints M.C), x.val = j y → M.placeOfPoint x ∉ S)
  [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsAlgClosure k κ] [IsAlgClosed κ]
  [Field Ω] [IsSepClosed Ω] [Algebra X.functionField Ω]
  [IsSepClosure X.functionField Ω] [Algebra k X.functionField] [Algebra k Ω]
  [IsScalarTower k X.functionField Ω] [Algebra κ Ω] [IsScalarTower k κ Ω]
  [TopologicalSpace kˣ]

local notation "F" => X.functionField
local notation "u" => openKummerFunctionUnit k K M S w j hj
local notation "g" => X.fromSpecStalk (genericPoint X)
local notation "xi" => ξ F Ω ≫ g
local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ M.toBase) xi
local notation "qFirst" => MonoidHom.comp
  (ContinuousMonoidHom.toMonoidHom
    (arithmeticFirstMk (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π))))
  (ContinuousMonoidHom.toMonoidHom (fieldSourceAbsoluteGaloisHom F Ω g))

/-- The actual Frobenius value of a raw section in the original rational
decomposition image equals the original finite Kummer value. Membership
supplies the native decomposition lift; its arithmetic label is proved from
the original structural maps and the section equation. -/
theorem openKummerFirstCharacter_section_value
    (hbase : xi ≫ (j ≫ M.toBase) = ξ k Ω)
    (p : Place k F) (hp : p.IsRational)
    [Algebra p.toValuationSubring Ω] [IsScalarTower p.toValuationSubring F Ω]
    [IsScalarTower k p.toValuationSubring Ω]
    (Q : Ideal (normalizationCommAlgCat p.toValuationSubring Ω)) [Q.IsMaximal]
    (hu : p.ord (u : F) = 0)
    (s : ArithmeticSection (arithmeticFirstProjection π) ⊤)
    (hs : s.hom.toMonoidHom.range ≤
      ((qFirst).comp (normalizationDecompositionInclusion p.toValuationSubring F Ω Q)).range) :
    openKummerFirstCharacter k K M S w j hj hi Ω π
      (s.hom ⟨FiniteField.frobeniusAlgEquivOfAlgebraic k κ, trivial⟩) =
        p.ordZeroValue hp u hu := by
  let fr : (⊤ : OpenSubgroup Gal(κ/k)) :=
    ⟨FiniteField.frobeniusAlgEquivOfAlgebraic k κ, trivial⟩
  obtain ⟨d, hd⟩ := hs ⟨fr, rfl⟩
  have hlabel : (d.val.restrictScalars k).restrictNormal κ =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ := by
    have h := fieldSource_arithmetic_restriction_of_finite_base
      k F κ Ω (j ≫ M.toBase) g hbase d.val
    exact h.symm.trans
      ((congrArg (arithmeticFirstProjection π) hd).trans (s.over fr))
  exact (congrArg (openKummerFirstCharacter k K M S w j hj hi Ω π) hd.symm).trans
    (openKummerFirstCharacter_frobenius_value k K M S w j hj hi Ω π κ
      p hp Q hu d hlabel)

end ArithmeticSections

end AnabelianGeometry.FiniteField.NativeKummer
