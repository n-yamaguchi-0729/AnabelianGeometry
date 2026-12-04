module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.SourceTower
public import Nyll.AnabelianGeometry.FiniteField.Inertia.MarkedCuspRayUnits
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedRayTower
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison

/-! # Rational-support semilocal units and restriction of places -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

section OriginalNativeCuspRayUnits

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve

open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration

open AlgebraicCurve FunctionField.RayClass LocalClassFieldTheory

open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

open TopologicalSpace

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C₁ X₁ C₂ X₂ : Scheme}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral X₁] [IsNormalIntegral X₁]
  [IsLocallyNoetherian X₁] [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsLocallyNoetherian X₂] [CompactSpace X₂] [QuasiSeparatedSpace X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [GeometricallyIntegral c₁] [GeometricallyConnected c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₂] [GeometricallyConnected c₂]
  (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
  (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]

local notation "B₁" => GeometricBoundaryPoint k κ c₁ j₁

local notation "B₂" => GeometricBoundaryPoint k κ c₂ j₂

local notation "Y₁" => (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)

local notation "Y₂" => (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)

local notation "Ω₁" => SeparableClosure X₁.functionField

local notation "Ω₂" => SeparableClosure X₂.functionField

local notation "x₁" => X₁.genericExtensionMorphism Ω₁

local notation "x₂" => X₂.genericExtensionMorphism Ω₂

local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁

local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂

open scoped BigOperators

/-- At a split native constant stage, the original cusp map and the ray
isomorphism determine the rational-place correspondence and the semilocal functions. -/
@[expose] def NativeRationalSupportSemilocalRealization
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (τ : B₁ ≃ B₂) : Prop :=
  let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
  let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
  ∀ (E : IntermediateField k κ) [FiniteDimensional k E],
    have _ : Finite E := Module.finite_of_finite k
    have _ : IsAlgClosure E κ :=
      ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
    have _ : IsSepClosure E κ :=
      ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
    have _ : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
      constantField_specMap_isFiniteEtale k E
    let WE₁ := (pullback (j₁ ≫ c₁)).obj (originalConstantFieldCover k E)
    let WE₂ := (pullback (j₂ ≫ c₂)).obj (originalConstantFieldCover k E)
    let cE₁ := constantBaseChangeCompactificationStructure k E c₁
    let cE₂ := constantBaseChangeCompactificationStructure k E c₂
    let jE₁ := constantBaseChangeOpen k E c₁ j₁
    let jE₂ := constantBaseChangeOpen k E c₂ j₂
    let _ : Algebra E WE₁.left.functionField :=
      (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E WE₂.left.functionField :=
      (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    let pE₁ := WE₁.left.fromSpecStalk (genericPoint WE₁.left)
    let pE₂ := WE₂.left.fromSpecStalk (genericPoint WE₂.left)
    have hpE₁ : pE₁ ≫ (jE₁ ≫ cE₁) =
        Spec.map (CommRingCat.ofHom (algebraMap E WE₁.left.functionField)) :=
      fromSpecStalk_genericPoint_comp_base (jE₁ ≫ cE₁)
    have hpE₂ : pE₂ ≫ (jE₂ ≫ cE₂) =
        Spec.map (CommRingCat.ofHom (algebraMap E WE₂.left.functionField)) :=
      fromSpecStalk_genericPoint_comp_base (jE₂ ≫ cE₂)
    let A₁ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₁ ≫ cE₁) pE₁ hpE₁
    let A₂ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₂ ≫ cE₂) pE₂ hpE₂
    let _ : Algebra (RatFunc E) WE₁.left.functionField := A₁.val
    let _ : Algebra (RatFunc E) WE₂.left.functionField := A₂.val
    have _ : IsScalarTower E (RatFunc E) WE₁.left.functionField := A₁.property.1
    have _ : IsScalarTower E (RatFunc E) WE₂.left.functionField := A₂.property.1
    have _ : FunctionField E WE₁.left.functionField := A₁.property.2.1
    have _ : FunctionField E WE₂.left.functionField := A₂.property.2.1
    have _ : HasPrincipalDivisors E WE₁.left.functionField :=
      CurveModel.genericFieldSource_hasPrincipalDivisors (jE₁ ≫ cE₁) pE₁ hpE₁
    have _ : HasPrincipalDivisors E WE₂.left.functionField :=
      CurveModel.genericFieldSource_hasPrincipalDivisors (jE₂ ≫ cE₂) pE₂ hpE₂
    have _ : IsCurveOver E WE₁.left.functionField :=
      FunctionField.isCurveOver E WE₁.left.functionField
    have _ : IsCurveOver E WE₂.left.functionField :=
      FunctionField.isCurveOver E WE₂.left.functionField
    have _ : Algebra.EssFiniteType E WE₁.left.functionField :=
      FunctionField.essFiniteType E WE₁.left.functionField
    have _ : Algebra.EssFiniteType E WE₂.left.functionField :=
      FunctionField.essFiniteType E WE₂.left.functionField
    let m₁ := Inertia.openSourceBoundaryModulus cE₁ jE₁
    let m₂ := Inertia.openSourceBoundaryModulus cE₂ jE₂
    let v₁ := fun s : B₁ => constantCoverGeometricPlaceRestrict k κ E c₁ j₁
      (originalGeometricBoundaryEquiv k κ c₁ j₁ s).val
    let v₂ := fun s : B₂ => constantCoverGeometricPlaceRestrict k κ E c₂ j₂
      (originalGeometricBoundaryEquiv k κ c₂ j₂ s).val
    let ρ := (constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ).toMulEquiv
    let S := rationalPlaceSupport E WE₁.left.functionField
    ∀ (_ : ∀ v : Place k X₁.functionField,
        v ∈ Inertia.openSourceBoundaryPlaces c₁ j₁ → v.deg ∣ Module.finrank k E)
      (_ : ∀ v : Place k X₂.functionField,
        v ∈ Inertia.openSourceBoundaryPlaces c₂ j₂ → v.deg ∣ Module.finrank k E),
    ∃ (places : RationalSupportPlaceMatch m₁ m₂ ρ τ v₁ v₂)
      (units : RationalSupportSemilocalMatch m₁ m₂ places.equiv ρ),
      ∀ (u : semilocalUnitsWithDivisorSupport m₁ S) (v : S)
        (_ : m₁ v.val = 1) (_ : m₂ (places.equiv v).val = 1),
        v.val.HasValue (u.val : WE₁.left.functionField) 1 ↔
          (places.equiv v).val.HasValue ((units.equiv u).val : WE₂.left.functionField) 1

/-- The actual indexing and degree of a split boundary support. -/
structure SplitBoundarySupport (B E K : Type) [Field E] [Field K] [Algebra E K]
    (m : FunctionField.RayClass.Modulus E K) (restrict : B → Place E K) where
  /-- The original cusp labels index exactly the boundary support. -/
  equiv : B ≃ m.support
  /-- Each labelled place is its literal restriction from the geometric curve. -/
  equiv_apply (s : B) : (equiv s).val = restrict s
  /-- All places of the split support have degree one. -/
  degree_one (v : m.support) : v.val.deg = 1

/-- The split native boundary support is indexed by the original geometric cusps.
Its points are the actual restrictions, and every member has degree one. -/
def constantCoverBoundarySupport_of_degree_dvd
    (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
    [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
    (E : IntermediateField k κ) [FiniteDimensional k E] [IsFiniteEtale (Spec.algebraMap k E)]
    {C X : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsIntegral X] [IsNormalIntegral X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] [GeometricallyConnected c]
    (j : X ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)] :
    let _ : Finite E := Module.finite_of_finite k
    let W := (pullback (j ≫ c)).obj (originalConstantFieldCover k E)
    let cE := constantBaseChangeCompactificationStructure k E c
    let jE := constantBaseChangeOpen k E c j
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra E W.left.functionField := (baseToFunctionField (jE ≫ cE)).toAlgebra
    (∀ v : Place k X.functionField, v ∈ Inertia.openSourceBoundaryPlaces c j →
      v.deg ∣ Module.finrank k E) →
    let m := Inertia.openSourceBoundaryModulus cE jE
    SplitBoundarySupport (GeometricBoundaryPoint k κ c j) E W.left.functionField m
      (fun s => constantCoverGeometricPlaceRestrict k κ E c j
        (originalGeometricBoundaryEquiv k κ c j s).val) := by
  intro finiteE W cE jE originalCoefficient coefficient hsplit m
  classical
  let marking := (tameCuspMarking k κ c j).toTameGenericMarking
  let comparison := TameGenericMarking.exists_constantCoverBoundaryPlaceEquiv_of_degree_dvd
    k κ E c j marking hsplit
  let e := comparison.choose
  have he := comparison.choose_spec.1
  have hr := comparison.choose_spec.2
  let boundary : m.support ≃ Inertia.openSourceBoundaryPlaces cE jE :=
    Equiv.subtypeEquivRight fun v =>
      Finsupp.mem_support_iff.trans
        ((not_congr (Inertia.openSourceBoundaryModulus_eq_zero_iff cE jE v)).trans not_not)
  refine ⟨e.trans boundary.symm, ?_, ?_⟩
  · intro s
    exact he s
  · intro v
    exact (v.val.isRational_iff_deg_eq_one).mp (hr (boundary v))

omit [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂] in
/-- Construct the semilocal comparison using the cusp map and its native ray units. -/
private theorem nativeRationalSupportSemilocal_of_cuspRayUnits
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr : 3 ≤ Nat.card B₁)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (τ : B₁ ≃ B₂) (hUnits : NativeCuspRayUnitsMatch k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ) :
    NativeRationalSupportSemilocalRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ := by
  unfold NativeRationalSupportSemilocalRealization
  intro sourceCoefficient₁ sourceCoefficient₂ E finiteConstants finiteE algebraicClosure
    separableClosure constantEtale
    WE₁ WE₂ cE₁ cE₂ jE₁ jE₂ coefficient₁ coefficient₂ pE₁ pE₂ hpE₁ hpE₂ A₁ A₂
    rational₁ rational₂ tower₁ tower₂ functionField₁ functionField₂ principal₁ principal₂
    curve₁ curve₂ finiteType₁ finiteType₂ m₁ m₂ v₁ v₂ ρ S hd₁ hd₂
  let T := rationalPlaceSupport E WE₂.left.functionField
  classical
  let boundary₁ := constantCoverBoundarySupport_of_degree_dvd k κ E c₁ j₁ hd₁
  let boundary₂ := constantCoverBoundarySupport_of_degree_dvd k κ E c₂ j₂ hd₂
  let e₁ := boundary₁.equiv
  let e₂ := boundary₂.equiv
  have hb₁ := boundary₁.equiv_apply
  have hb₂ := boundary₂.equiv_apply
  have hs₁ := boundary₁.degree_one
  have hs₂ := boundary₂.degree_one
  let b : m₁.support ≃ m₂.support := e₁.symm.trans (τ.trans e₂)
  have hv₁ (s : B₁) : (v₁ s).IsRational :=
    Eq.mp (congrArg (fun P : Place E WE₁.left.functionField => P.IsRational) (hb₁ s))
      ((e₁ s).val.isRational_iff_deg_eq_one.mpr (hs₁ (e₁ s)))
  have hv₂ (s : B₂) : (v₂ s).IsRational :=
    Eq.mp (congrArg (fun P : Place E WE₂.left.functionField => P.IsRational) (hb₂ s))
      ((e₂ s).val.isRational_iff_deg_eq_one.mpr (hs₂ (e₂ s)))
  have hcard₁ : 1 < m₁.support.card := by
    have he : Nat.card B₁ = m₁.support.card :=
      (Nat.card_congr e₁).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])
    exact lt_of_lt_of_le (by decide : 1 < 3) (he ▸ hr)
  have hthree₂ : 3 ≤ Nat.card B₂ := (Nat.card_congr τ) ▸ hr
  obtain ⟨ℓ, hℓ, hℓprime, hℓunit⟩ := hprime
  have : Fact ℓ.Prime := ⟨hℓprime⟩
  have hℓp : ℓ ≠ ringChar k := by
    intro h
    apply hℓunit.ne_zero
    exact (congrArg (fun n : ℕ => (n : k)) h).trans (CharP.cast_eq_zero k (ringChar k))
  let i := constantCoverRayRationalPlaceEquiv k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
    hr hthree₂ ℓ (ringChar k) hℓ hℓp
  have hfrob (v : {v : Place E WE₁.left.functionField // m₁ v = 0 ∧ v.deg = 1}) :
      ρ (arithmeticRayFrobenius m₁ v.val v.property.1) =
      arithmeticRayFrobenius m₂ (i v).val (i v).property.1 :=
    (constantCoverRayRationalPlaceEquiv_frobenius k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
      hr hthree₂ ℓ (ringChar k) hℓ hℓp v).symm
  have himage (v : m₁.support) :
      ((localRayFactorUnits m₁ v.val).map (localRayAbsoluteArtin m₁ v.val)).map
          ρ.toMonoidHom =
        (localRayFactorUnits m₂ (b v).val).map (localRayAbsoluteArtin m₂ (b v).val) := by
    let s := e₁.symm v
    have hs : v.val = v₁ s :=
      (congrArg Subtype.val (e₁.apply_symm_apply v)).symm.trans (hb₁ s)
    have ht : (b v).val = v₂ (τ s) := hb₂ (τ s)
    let units₁ (q : Place E WE₁.left.functionField) :=
      ((localRayFactorUnits m₁ q).map (localRayAbsoluteArtin m₁ q)).map ρ.toMonoidHom
    let units₂ (q : Place E WE₂.left.functionField) :=
      (localRayFactorUnits m₂ q).map (localRayAbsoluteArtin m₂ q)
    have h : units₁ (v₁ s) = units₂ (v₂ (τ s)) := hUnits E hv₁ hv₂ s
    exact (congrArg units₁ hs).trans (h.trans (congrArg units₂ ht).symm)
  let e : S ≃ T := rationalSupportPlaceEquiv m₁ m₂ hs₁ hs₂ b i
  let hzero : ∀ v : S, m₁ v.val = 0 ↔ m₂ (e v).val = 0 :=
    rationalSupportPlaceEquiv_zero_iff m₁ m₂ hs₁ hs₂ b i
  have hsemilocal := exists_rationalSupportSemilocalEquiv_of_ray
    m₁ m₂ hs₁ hs₂ b i ρ hcard₁ hfrob himage
  unfold RationalSupportSemilocalComparison at hsemilocal
  obtain ⟨ε, horder, hartin, hvalue⟩ := hsemilocal
  refine ⟨⟨e, hzero, ?_, ?_⟩, ⟨ε, horder, hartin⟩, hvalue⟩
  · intro s hs
    have hboundary : m₁ (v₁ s) ≠ 0 :=
      Eq.mp (congrArg (fun P : Place E WE₁.left.functionField => m₁ P ≠ 0) (hb₁ s))
        (Finsupp.mem_support_iff.mp (e₁ s).property)
    let point : m₁.support := ⟨v₁ s, Finsupp.mem_support_iff.mpr hboundary⟩
    have he : point = e₁ s := Subtype.ext (hb₁ s).symm
    let v : S := ⟨v₁ s, hs⟩
    have hAtBoundary := rationalSupportPlaceEquiv_boundary m₁ m₂ hs₁ hs₂ b i v hboundary
    calc
      (e v).val = (b point).val := hAtBoundary
      _ = (b (e₁ s)).val := congrArg (fun v : m₁.support => (b v).val) he
      _ = (e₂ (τ s)).val := congrArg (fun q => (e₂ (τ q)).val) (e₁.symm_apply_apply s)
      _ = v₂ (τ s) := hb₂ (τ s)
  · intro v hv
    let point := (⟨v.val, hv, (mem_rationalPlaceSupport E WE₁.left.functionField v.val).mp
      v.property⟩ : {q : Place E WE₁.left.functionField // m₁ q = 0 ∧ q.deg = 1})
    have h := hfrob point
    have heval := rationalSupportPlaceEquiv_interior m₁ m₂ hs₁ hs₂ b i v hv
    let left : {q : Place E WE₂.left.functionField // m₂ q = 0} := ⟨(e v).val, (hzero v).mp hv⟩
    let right : {q : Place E WE₂.left.functionField // m₂ q = 0} :=
      ⟨(i point).val, (i point).property.1⟩
    let frobenius (q : {q : Place E WE₂.left.functionField // m₂ q = 0}) :=
      arithmeticRayFrobenius m₂ q.val q.property
    have hpoint : left = right := Subtype.ext heval
    exact h.trans (congrArg frobenius hpoint).symm

/-- For one fixed original cusp bijection and every split native constant
stage, the same original mixed isomorphism produces the actual rational-place
correspondence and an equivalence of the original rationally supported
semilocal functions. Neither a function map nor a local-unit map is an input. -/
theorem exists_original_native_rationalSupportSemilocalEquiv
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr : 3 ≤ Nat.card B₁)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a) :
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    let _ : MulAction Gal(κ/k) B₁ := geometricBoundaryAction k κ c₁ j₁
    let _ : MulAction Gal(κ/k) B₂ := geometricBoundaryAction k κ c₂ j₂
    ∃ τ : B₁ ≃ B₂, (∀ (γ : Gal(κ/k)) s, τ (γ • s) = γ • τ s) ∧
      NativeRationalSupportSemilocalRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ := by
  intro originalCoefficient₁ originalCoefficient₂ action₁ action₂
  obtain ⟨τ, hτ, _⟩ := existsUnique_original_cuspInertiaBijection_nativeRayUnits
    k κ c₁ c₂ j₁ j₂ sigma hprime hr Φ hΦ
  refine ⟨τ, hτ.2.1, ?_⟩
  exact nativeRationalSupportSemilocal_of_cuspRayUnits
    k κ c₁ c₂ j₁ j₂ sigma hprime hr Φ hΦ τ hτ.2.2

/-- Arithmetic ray Frobenius only depends on the given interior place. -/
private theorem arithmeticRayFrobenius_of_place_eq
    {E K : Type*} [Field E] [Field K] [Finite E] [Algebra E K] [Algebra (RatFunc E) K]
    [IsScalarTower E (RatFunc E) K] [FunctionField E K] [HasPrincipalDivisors E K]
    (m : FunctionField.RayClass.Modulus E K) {v w : Place E K}
    (hv : m v = 0) (hw : m w = 0) (h : v = w) :
    arithmeticRayFrobenius m v hv = arithmeticRayFrobenius m w hw := by
  subst w
  rfl

/-- Compatibility of the two native rational-place correspondences with
restriction along an inclusion of finite constant covers. -/
@[expose] def NativeRationalPlaceRestriction
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (E F : IntermediateField k κ) [FiniteDimensional k E] [FiniteDimensional k F]
    (hEF : E ≤ F) (τ : B₁ ≃ B₂) : Prop :=
  have _ : Finite E := Module.finite_of_finite k
  have _ : Finite F := Module.finite_of_finite k
  have _ : IsAlgClosure E κ := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  have _ : IsAlgClosure F κ := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) F⟩
  have _ : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have _ : IsSepClosure F κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k F κ⟩
  have _ : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  have _ : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F))) :=
    constantField_specMap_isFiniteEtale k F
  let cE₁ := constantBaseChangeCompactificationStructure k E c₁
  let cE₂ := constantBaseChangeCompactificationStructure k E c₂
  let cF₁ := constantBaseChangeCompactificationStructure k F c₁
  let cF₂ := constantBaseChangeCompactificationStructure k F c₂
  let jE₁ := constantBaseChangeOpen k E c₁ j₁
  let jE₂ := constantBaseChangeOpen k E c₂ j₂
  let jF₁ := constantBaseChangeOpen k F c₁ j₁
  let jF₂ := constantBaseChangeOpen k F c₂ j₂
  let KE₁ := ((pullback (j₁ ≫ c₁)).obj (originalConstantFieldCover k E)).left.functionField
  let KE₂ := ((pullback (j₂ ≫ c₂)).obj (originalConstantFieldCover k E)).left.functionField
  let KF₁ := ((pullback (j₁ ≫ c₁)).obj (originalConstantFieldCover k F)).left.functionField
  let KF₂ := ((pullback (j₂ ≫ c₂)).obj (originalConstantFieldCover k F)).left.functionField
  let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
  let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
  let _ : Algebra F KF₁ := (baseToFunctionField (jF₁ ≫ cF₁)).toAlgebra
  let _ : Algebra F KF₂ := (baseToFunctionField (jF₂ ≫ cF₂)).toAlgebra
  ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
    [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
    [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
    [FunctionField E KE₂] [HasPrincipalDivisors E KE₂]
    [Algebra (RatFunc F) KF₁] [IsScalarTower F (RatFunc F) KF₁]
    [FunctionField F KF₁] [HasPrincipalDivisors F KF₁]
    [Algebra (RatFunc F) KF₂] [IsScalarTower F (RatFunc F) KF₂]
    [FunctionField F KF₂] [HasPrincipalDivisors F KF₂],
  have _ : IsCurveOver E KE₁ := FunctionField.isCurveOver E KE₁
  have _ : IsCurveOver E KE₂ := FunctionField.isCurveOver E KE₂
  have _ : IsCurveOver F KF₁ := FunctionField.isCurveOver F KF₁
  have _ : IsCurveOver F KF₂ := FunctionField.isCurveOver F KF₂
  have _ : Algebra.EssFiniteType E KE₁ := FunctionField.essFiniteType E KE₁
  have _ : Algebra.EssFiniteType E KE₂ := FunctionField.essFiniteType E KE₂
  have _ : Algebra.EssFiniteType F KF₁ := FunctionField.essFiniteType F KF₁
  have _ : Algebra.EssFiniteType F KF₂ := FunctionField.essFiniteType F KF₂
  let m₁ := Inertia.openSourceBoundaryModulus cE₁ jE₁
  let m₂ := Inertia.openSourceBoundaryModulus cE₂ jE₂
  let n₁ := Inertia.openSourceBoundaryModulus cF₁ jF₁
  let n₂ := Inertia.openSourceBoundaryModulus cF₂ jF₂
  let S₁ := rationalPlaceSupport E KE₁
  let T₁ := rationalPlaceSupport F KF₁
  let vE₁ := fun s : B₁ => constantCoverGeometricPlaceRestrict k κ E c₁ j₁
    (originalGeometricBoundaryEquiv k κ c₁ j₁ s).val
  let vE₂ := fun s : B₂ => constantCoverGeometricPlaceRestrict k κ E c₂ j₂
    (originalGeometricBoundaryEquiv k κ c₂ j₂ s).val
  let vF₁ := fun s : B₁ => constantCoverGeometricPlaceRestrict k κ F c₁ j₁
    (originalGeometricBoundaryEquiv k κ c₁ j₁ s).val
  let vF₂ := fun s : B₂ => constantCoverGeometricPlaceRestrict k κ F c₂ j₂
    (originalGeometricBoundaryEquiv k κ c₂ j₂ s).val
  let ρ := constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  let σ := constantCoverRayEquivOfMarked k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  let sourceTower₁ := constantCoverSourceTower k κ E F hEF c₁ j₁
  let sourceTower₂ := constantCoverSourceTower k κ E F hEF c₂ j₂
  let _ : Algebra E F := sourceTower₁.constants
  let _ : Algebra KE₁ KF₁ := sourceTower₁.functionFields
  let _ : Algebra E KF₁ := sourceTower₁.smallerConstants
  have _ : IsScalarTower E F KF₁ := sourceTower₁.coefficientTower
  have _ : IsScalarTower E KE₁ KF₁ := sourceTower₁.functionFieldTower
  have _ : FiniteDimensional KE₁ KF₁ := sourceTower₁.finiteFunctionFields
  let _ : Algebra KE₂ KF₂ := sourceTower₂.functionFields
  let _ : Algebra E KF₂ := sourceTower₂.smallerConstants
  have _ : IsScalarTower E F KF₂ := sourceTower₂.coefficientTower
  have _ : IsScalarTower E KE₂ KF₂ := sourceTower₂.functionFieldTower
  have _ : FiniteDimensional KE₂ KF₂ := sourceTower₂.finiteFunctionFields
  ∀ (lower : RationalSupportPlaceMatch m₁ m₂ ρ.toMulEquiv τ vE₁ vE₂)
    (upper : RationalSupportPlaceMatch n₁ n₂ σ.toMulEquiv τ vF₁ vF₂)
    (_hdegree : (1 : ℤ) < ∑ P ∈ n₂.support, (P.deg : ℤ))
    (v : S₁) (w : T₁),
    (w.val.forgetConstants (K := E)).restrict KE₁ = v.val →
      ((upper.equiv w).val.forgetConstants (K := E)).restrict KE₂ = (lower.equiv v).val

omit [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂] in
/-- The original rational place maps commute through native inclusions.
Interior places use the same original Frobenius and transfer square; boundary
places use the single original cusp bijection and literal geometric restriction.
No place-coherence premise is introduced. -/
theorem original_native_rationalPlaceEquiv_restrict
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (E F : IntermediateField k κ) [FiniteDimensional k E] [FiniteDimensional k F]
    (hEF : E ≤ F) (τ : B₁ ≃ B₂) :
    NativeRationalPlaceRestriction k κ c₁ c₂ j₁ j₂ sigma Φ hΦ E F hEF τ := by
  unfold NativeRationalPlaceRestriction
  intro finiteE finiteF closureE closureF separableE separableF etaleE etaleF
    cE₁ cE₂ cF₁ cF₂ jE₁ jE₂ jF₁ jF₂ KE₁ KE₂ KF₁ KF₂
    coefficientE₁ coefficientE₂ coefficientF₁ coefficientF₂
    rationalE₁ towerE₁ functionFieldE₁ principalE₁
    rationalE₂ towerE₂ functionFieldE₂ principalE₂
    rationalF₁ towerF₁ functionFieldF₁ principalF₁
    rationalF₂ towerF₂ functionFieldF₂ principalF₂
    curveE₁ curveE₂ curveF₁ curveF₂ finiteTypeE₁ finiteTypeE₂ finiteTypeF₁ finiteTypeF₂
    m₁ m₂ n₁ n₂ S₁ T₁ vE₁ vE₂ vF₁ vF₂ ρ σ sourceTower₁ sourceTower₂ constantAlgebra
    fieldAlgebra₁ groundAlgebra₁ coefficientTower₁ fieldTower₁ finiteField₁
    fieldAlgebra₂ groundAlgebra₂ coefficientTower₂ fieldTower₂ finiteField₂
    lower upper hdegree v w hvw
  let e := lower.equiv
  let f := upper.equiv
  have hz := lower.zero_iff
  have hz' := upper.zero_iff
  have hE := lower.frobenius
  have hF := upper.frobenius
  have hτE := lower.cusp
  have hτF := upper.cusp
  have : IsScalarTower k E F := sourceTower₁.baseTower
  have : FiniteDimensional E F := sourceTower₁.finiteConstants
  have hrat : ((w.val.forgetConstants (K := E)).restrict KE₁).IsRational := by
    rw [hvw]
    exact (v.val.isRational_iff_deg_eq_one).mpr
      ((mem_rationalPlaceSupport E KE₁ v.val).mp v.property)
  by_cases hv : m₁ v.val = 0
  · have hmod₁ := constantCoverSourceTower_boundaryModulus_apply k κ E F hEF c₁ j₁ w.val
    have hrestrict₁ : sourceTower₁.restrictPlace w.val = v.val := hvw
    have hw : n₁ w.val = 0 := hmod₁.trans ((congrArg m₁ hrestrict₁).trans hv)
    let target := (e v).val
    have htarget : target.IsRational := target.isRational_iff_deg_eq_one.mpr
      ((mem_rationalPlaceSupport E KE₂ target).mp (e v).property)
    have hlift := constantCoverSourceTower_existsUnique_rationalPlace_above k κ E F hEF c₂ j₂
      target htarget
    obtain ⟨z, hzr, hzrat⟩ := hlift.exists
    have hmod₂ := constantCoverSourceTower_boundaryModulus_apply k κ E F hEF c₂ j₂ z
    have hz₀ : n₂ z = 0 := hmod₂.trans ((congrArg m₂ hzr).trans ((hz v).mp hv))
    have hzr' : (z.forgetConstants (K := E)).restrict KE₂ = (e v).val := hzr
    have hzrational : ((z.forgetConstants (K := E)).restrict KE₂).IsRational :=
      Eq.mp (congrArg (fun q : Place E KE₂ => q.IsRational) hzr'.symm) htarget
    let t₁ := constantCoverRayTransfer k κ E c₁ j₁ Ω₁ F hEF
    let t₂ := constantCoverRayTransfer k κ E c₂ j₂ Ω₂ F hEF
    have hv₀ := (congrArg m₁ hvw).trans hv
    have hz₁ := (congrArg m₂ hzr').trans ((hz v).mp hv)
    have htransfer₁ := constantCoverRayTransfer_arithmeticFrobenius k κ E F hEF c₁ j₁ Ω₁
      w.val hw hrat
    have htransfer₂ := constantCoverRayTransfer_arithmeticFrobenius k κ E F hEF c₂ j₂ Ω₂
      z hz₀ hzrational
    have ht₁ : t₁ (arithmeticRayFrobenius m₁ v.val hv) =
        arithmeticRayFrobenius n₁ w.val hw :=
      (congrArg t₁ (arithmeticRayFrobenius_of_place_eq m₁ hv hv₀ hvw.symm)).trans htransfer₁
    have ht₂ : t₂ (arithmeticRayFrobenius m₂ (e v).val ((hz v).mp hv)) =
        arithmeticRayFrobenius n₂ z hz₀ :=
      (congrArg t₂ (arithmeticRayFrobenius_of_place_eq m₂ ((hz v).mp hv) hz₁ hzr'.symm)).trans
        htransfer₂
    have hsymbols : arithmeticRayFrobenius n₂ (f w).val ((hz' w).mp hw) =
        arithmeticRayFrobenius n₂ z hz₀ := calc
      _ = σ (arithmeticRayFrobenius n₁ w.val hw) := (hF w hw).symm
      _ = σ (t₁ (arithmeticRayFrobenius m₁ v.val hv)) := congrArg σ ht₁.symm
      _ = t₂ (ρ (arithmeticRayFrobenius m₁ v.val hv)) :=
        constantCoverRayEquivOfMarked_transfer k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
          F hEF (arithmeticRayFrobenius m₁ v.val hv)
      _ = t₂ (arithmeticRayFrobenius m₂ (e v).val ((hz v).mp hv)) := congrArg t₂ (hE v hv)
      _ = arithmeticRayFrobenius n₂ z hz₀ := ht₂
    have hdeg : (z.deg : ℤ) < ∑ P ∈ n₂.support, (P.deg : ℤ) := by
      rw [(z.isRational_iff_deg_eq_one).mp hzrat]
      exact hdegree
    have heq : (f w).val = z := eq_of_arithmeticRayFrobenius_eq_of_support_degree
      n₂ (f w).val z ((hz' w).mp hw) hz₀ hdeg hsymbols
    exact (congrArg (fun P : Place F KF₂ =>
      (P.forgetConstants (K := E)).restrict KE₂) heq).trans hzr'
  · obtain ⟨W, hW, _⟩ := constantCoverGeometricPlaceRestrict_fiber k κ F c₁ j₁ w.val
    have hWE : constantCoverGeometricPlaceRestrict k κ E c₁ j₁ W = v.val := by
      apply Place.ext
      exact (constantCoverGeometricPlaceRestrict_inclusion k κ E c₁ j₁ F hEF W).symm.trans
        ((congrArg (fun P : Place F KF₁ =>
          P.toValuationSubring.comap (algebraMap KE₁ KF₁)) hW).trans
          (congrArg Place.toValuationSubring hvw))
    have hboundary : v.val ∈ Inertia.openSourceBoundaryPlaces cE₁ jE₁ := by
      by_contra h
      exact hv ((Inertia.openSourceBoundaryModulus_eq_zero_iff cE₁ jE₁ v.val).mpr h)
    let M₁ := tameCuspMarking k κ c₁ j₁
    have hWboundary : W ∈ (originalGeometricOpenPairModel k κ c₁ j₁).openBoundaryPlaces
        (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁) :=
      (TameGenericMarking.constantCoverGeometricPlaceRestrict_boundary_iff
        k κ E c₁ j₁ M₁.toTameGenericMarking W).mp (hWE.symm ▸ hboundary)
    let s := (originalGeometricBoundaryEquiv k κ c₁ j₁).symm ⟨W, hWboundary⟩
    have hs : (originalGeometricBoundaryEquiv k κ c₁ j₁ s).val = W :=
      congrArg Subtype.val ((originalGeometricBoundaryEquiv k κ c₁ j₁).apply_symm_apply _)
    have hsE : vE₁ s = v.val :=
      (congrArg (constantCoverGeometricPlaceRestrict k κ E c₁ j₁) hs).trans hWE
    have hsF : vF₁ s = w.val :=
      (congrArg (constantCoverGeometricPlaceRestrict k κ F c₁ j₁) hs).trans hW
    have he : (e v).val = vE₂ (τ s) := by
      have h := hτE s (hsE.symm ▸ v.property)
      have hsub : (⟨vE₁ s, hsE.symm ▸ v.property⟩ : S₁) = v := Subtype.ext hsE
      exact (congrArg (fun q : S₁ => (e q).val) hsub).symm.trans h
    have hf : (f w).val = vF₂ (τ s) := by
      have h := hτF s (hsF.symm ▸ w.property)
      have hsub : (⟨vF₁ s, hsF.symm ▸ w.property⟩ : T₁) = w := Subtype.ext hsF
      exact (congrArg (fun q : T₁ => (f q).val) hsub).symm.trans h
    rw [hf, he]
    exact Place.ext (constantCoverGeometricPlaceRestrict_inclusion k κ E c₂ j₂ F hEF
      (originalGeometricBoundaryEquiv k κ c₂ j₂ (τ s)).val)

end OriginalNativeCuspRayUnits

end EtaleFundamentalGroups.Tame
