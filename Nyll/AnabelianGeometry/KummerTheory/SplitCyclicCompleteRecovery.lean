module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.SplitCyclicRawDecomposition
public import Nyll.AnabelianGeometry.KummerTheory.SplitCyclicRawInertia
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.NativeCyclicChartPeripheralAssembly

/-! # Recovery for the normalized split marked comparison -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open AlgebraicCurve AlgebraicCurve.RationalFunctionField AlgebraicCurve.CurveModel.OpenKummer
open AnabelianGeometry.ProjectiveLine AnabelianGeometry.WeightFiltration
open AnabelianGeometry.ArithmeticIsomorphisms
open AnabelianGeometry.GeometricFundamentalGroup
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open SchemeTheory
open scoped RatFunc Pointwise

namespace AnabelianGeometry.KummerTheory

attribute [local instance] Classical.decEq Classical.propDecidable
  MvPolynomial.gradedAlgebra Polynomial.algebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  normalizationCommAlgGaloisAction
  rationalConfigurationOriginalFieldAlgebra rationalConfigurationOriginalConstantAlgebra
  rationalConfigurationOriginalFieldExtensionAlgebra placeBaseAmbientAlgebra placeBaseAmbientTower
  placeConstantAmbientTower absolutePlaceNormalizationAction
  Place.instIsFractionRingIntegralClosureAt Place.instIsDedekindDomainIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  extendingPlaceAmbientAlgebra extendingPlaceAmbientTower
  Place.placeOfPrimeAlgebra Place.placeOfPrimeIsScalarTower
  Place.placeOfPrimeIsLocalization finiteNormalizationPlaceAmbientTower

attribute [local instance] splitCompleteGeometricOpen compactSplitCompleteKernel

private theorem splitCyclicRecovery_of_matched_covers
    (k κ Ω : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [CharZero κ]
    [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    [Field Ω] [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (s t : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (τ : s ≃ t) (a b c : s) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (ha : a.val = affinePoint 0) (hb : b.val = infinityPoint) (hc : c.val = affinePoint 1)
    (p r : ℕ) [Fact p.Prime] (hm : 2 < p ^ r) [HasEnoughRootsOfUnity k (p ^ r)] :
    MatchedCyclicCovers k κ Ω s t τ a b c p r (fun _ _ u =>
        u = 1 ∧
        ∃ (H : (k × k) ≃ₗ[k] (k × k)),
          (∀ d : s, projectiveLinearEquiv H d.val = (τ d).val) ∧
          ∃ J : (rationalConfigurationOpen s : Scheme) ≅ (rationalConfigurationOpen t : Scheme),
            J.hom ≫ (rationalConfigurationOpen t).ι =
              (rationalConfigurationOpen s).ι ≫ (pairLinearCoordinateIso H).hom ∧
            J.hom ≫ (rationalConfigurationOpen t).ι ≫ π k 1 =
              (rationalConfigurationOpen s).ι ≫ π k 1) := by
  unfold MatchedCyclicCovers
  intro n closedΩ geom₁ geom₂ close₁ close₂ Φ hΦ I r₁ roots Z R top
    X₁ X₂ Y₁ Y₂ F₁ F₂ M M₀ yA₁ yA₂ πA₁ πA₂ j₁ j₂ hj₁ hj₂ u₁ u₂ w₁ w₂ A₁ A₂
    χ₁ χ₂ T₁ T₂ hact₁ hact₂ e u hμ hχ S T J₁ J₂ hJ₁ hJ₂
    connA₁ connA₂ intA₁ intA₂ i₁ i₂ C₀₁ C₀₂ ambA₁ ambA₂ algA₁ algA₂ x₁ x₂
    ϕ b₁ b₂ hUnit G₁ G₂ hPower₁ hPower₂ hx₁ hx₂ E₁ E₂ hS hroots₁ Jg₁ Jg₂ hg₁ hg₂
    galG₁ galG₂ intG₁ intG₂ algG₁ algG₂ constG₁ constG₂ towerG₁ towerG₂
    finG₁ finG₂ fldGalG₁ fldGalG₂ ambX₁ ambX₂ q₁ q₂ e₁ e₂ p₁ p₂ W₁ W₂
    curveY₁ curveY₂ charY₁ charY₂ sepY₁ sepY₂ y₁ y₂ mG₁ mG₂ eG nz power
    hq₁ hq₂ z₁ z₂ v₁ v₂ C₁ C₂ modelAmb₁ modelAmb₂
    hz₁ hz₂ hzA₁ hzA₂ hCoeff₁ hCoeff₂ hGPower₁ hGPower₂ hGΩ₁ hGΩ₂ labels N hNative hFinite hInfinite
    closureS closureT ηS ηT iA₁ iA₂ fRaw gRaw τY εS εT τB decomp inertia
  let atCovers (P : Prop → Prop → ℤ_[p]ˣ → Prop)
      (h : MatchedCyclicCovers k κ Ω s t τ a b c p r P) : P decomp inertia u := by
    let onGroups := h Φ hΦ
    let withUnits := onGroups u₁ u₂ w₁ w₂
    let withAction := withUnits χ₁ χ₂ T₁ T₂ hact₁ hact₂ e u hμ hχ
    let withArithmetic := withAction S T J₁ J₂ hJ₁ hJ₂
    let withPower := withArithmetic hPower₁ hPower₂ hx₁ hx₂
    let withGeometric := withPower E₁ E₂ hS hroots₁ Jg₁ Jg₂ hg₁ hg₂
    let withPoints := withGeometric hq₁ hq₂ z₁ z₂ v₁ v₂
    let withCharts := withPoints C₁ C₂
    let withLifts := withCharts hz₁ hz₂ hzA₁ hzA₂
    let withCoeffMaps := withLifts hCoeff₁ hCoeff₂
    let withPowers := withCoeffMaps hGPower₁ hGPower₂
    let withAmbient := withPowers hGΩ₁ hGΩ₂
    let atLabels := withAmbient labels N
    let withPrimes := atLabels hNative
    with_reducible exact withPrimes hFinite hInfinite
  let hDecomposition := atCovers (fun D _ _ => D)
    (splitCyclic_decomposition_of_matched_covers k κ Ω s t hs ht τ a b c ha hb hc p r)
  let hInertia := atCovers (fun _ I _ => I)
    (splitCyclic_inertia_of_matched_covers k κ Ω s t hs ht τ a b c ha hb hc p r hm)
  let raw : NativeCyclicRawPeripheralData k κ S T τY τB Ω Ω p πA₁ πA₂ Φ iA₁ iA₂
      fRaw gRaw e (u : ℤ_[p]) := ⟨hDecomposition, hInertia⟩
  let qA₁ := arithmeticFundamentalGroupHom k κ (A₁.hom ≫ F₁) x₁
  let qA₂ := arithmeticFundamentalGroupHom k κ (A₂.hom ≫ F₂) x₂
  let assemble := rationalConfiguration_schemeIso_of_pointed_splitCyclicRecovery
    k κ Ω s t τ a b c hab hca hcb p r hm
  let onModels := assemble S T E₁ E₂ A₁ A₂ J₁ J₂ hJ₁ hJ₂
  let onPoints := onModels x₁ x₂ hx₁ hx₂ hz₁ hz₂
  let onMarking := onPoints Φ hΦ χ₁ χ₂ T₁ T₂ hact₁ hact₂
  let onLabels := onMarking e u hχ labels
  have hRecover := onLabels (by
    intro f g hf hg
    let onComparison := nativeCyclicChartPeripheral_of_raw k κ S T τY τB Ω Ω p πA₁ πA₂ Φ
      iA₁ iA₂ fRaw gRaw e (u : ℤ_[p]) qA₁ qA₂ f g
    exact onComparison hf hg raw)
  exact ⟨hRecover.1, _, hRecover.2.1, hRecover.2.2⟩

/-- The normalized split marked comparison recovers its projective map and
the literal base curve isomorphism with the original boundary parameters. -/
theorem rationalConfiguration_exists_splitCyclicRecovery
    (k κ Ω : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [CharZero κ]
    [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    [Field Ω] [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (s t : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (τ : s ≃ t) (a b c : s) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (ha : a.val = affinePoint 0) (hb : b.val = infinityPoint) (hc : c.val = affinePoint 1)
    (ha' : (τ a).val = affinePoint 0) (hb' : (τ b).val = infinityPoint)
    (hc' : (τ c).val = affinePoint 1)
    (p r : ℕ) [Fact p.Prime] (hm : 2 < p ^ r) [HasEnoughRootsOfUnity k (p ^ r)] :
    let n : ℕ+ := ⟨p ^ r, pow_pos (Fact.out : p.Prime).pos _⟩
    let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc κ)
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω s n n.pos
    let : Algebra (originalFieldGeometricScheme k κ t).functionField Ω :=
      rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω t n n.pos
    let : IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationCyclicBaseAmbient_isAlgClosure k κ Ω s n n.pos
    let : IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω :=
      rationalConfigurationCyclicBaseAmbient_isAlgClosure k κ Ω t n n.pos
    ∀ (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω p ≃ₜ*
        rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω p)
      (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ t Ω p (Φ γ) =
        rationalConfigurationRetainedProjection k κ s Ω p γ),
    (∀ d : s, (rationalConfigurationPrimaryInertia k κ s Ω p
        (rationalConfigurationBoundaryPlace k κ s d)).map
          (rationalConfigurationMarkedPrimaryEquiv k κ s t Ω Ω p Φ hΦ).toMonoidHom =
      rationalConfigurationPrimaryInertia k κ t Ω p
        (rationalConfigurationBoundaryPlace k κ t (τ d))) →
    ∀ (R₁ R₂ : {d : s // d ≠ b} → k),
      (∀ i, R₁ i ^ (p ^ r) = crossRatio a.val b.val c.val i.val.val) →
      (∀ i, R₂ i ^ (p ^ r) = crossRatio (τ a).val (τ b).val (τ c).val (τ i.val).val) →
    ∃ (e : Multiplicative ℤ_[p] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem κ κ).inverseLimit))
      (u : ℤ_[p]ˣ),
      (∀ d : s, RationalConfigurationBoundaryUnit k κ s t Ω Ω p Φ hΦ
        (rationalConfigurationBoundaryPlace k κ s d)
        (rationalConfigurationBoundaryPlace k κ t (τ d)) e u) ∧
      u = 1 ∧
      ∃ (H : (k × k) ≃ₗ[k] (k × k)),
        (∀ d : s, projectiveLinearEquiv H d.val = (τ d).val) ∧
        ∃ I : (rationalConfigurationOpen s : Scheme) ≅ (rationalConfigurationOpen t : Scheme),
          I.hom ≫ (rationalConfigurationOpen t).ι =
            (rationalConfigurationOpen s).ι ≫ (pairLinearCoordinateIso H).hom ∧
          I.hom ≫ (rationalConfigurationOpen t).ι ≫ π k 1 =
            (rationalConfigurationOpen s).ι ≫ π k 1 := by
  intro n closedΩ geom₁ geom₂ close₁ close₂ Φ hΦ hτ R₁ R₂ hR₁ hR₂
  let : HasEnoughRootsOfUnity k (n : ℕ) := inferInstanceAs (HasEnoughRootsOfUnity k (p ^ r))
  obtain ⟨u₁, u₂, hu₁, hu₂, χ₁, χ₂, T₁, T₂, w₁, w₂, hw₁, hw₂, hχ₁, hχ₂,
      hact₁, hact₂, e, u, hμ, hχ⟩ :=
    exists_splitCyclicMarkedOriginalCharacters k κ Ω s t hs ht τ a b c hca hcb
      ha hb hc ha' hb' hc' p r Φ hΦ hτ
  let I := {d : s // d ≠ b}
  let I' := {d : t // d ≠ τ b}
  let τFin : I ≃ I' :=
    { toFun := fun i => ⟨τ i.val, τ.injective.ne i.property⟩
      invFun := fun i => ⟨τ.symm i.val, fun e => i.property
        ((τ.apply_symm_apply i.val).symm.trans (congrArg τ e))⟩
      left_inv := fun i => Subtype.ext (τ.symm_apply_apply i.val)
      right_inv := fun i => Subtype.ext (τ.apply_symm_apply i.val) }
  let r₁ : I → k := fun i => crossRatio a.val b.val c.val i.val.val
  let r₂ : I' → k := fun i => crossRatio (τ a).val (τ b).val (τ c).val i.val.val
  let R₂' := R₂ ∘ τFin.symm
  have h₂ (i : I') : R₂' i ^ (n : ℕ) = r₂ i := by
    change R₂ (τFin.symm i) ^ (p ^ r) = _
    exact (hR₂ (τFin.symm i)).trans (congrArg r₂ (τFin.apply_symm_apply i))
  have hAff₁ (i : I) : i.val.val = affinePoint (r₁ i) :=
    rationalConfiguration_normalizedLabel_eq_affinePoint_crossRatio s a b c ha hb hc
      i.val i.property
  have hAff₂ (i : I') : i.val.val = affinePoint (r₂ i) :=
    rationalConfiguration_normalizedLabel_eq_affinePoint_crossRatio t (τ a) (τ b) (τ c)
      ha' hb' hc' i.val i.property
  obtain ⟨S, J₁, hJ₁, hPower₁, hx₁, hz₁, E₁, hInfS, hS, hE₁, hroots₁⟩ :=
    exists_splitCyclicNativeArithmeticPoint k κ Ω s b r₁ hb hAff₁ n R₁ hR₁ u₁ hu₁
  obtain ⟨T, J₂, hJ₂, hPower₂, hx₂, hz₂, E₂, hInfT, hT, hE₂, hroots₂⟩ :=
    exists_splitCyclicNativeArithmeticPoint k κ Ω t (τ b) r₂ hb' hAff₂ n R₂' h₂ u₂ hu₂
  let X₁ := (rationalConfigurationOpen s : Scheme)
  let X₂ := (rationalConfigurationOpen t : Scheme)
  let Y₁ := originalFieldGeometricScheme k κ s
  let Y₂ := originalFieldGeometricScheme k κ t
  let F₁ := (rationalConfigurationOpen s).ι ≫ π k 1
  let F₂ := (rationalConfigurationOpen t).ι ≫ π k 1
  let A₁ := rationalConfigurationArithmeticCyclicCover k s n u₁
  let A₂ := rationalConfigurationArithmeticCyclicCover k t n u₂
  let : IsConnected A₁ := finiteEtale_isConnected_of_leftIso A₁ J₁
  let : IsConnected A₂ := finiteEtale_isConnected_of_leftIso A₂ J₂
  let : IsIntegral A₁.left := isIntegral_left_of_isConnected_finiteEtale A₁
  let : IsIntegral A₂.left := isIntegral_left_of_isConnected_finiteEtale A₂
  let M := projectiveLineRatFuncModel κ
  let M₀ := projectiveLineRatFuncModel k
  let i₁ := J₁.hom ≫ (rationalConfigurationOpen S).ι
  let i₂ := J₂.hom ≫ (rationalConfigurationOpen T).ι
  let C₀₁ := M₀.ffEquiv.trans i₁.functionFieldRingEquivOfIsOpenImmersion
  let C₀₂ := M₀.ffEquiv.trans i₂.functionFieldRingEquivOfIsOpenImmersion
  let : Algebra A₁.left.functionField Ω := arithmeticCyclicCoverAmbientAlgebra k κ Ω C₀₁
  let : Algebra A₂.left.functionField Ω := arithmeticCyclicCoverAmbientAlgebra k κ Ω C₀₂
  let x₁ := A₁.left.genericExtensionMorphism Ω
  let x₂ := A₂.left.genericExtensionMorphism Ω
  obtain ⟨Jg₁, hq₁, z₁, v₁, C₁, hLift₁, hzA₁, hCoeff₁, hGPower₁, hGΩ₁, hg₁, hRoot₁⟩ :=
    exists_splitCyclicNativeGeometricPoint k κ Ω s n u₁ w₁ hu₁ hw₁
      (rationalConfigurationOriginalField_suppliers k κ s Ω).2.2.2.2.2.1 C₀₁ hPower₁
  obtain ⟨Jg₂, hq₂, z₂, v₂, C₂, hLift₂, hzA₂, hCoeff₂, hGPower₂, hGΩ₂, hg₂, hRoot₂⟩ :=
    exists_splitCyclicNativeGeometricPoint k κ Ω t n u₂ w₂ hu₂ hw₂
      (rationalConfigurationOriginalField_suppliers k κ t Ω).2.2.2.2.2.1 C₀₂ hPower₂
  have hMem₂ (i : I) (z : k) (hz : z ^ (p ^ r) =
      algebraMap k k (crossRatio (τ a).val (τ b).val (τ c).val (τ i.val).val)) : z ∈ E₂ :=
    hE₂ (τFin i) z hz
  have hRoots₂ (z : E₂) : ∃ i : I, z.val ^ (p ^ r) =
      algebraMap k k (crossRatio (τ a).val (τ b).val (τ c).val (τ i.val).val) := by
    obtain ⟨i, hi⟩ := hroots₂ z
    exact ⟨τFin.symm i, hi.trans (congrArg r₂ (τFin.apply_symm_apply i).symm)⟩
  let matchLabels := exists_splitCyclicGlobalLabels k κ s t hs ht Ω Ω p r Φ hΦ u
  let atCusps := matchLabels τ a b c hab hca hcb ha hb hc ha' hb' hc' hτ
  let onCovers := atCusps S T E₁ E₂ hInfS hInfT hS hT
  let withRoots := onCovers hE₁ hMem₂ hroots₁ hRoots₂ R₁ R₂ hR₁ hR₂
  let withUnits := withRoots w₁ w₂ hw₁ hw₂
  let withCharacters := withUnits χ₁ χ₂ hχ₁ hχ₂ hχ
  let withPoints := withCharacters v₁ v₂ hg₁ hg₂
  let withCharts := withPoints C₁ C₂ hGPower₁ hGPower₂
  let withSourceDeck := withCharts hRoot₁
  let withDeck := withSourceDeck hRoot₂
  obtain ⟨labels, N, hNative, hFinite, hInfinite⟩ := withDeck
  let recovery := splitCyclicRecovery_of_matched_covers k κ Ω s t hs ht τ a b c
    hab hca hcb ha hb hc p r hm
  let onGroups := recovery Φ hΦ
  let atCovers := onGroups u₁ u₂ w₁ w₂
  let withAction := atCovers χ₁ χ₂ T₁ T₂ hact₁ hact₂ e u hμ hχ
  let withArithmetic := withAction S T J₁ J₂ hJ₁ hJ₂
  let withPower := withArithmetic hPower₁ hPower₂ hx₁ hx₂
  let withGeometric := withPower E₁ E₂ hS hroots₁ Jg₁ Jg₂ hg₁ hg₂
  let withPoints := withGeometric hq₁ hq₂ z₁ z₂ v₁ v₂
  let withCharts := withPoints C₁ C₂
  let withLifts := withCharts hz₁ hz₂ hzA₁ hzA₂
  let withCoeffMaps := by
    with_reducible exact withLifts hCoeff₁ hCoeff₂
  let withSourcePower := withCoeffMaps hGPower₁
  let withPowers := withSourcePower hGPower₂
  let withAmbient := withPowers hGΩ₁ hGΩ₂
  let atLabels := withAmbient labels N
  let withPrimes := by
    with_reducible exact atLabels hNative
  let withFinite := by
    with_reducible exact (withPrimes (fun i z hz =>
      hFinite i z (hz.trans (Algebra.algebraMap_self_apply (r₁ i)).symm)))
  let result := by
    with_reducible exact withFinite hInfinite
  exact ⟨e, u, hμ, result⟩

end AnabelianGeometry.KummerTheory
