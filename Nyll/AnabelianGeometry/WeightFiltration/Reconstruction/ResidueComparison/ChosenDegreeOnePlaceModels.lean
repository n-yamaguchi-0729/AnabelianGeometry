/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.NativeParameterLiftAtOriginalPlace
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalParameterLiftAfterCoefficientChange
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueComparison.CommonValuationMarkedModels

/-! # The literal paired models at a degree-one place -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups IsLocalRing
open AnabelianGeometry.ArithmeticIsomorphisms
open NumberField IsDedekindDomain
open ClassFieldTower.Martinet.Shafarevich RamificationTheory.HilbertRamification.ValuationSubring
open scoped NumberField TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- A marked proper valuation model with its specified original generic open. -/
structure ChosenPlaceOpenCurve
    {k F A : Type} [Field k] [Field F] [CommRing A] [Algebra k F] [Algebra A F]
    {X : Scheme} (f : X ⟶ Spec (.of k)) (M : Type) where
  /-- The integral compactification. -/
  total : Scheme
  /-- The structure map to the given valuation. -/
  base : total ⟶ Spec (.of A)
  /-- Properness over the valuation ring. -/
  proper : IsProper base
  /-- Smooth relative curve structure over the valuation ring. -/
  smooth : SmoothOfRelativeDimension 1 base
  /-- Geometric connectedness of the same structure map. -/
  connected : GeometricallyConnected base
  /-- The actual excluded marked divisor. -/
  boundary : total.IdealSheafData
  /-- The divisor is finite étale over the valuation ring. -/
  boundaryEtale : IsFiniteEtale (boundary.subschemeι ≫ base)
  /-- The labeled boundary sections. -/
  marks : M → (Spec (.of A) ⟶ total)
  /-- The marked morphisms are sections. -/
  sectionOf : ∀ t, marks t ≫ base = 𝟙 _
  /-- The labels are distinct at every point of the base. -/
  distinct : ∀ z : Spec (.of A), Function.Injective (fun t => marks t z)
  /-- The boundary support is precisely the union of the labeled sections. -/
  support : (boundary.support : Set total) = ⋃ t, Set.range (marks t)
  /-- The original open after the specified coefficient extension. -/
  generic : Scheme
  /-- The structural map of the generic open. -/
  genericBase : generic ⟶ Spec (.of F)
  /-- The projection to the original open curve. -/
  toOriginal : generic ⟶ X
  /-- This projection is the actual base change of the original open. -/
  originalCartesian : IsPullback genericBase toOriginal (Spec.algebraMap k F) f
  /-- The projection to the open of the integral model. -/
  toIntegral : generic ⟶ (boundary.supportComplement : Scheme)
  /-- The generic open is the generic fibre of that very integral open. -/
  integralCartesian :
    IsPullback genericBase toIntegral (Spec.algebraMap A F) (boundary.supportComplement.ι ≫ base)

private theorem markedComplement_range_of_support
    {A X : Scheme} {M : Type} (I : X.IdealSheafData) (m : M → (A ⟶ X))
    (h : (I.support : Set X) = ⋃ t, Set.range (m t)) :
    (Set.range I.supportComplement.ι)ᶜ = ⋃ t, Set.range (m t) := by
  rw [Scheme.Opens.range_ι]
  change ((I.support : Set X)ᶜ)ᶜ = _
  rw [compl_compl, h]

/-- Base-changing both marked models along one valuation-ring coefficient
map carries the parameter lifting property to marked residue isomorphisms. -/
theorem chosenPlaceOpenCurves_of_parameterLifts
    {k E L A kₛ : Type} [Field k] [Field E] [Field L] [CommRing A] [IsDomain A] [Field kₛ]
    [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L] [Algebra A L]
    [IsDiscreteValuationRing A]
    (T S : Subalgebra ℤ E) (hTS : T ≤ S)
    {C D X Y : Scheme} (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    {M₁ M₂ : Type} [Finite M₁] [Finite M₂] :
    let bE := Spec.algebraMap k E
    let cE := pullback.snd c bE
    let dE := pullback.snd d bE
    let jE := coefficientModelMap bE c j ≫ (pullbackSymmetry bE c).hom
    let iE := coefficientModelMap bE d i ≫ (pullbackSymmetry bE d).hom
    ∀ (m₁E : M₁ → (Spec (.of E) ⟶ pullback c bE))
      (m₂E : M₂ → (Spec (.of E) ⟶ pullback d bE))
      (_hm₁E : ∀ t, m₁E t ≫ cE = 𝟙 _) (_hm₂E : ∀ t, m₂E t ≫ dE = 𝟙 _)
      (_hMarkedE₁ : (Set.range jE)ᶜ = ⋃ t, Set.range (m₁E t))
      (_hMarkedE₂ : (Set.range iE)ᶜ = ⋃ t, Set.range (m₂E t))
      (C₀ : MarkedOpenModel T cE jE m₁E)
      (D₀ : MarkedOpenModel T dE iE m₂E)
      (family : NativeMarkedParameterFamily E T S M₁ M₂
        (Subalgebra.inclusion hTS).toRingHom C₀.base D₀.base
        C₀.marks D₀.marks C₀.markSection D₀.markSection)
      (ψ : S →+* A)
      (_hψ : (algebraMap A L).comp ψ = (algebraMap E L).comp S.val.toRingHom)
      (e : ResidueField A ≃+* kₛ),
      let Par := family.parameter
      let _ : ∀ a, CommRing (Par a) := family.ring
      let _ : ∀ a, Algebra S (Par a) := family.algebra
      let ρ : A →+* kₛ := e.toRingHom.comp (residue A)
      (∀ (a : M₁ ≃ M₂) (u : Par a →+* kₛ),
        u.comp (algebraMap S (Par a)) = ρ.comp ψ →
        ∃ z : Par a →+* A, z.comp (algebraMap S (Par a)) = ψ ∧ ρ.comp z = u) →
      let s := Spec.map (CommRingCat.ofHom ρ)
      ∃ (left : ChosenPlaceOpenCurve (F := L) (A := A) (j ≫ c) M₁)
        (right : ChosenPlaceOpenCurve (F := L) (A := A) (i ≫ d) M₂),
        MarkedResidueOpenIsomorphismsLift s left.base right.base
          left.boundary.supportComplement.ι right.boundary.supportComplement.ι := by
  intro bE cE dE jE iE m₁E m₂E hm₁E hm₂E hMarkedE₁ hMarkedE₂ C₀ D₀ family ψ hψ
    e _par _parRing _parAlgebra ρ hLift s
  obtain ⟨hChosen₁, hChosen₂⟩ :=
    chosenPlaceMarkedModels_of_commonCoefficientEnlargement (F := L) hTS ψ hψ
      c d j i m₁E m₂E hm₁E hm₂E hMarkedE₁ hMarkedE₂ C₀ D₀
  unfold ChosenPlaceMarkedModel at hChosen₁ hChosen₂
  obtain ⟨a₁S, I₁S, u₁S, a₁A, I₁A, u₁A, _, hC₁F, hX₁F, hOpen₁F,
    hProp₁S, hSmooth₁S, hConn₁S, hProp₁A, hSmooth₁A, hConn₁A,
    ha₁S, ha₁A, hCart₁S, hCart₁A, hEt₁S, hMarks₁S, hEt₁A, hMarks₁A,
    hSection₁S, hSection₁A, hDistinct₁S, hDistinct₁A,
    hu₁S, hu₁A, hOpenCart₁S, hOpenCart₁A⟩ := hChosen₁
  obtain ⟨a₂S, I₂S, u₂S, a₂A, I₂A, u₂A, _, hC₂F, hX₂F, hOpen₂F,
    hProp₂S, hSmooth₂S, hConn₂S, hProp₂A, hSmooth₂A, hConn₂A,
    ha₂S, ha₂A, hCart₂S, hCart₂A, hEt₂S, hMarks₂S, hEt₂A, hMarks₂A,
    hSection₂S, hSection₂A, hDistinct₂S, hDistinct₂A,
    hu₂S, hu₂A, hOpenCart₂S, hOpenCart₂A⟩ := hChosen₂
  let bS := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hTS).toRingHom)
  let bA := Spec.map (CommRingCat.ofHom ψ)
  let cS := pullback.snd C₀.base bS
  let dS := pullback.snd D₀.base bS
  let cA := pullback.snd cS bA
  let dA := pullback.snd dS bA
  let n₁S (m : M₁) := baseChangeBoundarySection C₀.base bS (C₀.marks m) (C₀.markSection m)
  let n₂S (m : M₂) := baseChangeBoundarySection D₀.base bS (D₀.marks m) (D₀.markSection m)
  let n₁A (m : M₁) := baseChangeBoundarySection cS bA (n₁S m) (hSection₁S m)
  let n₂A (m : M₂) := baseChangeBoundarySection dS bA (n₂S m) (hSection₂S m)
  have hRange₁ := markedComplement_range_of_support I₁A n₁A hMarks₁A
  have hRange₂ := markedComplement_range_of_support I₂A n₂A hMarks₂A
  have hOpenLift : MarkedResidueOpenIsomorphismsLift s cA dA
      I₁A.supportComplement.ι I₂A.supportComplement.ι :=
    @NativeMarkedParameterFamily.openIsomorphismsLift
      E T S M₁ M₂ A kₛ _ _ _ _ _ _ _ _
      (Subalgebra.inclusion hTS).toRingHom C₀.total D₀.total
      C₀.base D₀.base C₀.marks D₀.marks C₀.markSection D₀.markSection family ψ e
      (I₁A.supportComplement : Scheme) (I₂A.supportComplement : Scheme)
      I₁A.supportComplement.ι I₂A.supportComplement.ι _ _
      hRange₁ hRange₂ hDistinct₁A hDistinct₂A hLift
  let bF := Spec.algebraMap E L
  let X₁F := pullback bF (jE ≫ cE)
  let X₂F := pullback bF (iE ≫ dE)
  let j₁F := coefficientModelMap bF cE jE ≫ (pullbackSymmetry bF cE).hom
  let j₂F := coefficientModelMap bF dE iE ≫ (pullbackSymmetry bF dE).hom
  let g₁F := j₁F ≫ pullback.snd cE bF
  let g₂F := j₂F ≫ pullback.snd dE bF
  let p₁F := pullback.snd bF (jE ≫ cE) ≫ pullback.snd bE (j ≫ c)
  let p₂F := pullback.snd bF (iE ≫ dE) ≫ pullback.snd bE (i ≫ d)
  let left : ChosenPlaceOpenCurve (F := L) (A := A) (j ≫ c) M₁ :=
    { total := pullback cS bA
      base := cA
      proper := hProp₁A
      smooth := hSmooth₁A
      connected := hConn₁A
      boundary := I₁A
      boundaryEtale := hEt₁A
      marks := n₁A
      sectionOf := hSection₁A
      distinct := hDistinct₁A
      support := hMarks₁A
      generic := X₁F
      genericBase := g₁F
      toOriginal := p₁F
      originalCartesian := hX₁F
      toIntegral := u₁A
      integralCartesian := hOpenCart₁A }
  let right : ChosenPlaceOpenCurve (F := L) (A := A) (i ≫ d) M₂ :=
    { total := pullback dS bA
      base := dA
      proper := hProp₂A
      smooth := hSmooth₂A
      connected := hConn₂A
      boundary := I₂A
      boundaryEtale := hEt₂A
      marks := n₂A
      sectionOf := hSection₂A
      distinct := hDistinct₂A
      support := hMarks₂A
      generic := X₂F
      genericBase := g₂F
      toOriginal := p₂F
      originalCartesian := hX₂F
      toIntegral := u₂A
      integralCartesian := hOpenCart₂A }
  exact ⟨left, right, hOpenLift⟩

/-- Choose a degree-one place and the paired marked models whose actual
residue isomorphisms lift at that valuation. -/
theorem exists_degreeOnePlace_from_parameterFamily
    (k K : Type) [Field k] [NumberField k] [Field K]
    [Algebra k K] [IsSepClosure k K] [IsAlgClosed K] [CharZero K]
    (E : FiniteGaloisIntermediateField k K)
    (T S : Subalgebra ℤ E) (hTS : T ≤ S) (hS : S.FG)
    {C D X Y : Scheme} (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    {M₁ M₂ : Type} [Finite M₁] [Finite M₂] :
    let bE := Spec.algebraMap k E
    let cE := pullback.snd c bE
    let dE := pullback.snd d bE
    let jE := coefficientModelMap bE c j ≫ (pullbackSymmetry bE c).hom
    let iE := coefficientModelMap bE d i ≫ (pullbackSymmetry bE d).hom
    ∀ (m₁E : M₁ → (Spec (.of E) ⟶ pullback c bE))
      (m₂E : M₂ → (Spec (.of E) ⟶ pullback d bE))
      (_hm₁E : ∀ t, m₁E t ≫ cE = 𝟙 _) (_hm₂E : ∀ t, m₂E t ≫ dE = 𝟙 _)
      (_hMarkedE₁ : (Set.range jE)ᶜ = ⋃ t, Set.range (m₁E t))
      (_hMarkedE₂ : (Set.range iE)ᶜ = ⋃ t, Set.range (m₂E t))
      (C₀ : MarkedOpenModel T cE jE m₁E)
      (D₀ : MarkedOpenModel T dE iE m₂E)
      (_family : NativeMarkedParameterFamily E T S M₁ M₂
        (Subalgebra.inclusion hTS).toRingHom C₀.base D₀.base
        C₀.marks D₀.marks C₀.markSection D₀.markSection)
      (ℓ N : ℕ) (_hN : 0 < N) (_hℓN : ℓ ∣ N),
      ∃ (F : FiniteGaloisIntermediateField k K) (hEF : E ≤ F),
      let L := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
      let _ : Module.Finite k L := F.finiteDimensional
      let _ : NumberField L := NumberField.of_module_finite k L
      ∃ (p : ℕ) (_hp : p.Prime) (v : HeightOneSpectrum (𝓞 L)),
        v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) ∧
        v.asIdeal.inertiaDeg ℤ = 1 ∧ ¬ p ∣ N ∧ ℓ ≠ p ∧
        let A := (v.valuation L).valuationSubring
        let e := finitePlaceBaseResidueEquivDecompositionResidue L v
        let s := Spec.map (CommRingCat.ofHom (e.toRingHom.comp (IsLocalRing.residue A)))
        ∃ (left : ChosenPlaceOpenCurve (F := L) (A := A) (j ≫ c) M₁)
          (right : ChosenPlaceOpenCurve (F := L) (A := A) (i ≫ d) M₂),
        MarkedResidueOpenIsomorphismsLift s left.base right.base
          left.boundary.supportComplement.ι right.boundary.supportComplement.ι := by
  intro bE cE dE jE iE m₁E m₂E hm₁E hm₂E hMarkedE₁ hMarkedE₂ C₀ D₀ family ℓ N hN hℓN
  let Par := family.parameter
  let : ∀ a, CommRing (Par a) := family.ring
  let : ∀ a, Algebra S (Par a) := family.algebra
  let : ∀ a, Algebra.FiniteType S (Par a) := family.finiteType
  let : ∀ a, Module.Finite E (E ⊗[S] Par a) := family.genericFinite
  let : ∀ a, Algebra.Etale E (E ⊗[S] Par a) := family.genericEtale
  obtain ⟨F, hEF, p, hp, hpBad, v, hv, hDeg, _, ψ, hψ, _, hLift⟩ :=
    exists_finiteGalois_degreeOne_place_lifting_affineParameters
      k K E S hS Par ∅ (fun _ ha => (Finset.notMem_empty _ ha).elim) N.primeFactors
  let : Fact p.Prime := ⟨hp⟩
  have hpN : ¬ p ∣ N := fun h => hpBad (Nat.mem_primeFactors.mpr ⟨hp, h, hN.ne'⟩)
  have hℓp : ℓ ≠ p := fun h => hpN (h ▸ hℓN)
  let L := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
  let : Module.Finite k L := F.finiteDimensional
  let : NumberField L := NumberField.of_module_finite k L
  let A := (v.valuation L).valuationSubring
  let e := finitePlaceBaseResidueEquivDecompositionResidue L v
  let : IsDiscreteValuationRing A := by
    change IsDiscreteValuationRing ↥(v.valuation L).valuationSubring
    rw [← v.valuationSubringAtPrime_eq_valuationSubring]
    exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      (𝓞 L) v.ne_bot (v.valuationSubringAtPrime L)
  obtain ⟨left, right, hOpenLift⟩ :=
    chosenPlaceOpenCurves_of_parameterLifts (L := L) T S hTS c d j i
      m₁E m₂E hm₁E hm₂E hMarkedE₁ hMarkedE₂ C₀ D₀ family ψ hψ e
      (fun ν => hLift ν _ (e.toRingHom.comp (residue A)))
  exact ⟨F, hEF, p, hp, v, hv, hDeg, hpN, hℓp, left, right, hOpenLift⟩

/-- Choose a prime-residue valuation and the paired marked models whose actual
residue isomorphisms lift at that valuation. -/
theorem exists_primeValuation_from_parameterFamily
    (k K : Type) [Field k] [CharZero k] [Field.FG k] [Field K]
    [Algebra k K] [IsSepClosure k K] [IsAlgClosed K] [CharZero K]
    (E : FiniteGaloisIntermediateField k K)
    (T S : Subalgebra ℤ E) (hTS : T ≤ S) (hS : S.FG)
    {C D X Y : Scheme} (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    {M₁ M₂ : Type} [Finite M₁] [Finite M₂] :
    let bE := Spec.algebraMap k E
    let cE := pullback.snd c bE
    let dE := pullback.snd d bE
    let jE := coefficientModelMap bE c j ≫ (pullbackSymmetry bE c).hom
    let iE := coefficientModelMap bE d i ≫ (pullbackSymmetry bE d).hom
    ∀ (m₁E : M₁ → (Spec (.of E) ⟶ pullback c bE))
      (m₂E : M₂ → (Spec (.of E) ⟶ pullback d bE))
      (_hm₁E : ∀ t, m₁E t ≫ cE = 𝟙 _) (_hm₂E : ∀ t, m₂E t ≫ dE = 𝟙 _)
      (_hMarkedE₁ : (Set.range jE)ᶜ = ⋃ t, Set.range (m₁E t))
      (_hMarkedE₂ : (Set.range iE)ᶜ = ⋃ t, Set.range (m₂E t))
      (C₀ : MarkedOpenModel T cE jE m₁E)
      (D₀ : MarkedOpenModel T dE iE m₂E)
      (_family : NativeMarkedParameterFamily E T S M₁ M₂
        (Subalgebra.inclusion hTS).toRingHom C₀.base D₀.base
        C₀.marks D₀.marks C₀.markSection D₀.markSection)
      (ℓ N : ℕ) (_hN : 0 < N) (_hℓN : ℓ ∣ N),
      ∃ (F : FiniteGaloisIntermediateField k K) (hEF : E ≤ F),
      let L := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
      ∃ (p : ℕ) (_hp : p.Prime) (v : Valuation L (WithZero (Multiplicative ℤ))),
        v.IsRankOneDiscrete ∧ Nonempty (ResidueField v.valuationSubring ≃+* ZMod p) ∧
        ¬ p ∣ N ∧ ℓ ≠ p ∧
        let A := v.valuationSubring
        let s := Spec.map (CommRingCat.ofHom (residue A))
        ∃ (left : ChosenPlaceOpenCurve (F := L) (A := A) (j ≫ c) M₁)
          (right : ChosenPlaceOpenCurve (F := L) (A := A) (i ≫ d) M₂),
        MarkedResidueOpenIsomorphismsLift s left.base right.base
          left.boundary.supportComplement.ι right.boundary.supportComplement.ι := by
  intro bE cE dE jE iE m₁E m₂E hm₁E hm₂E hMarkedE₁ hMarkedE₂ C₀ D₀ family ℓ N hN hℓN
  let Par := family.parameter
  let : ∀ a, CommRing (Par a) := family.ring
  let : ∀ a, Algebra S (Par a) := family.algebra
  let : ∀ a, Algebra.FiniteType S (Par a) := family.finiteType
  let : ∀ a, Module.Finite E (E ⊗[S] Par a) := family.genericFinite
  let : ∀ a, Algebra.Etale E (E ⊗[S] Par a) := family.genericEtale
  obtain ⟨F, hEF, p, hp, hpBad, v, hv, hResidue, ψ, hψ, hLift⟩ :=
    exists_finiteGalois_primeValuation_lifting_affineParameters k K E S hS Par N.primeFactors
  have hpN : ¬ p ∣ N := fun h => hpBad (Nat.mem_primeFactors.mpr ⟨hp, h, hN.ne'⟩)
  have hℓp : ℓ ≠ p := fun h => hpN (h ▸ hℓN)
  let L := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
  let A := v.valuationSubring
  let : v.IsRankOneDiscrete := hv
  let : IsDiscreteValuationRing A :=
    inferInstanceAs (IsDiscreteValuationRing v.valuationSubring)
  let ρ : A →+* ResidueField A := residue A
  obtain ⟨left, right, hOpenLift⟩ :=
    chosenPlaceOpenCurves_of_parameterLifts (L := L) T S hTS c d j i
      m₁E m₂E hm₁E hm₂E hMarkedE₁ hMarkedE₂ C₀ D₀ family ψ hψ
      (RingEquiv.refl (ResidueField A)) (fun ν => hLift ν (ResidueField A) ρ)
  exact ⟨F, hEF, p, hp, v, hv, hResidue, hpN, hℓp, left, right, hOpenLift⟩

end AnabelianGeometry.WeightFiltration
