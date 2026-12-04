/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.IntegralCoefficientLocalization
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.IntegerRingComparison
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.FiniteTypeIntegralPlaces
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NumberFieldBoundarySections
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricallyConnectedFgSubalgebra
public import Nyll.SchemeTheory.Descent.FgSubalgebraProperFlatPullback
public import Nyll.SchemeTheory.Morphisms.SmoothnessCriteria
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SmoothSmoothOfRelativeDimension
public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedModel
public import Nyll.ValuedFieldTheory.Valuation.Completion.AdicCompletion
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Proper smooth models at prime residue fields -/

public section

open scoped NumberField
open NumberField IsDedekindDomain CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicCurves.Geometry.Schemes.Proofs.ProperFlatFinitePresentationDescent
open NeronModelInfra

namespace AnabelianGeometry.WeightFiltration

private theorem idealQuotient_equiv_zmod
    (K : Type*) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) (v : HeightOneSpectrum (𝓞 K))
    (hover : v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)))
    (hdegree : v.asIdeal.inertiaDeg ℤ = 1) :
    Nonempty ((𝓞 K ⧸ v.asIdeal) ≃+* ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span ({(p : ℤ)} : Set ℤ)
  let : v.asIdeal.LiesOver P := hover
  let : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let : v.asIdeal.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal v.asIdeal P
  let A := ℤ ⧸ P
  let B := (𝓞 K) ⧸ v.asIdeal
  let : Field A := Ideal.Quotient.field P
  let : Field B := Ideal.Quotient.field v.asIdeal
  have hd : Module.finrank A B = 1 :=
    (Ideal.inertiaDeg_eq_of_isMaximal P v.asIdeal).symm.trans hdegree
  have hs : Function.Surjective (algebraMap A B) := by
    intro b
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero'
      (K := A) (1 : B) one_ne_zero).mp hd b
    exact ⟨a, by simpa only [Algebra.smul_def, mul_one] using ha⟩
  let e := RingEquiv.ofBijective (algebraMap A B) ⟨(algebraMap A B).injective, hs⟩
  exact ⟨e.symm.trans (Int.quotientSpanNatEquivZMod p)⟩

private theorem residueField_completion_equiv_zmod
    (K : Type*) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) (v : HeightOneSpectrum (𝓞 K))
    (hover : v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)))
    (hdegree : v.asIdeal.inertiaDeg ℤ = 1) :
    Nonempty (IsLocalRing.ResidueField (v.adicCompletionIntegers K) ≃+* ZMod p) := by
  obtain ⟨e⟩ := idealQuotient_equiv_zmod K p hp v hover hdegree
  exact ⟨(v.ResidueFieldEquivCompletionResidueField K).symm.trans e⟩

/-- A degree-one prime has prime residue field already at the original
valuation ring, before any completion. -/
theorem residueField_originalValuation_equiv_zmod
    (K : Type*) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) (v : HeightOneSpectrum (𝓞 K))
    (hover : v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)))
    (hdegree : v.asIdeal.inertiaDeg ℤ = 1) :
    Nonempty (IsLocalRing.ResidueField (v.valuation K).valuationSubring ≃+* ZMod p) := by
  obtain ⟨e⟩ := idealQuotient_equiv_zmod K p hp v hover hdegree
  let j : (v.valuation K).valuationSubring ≃+* v.valuationSubringAtPrime K :=
    RingEquiv.restrict (RingEquiv.refl K) _ _ (by
      intro x
      rw [v.valuationSubringAtPrime_eq_valuationSubring]
      rfl)
  exact ⟨(IsLocalRing.ResidueField.mapEquiv j).trans
    ((finitePlaceIdealResidueEquivLocalization v).symm.trans e)⟩

private theorem properSmoothModel_at_integral_place
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {X Y₀ : Scheme} (c : X ⟶ Spec (.of K)) (T : Subalgebra ℤ K)
    (f₀ : Y₀ ⟶ Spec (.of T)) (a₀ : X ⟶ Y₀) (hproper : IsProper f₀) (hsmooth : Smooth f₀)
    (hgen : IsPullback a₀ c f₀ (Spec.map (CommRingCat.ofHom (algebraMap T K))))
    (ψ : T →+* v.adicCompletionIntegers K)
    (hψ : ∀ t : T, (ψ t : v.adicCompletion K) = algebraMap K (v.adicCompletion K) (t : K)) :
    let b := Spec.map (CommRingCat.ofHom (algebraMap K (v.adicCompletion K)))
    let i := Spec.map (CommRingCat.ofHom
      (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)))
    ∃ (Y : Scheme) (f : Y ⟶ Spec (.of (v.adicCompletionIntegers K)))
      (a : pullback c b ⟶ Y), IsProper f ∧ Smooth f ∧ IsPullback a (pullback.snd c b) f i := by
  intro b i
  let j := Spec.map (CommRingCat.ofHom ψ)
  let z := Spec.map (CommRingCat.ofHom (algebraMap T K))
  have hψ' : (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)).comp ψ =
      (algebraMap K (v.adicCompletion K)).comp (algebraMap T K) := RingHom.ext hψ
  have hfac : i ≫ j = b ≫ z := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hψ']
  have houter : IsPullback (pullback.fst c b ≫ a₀) (pullback.snd c b) f₀ (b ≫ z) :=
    (IsPullback.of_hasPullback c b).paste_horiz hgen
  obtain ⟨a, ha⟩ := ApproxAux.exists_isPullback_of_fac houter j i hfac
  let : IsProper f₀ := hproper
  let : Smooth f₀ := hsmooth
  exact ⟨pullback f₀ j, pullback.snd f₀ j, a, inferInstance, inferInstance, ha⟩

/-- A number-field proper smooth scheme has a proper smooth model at a
completion with prime residue field. A prescribed nonzero integer stays
invertible, and the generic comparison is Cartesian over the actual
completion embedding. -/
theorem exists_numberField_properSmoothModel_at_prime_residue
    (K : Type) [Field K] [NumberField K]
    {X : Scheme} (c : X ⟶ Spec (.of K)) [IsProper c] [Smooth c]
    (m : ℕ) (hm : m ≠ 0) (bad : Finset ℕ) :
    ∃ (p : ℕ) (v : HeightOneSpectrum (𝓞 K)),
      p.Prime ∧ p ∉ bad ∧ v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) ∧
      Nonempty (IsLocalRing.ResidueField (v.adicCompletionIntegers K) ≃+* ZMod p) ∧
      IsUnit (m : v.adicCompletionIntegers K) ∧
      let b := Spec.map (CommRingCat.ofHom (algebraMap K (v.adicCompletion K)))
      let i := Spec.map (CommRingCat.ofHom
        (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)))
      ∃ (Y : Scheme) (f : Y ⟶ Spec (.of (v.adicCompletionIntegers K)))
        (a : pullback c b ⟶ Y),
        IsProper f ∧ Smooth f ∧ IsPullback a (pullback.snd c b) f i := by
  classical
  obtain ⟨T, hT, hmem, Y₀, f₀, a₀, hproper, hsmooth, hgen⟩ :=
    ProperSmoothFinitePresentationDescent (A₀ := ℤ) c {(m : K)⁻¹}
  obtain ⟨p, hp, hbad, v, hver, hdeg, _, ψ, hψ⟩ :=
    AlgebraicNumberTheory.PrimeSelection.exists_degreeOne_integral_place K T hT bad
  have hmT : IsUnit (m : T) :=
    AlgebraicNumberTheory.PrimeSelection.isUnit_natCast_of_inverse_mem K T m hm
      (hmem (Finset.mem_singleton_self _))
  have hv : IsUnit (m : v.adicCompletionIntegers K) :=
    (map_natCast ψ m) ▸ hmT.map ψ
  exact ⟨p, v, hp, hbad, hver, residueField_completion_equiv_zmod K p hp v hver hdeg,
    hv, properSmoothModel_at_integral_place v c T f₀ a₀ hproper hsmooth hgen ψ hψ⟩

/-- The two proper smooth schemes can be spread out at the same prime
residue field, with both actual generic fibres over the same completion. -/
theorem exists_common_numberField_properSmoothModels_at_prime_residue
    (K : Type) [Field K] [NumberField K]
    {X₁ X₂ : Scheme} (c₁ : X₁ ⟶ Spec (.of K)) (c₂ : X₂ ⟶ Spec (.of K))
    [IsProper c₁] [Smooth c₁] [IsProper c₂] [Smooth c₂]
    (m : ℕ) (hm : m ≠ 0) (bad : Finset ℕ) :
    ∃ (p : ℕ) (v : HeightOneSpectrum (𝓞 K)),
      p.Prime ∧ p ∉ bad ∧ v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) ∧
      Nonempty (IsLocalRing.ResidueField (v.adicCompletionIntegers K) ≃+* ZMod p) ∧
      IsUnit (m : v.adicCompletionIntegers K) ∧
      let b := Spec.map (CommRingCat.ofHom (algebraMap K (v.adicCompletion K)))
      let i := Spec.map (CommRingCat.ofHom
        (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)))
      let hasModel {Z : Scheme} (g : Z ⟶ Spec (.of K)) : Prop :=
        ∃ (Y : Scheme) (f : Y ⟶ Spec (.of (v.adicCompletionIntegers K)))
          (a : pullback g b ⟶ Y),
          IsProper f ∧ Smooth f ∧ IsPullback a (pullback.snd g b) f i
      hasModel c₁ ∧ hasModel c₂ := by
  classical
  obtain ⟨T₁, hT₁, hmem, Y₁, f₁, a₁, hp₁, hs₁, hgen₁⟩ :=
    ProperSmoothFinitePresentationDescent (A₀ := ℤ) c₁ {(m : K)⁻¹}
  obtain ⟨T₂, hT₂, _, Y₂, f₂, a₂, hp₂, hs₂, hgen₂⟩ :=
    ProperSmoothFinitePresentationDescent (A₀ := ℤ) c₂ ∅
  let T := T₁ ⊔ T₂
  obtain ⟨p, hp, hbad, v, hover, hdeg, _, ψ, hψ⟩ :=
    AlgebraicNumberTheory.PrimeSelection.exists_degreeOne_integral_place K T (hT₁.sup hT₂) bad
  have hleft : T₁ ≤ T := le_sup_left
  have hmT : IsUnit (m : T) :=
    AlgebraicNumberTheory.PrimeSelection.isUnit_natCast_of_inverse_mem K T m hm
      (hleft (hmem (Finset.mem_singleton_self _)))
  have hv : IsUnit (m : v.adicCompletionIntegers K) :=
    (map_natCast ψ m) ▸ hmT.map ψ
  let l₁ : T₁ →ₐ[ℤ] T := Subalgebra.inclusion le_sup_left
  let l₂ : T₂ →ₐ[ℤ] T := Subalgebra.inclusion le_sup_right
  refine ⟨p, v, hp, hbad, hover, residueField_completion_equiv_zmod K p hp v hover hdeg, hv, ?_⟩
  exact ⟨properSmoothModel_at_integral_place v c₁ T₁ f₁ a₁ hp₁ hs₁ hgen₁
      (ψ.comp l₁.toRingHom) (fun x => hψ (l₁ x)),
    properSmoothModel_at_integral_place v c₂ T₂ f₂ a₂ hp₂ hs₂ hgen₂
      (ψ.comp l₂.toRingHom) (fun x => hψ (l₂ x))⟩

/-- A smooth model with nonempty connected generic fibre of relative
dimension one is smooth of relative dimension one over the integral base. -/
private theorem smoothOfRelativeDimension_one_of_connected_genericFibre
    {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {Y Z : Scheme} (f : Y ⟶ Spec (.of R)) [Smooth f]
    (g : Z ⟶ Spec (.of K)) [PreconnectedSpace Z] [Nonempty Z] [SmoothOfRelativeDimension 1 g]
    (a : Z ⟶ Y) (ha : IsPullback a g f (Spec.algebraMap R K)) :
    SmoothOfRelativeDimension 1 f := by
  let b := Spec.algebraMap R K
  let η := IsLocalRing.closedPoint K
  have hb : b η = (⊥ : PrimeSpectrum R) := by
    rw [Subsingleton.elim η (⊥ : PrimeSpectrum K)]
    apply PrimeSpectrum.ext
    change ((⊥ : PrimeSpectrum K).asIdeal).comap (algebraMap R K) =
      (⊥ : PrimeSpectrum R).asIdeal
    rw [PrimeSpectrum.asIdeal_bot, PrimeSpectrum.asIdeal_bot]
    exact Ideal.comap_bot_of_injective (algebraMap R K) (IsFractionRing.injective R K)
  have hDense : DenseRange a := by
    apply dense_iff_inter_open.mpr
    rintro U hU ⟨x, hx⟩
    have hη : (⊥ : PrimeSpectrum R) ∈ f '' U :=
      SchemeTheory.Smoothness.GenericRelativeDimension.GenericSpread.bot_mem_of_isOpen
        (f.isOpenMap U hU) ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyη⟩ := hη
    obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := f) (g := b) y η (hyη.trans hb.symm)
    refine ⟨y, hy, ha.isoPullback.inv z, ?_⟩
    have hproj : ha.isoPullback.inv ≫ a = pullback.fst f b := ha.isoPullback_inv_fst
    exact (congrArg (fun k : pullback f b ⟶ Y => k z) hproj).trans hz
  let : PreconnectedSpace Y := hDense.preconnectedSpace a.continuous
  obtain ⟨n, hn⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace f
  let : SmoothOfRelativeDimension n f := hn
  let : SmoothOfRelativeDimension n g :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) ha hn
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  obtain ⟨U, hU, V, hV, hz, hle, hdim⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := g) z
  obtain ⟨U', hU', V', hV', hz', hle', hdim'⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := g) z
  have hOne := SmoothDimensionCharts.eq_of_isStandardSmoothOfRelativeDimension_appLE g z
    ⟨U, hU⟩ ⟨V, hV⟩ hz hle hdim ⟨U', hU'⟩ ⟨V', hV'⟩ hz' hle' hdim'
  exact hOne ▸ hn

private theorem properCurveModel_of_generic_pullback
    {R L : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Field L] [Algebra R L] [IsFractionRing R L]
    {Z Y : Scheme} (g : Z ⟶ Spec (.of L)) (f : Y ⟶ Spec (.of R))
    [SmoothOfRelativeDimension 1 g] [GeometricallyConnected g]
    [IsProper f] [Smooth f] (a : Z ⟶ Y)
    (ha : IsPullback a g f (Spec.map (CommRingCat.ofHom (algebraMap R L)))) :
    SmoothOfRelativeDimension 1 f ∧ GeometricallyConnected f := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R L))
  let : ConnectedSpace Z := GeometricallyConnected.connectedSpace_of_subsingleton g
  let : MorphismProperty.RespectsIso (show MorphismProperty Scheme from @GeometricallyConnected) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @GeometricallyConnected)
  let : GeometricallyConnected (pullback.snd f i) :=
    (ApproxAux.iff_of_isPullback (P := @GeometricallyConnected) ha).mpr inferInstance
  exact ⟨smoothOfRelativeDimension_one_of_connected_genericFibre f g a ha,
    GeometricallyConnected.of_injective_coefficient_baseChange
      (IsFractionRing.injective R L) f⟩

/-- Smooth proper geometrically connected curves admit smooth proper
geometrically connected curve models at one common prime residue field. -/
theorem exists_common_numberField_properCurveModels_at_prime_residue
    (K : Type) [Field K] [NumberField K]
    {X₁ X₂ : Scheme} (c₁ : X₁ ⟶ Spec (.of K)) (c₂ : X₂ ⟶ Spec (.of K))
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyConnected c₁]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyConnected c₂]
    (m : ℕ) (hm : m ≠ 0) (bad : Finset ℕ) :
    ∃ (p : ℕ) (v : HeightOneSpectrum (𝓞 K)),
      p.Prime ∧ p ∉ bad ∧ v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) ∧
      Nonempty (IsLocalRing.ResidueField (v.adicCompletionIntegers K) ≃+* ZMod p) ∧
      IsUnit (m : v.adicCompletionIntegers K) ∧
      let b := Spec.map (CommRingCat.ofHom (algebraMap K (v.adicCompletion K)))
      let i := Spec.map (CommRingCat.ofHom
        (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)))
      let hasModel {Z : Scheme} (g : Z ⟶ Spec (.of K)) : Prop :=
        ∃ (Y : Scheme) (f : Y ⟶ Spec (.of (v.adicCompletionIntegers K)))
          (a : pullback g b ⟶ Y), IsProper f ∧ SmoothOfRelativeDimension 1 f ∧
          GeometricallyConnected f ∧ IsPullback a (pullback.snd g b) f i
      hasModel c₁ ∧ hasModel c₂ := by
  let : Smooth c₁ := SmoothOfRelativeDimension.smooth 1 c₁
  let : Smooth c₂ := SmoothOfRelativeDimension.smooth 1 c₂
  obtain ⟨p, v, hp, hbad, hover, hres, hunit, hmodels⟩ :=
    exists_common_numberField_properSmoothModels_at_prime_residue K c₁ c₂ m hm bad
  dsimp only at hmodels
  obtain ⟨⟨Y₁, f₁, a₁, hproper₁, hsmooth₁, ha₁⟩, ⟨Y₂, f₂, a₂, hproper₂, hsmooth₂, ha₂⟩⟩ := hmodels
  let : IsProper f₁ := hproper₁
  let : IsProper f₂ := hproper₂
  let : Smooth f₁ := hsmooth₁
  let : Smooth f₂ := hsmooth₂
  obtain ⟨hdim₁, hconnected₁⟩ := properCurveModel_of_generic_pullback _ f₁ a₁ ha₁
  obtain ⟨hdim₂, hconnected₂⟩ := properCurveModel_of_generic_pullback _ f₂ a₂ ha₂
  exact ⟨p, v, hp, hbad, hover, hres, hunit,
    ⟨Y₁, f₁, a₁, hproper₁, hdim₁, hconnected₁, ha₁⟩,
    ⟨Y₂, f₂, a₂, hproper₂, hdim₂, hconnected₂, ha₂⟩⟩


private theorem exists_marked_properSmooth_coefficient_model
    {K : Type} [Field K] {X : Scheme} (c : X ⟶ Spec (.of K)) [IsProper c] [Smooth c]
    (E : Finset K) {ι : Type} [Finite ι] (s : ι → (Spec (.of K) ⟶ X))
    (hs : ∀ i, s i ≫ c = 𝟙 _)
    (hinj : Function.Injective (fun i => s i (⊥ : PrimeSpectrum K))) :
    ∃ (T : Subalgebra ℤ K), T.FG ∧ (↑E : Set K) ⊆ T ∧
      ∃ (Y : Scheme) (f : Y ⟶ Spec (.of T)) (a : X ⟶ Y),
        IsProper f ∧ Smooth f ∧ IsPullback a c f (Spec.map (CommRingCat.ofHom T.val.toRingHom)) ∧
        ∃ (q : ι → (Spec (.of T) ⟶ Y)) (d : T), d ≠ 0 ∧
          (∀ i, q i ≫ f = 𝟙 _) ∧
          (∀ i, s i ≫ a = Spec.map (CommRingCat.ofHom T.val.toRingHom) ≫ q i) ∧
          ∀ z : PrimeSpectrum T, d ∉ z.asIdeal → Function.Injective (fun i => q i z) := by
  obtain ⟨T₀, hT₀, hE, Y₀, f₀, a₀, hp₀, hsm₀, ha₀⟩ :=
    ProperSmoothFinitePresentationDescent (A₀ := ℤ) c E
  let : IsProper f₀ := hp₀
  let : Smooth f₀ := hsm₀
  have hgen (i : ι) : (s i ≫ a₀) ≫ f₀ = Spec.map (CommRingCat.ofHom T₀.val.toRingHom) := by
    rw [Category.assoc, ha₀.w, ← Category.assoc, hs i, Category.id_comp]
    rfl
  obtain ⟨T, hle, hT, q, hq, hqgen⟩ :=
    exists_fg_subalgebra_boundaryPoints T₀ hT₀ f₀ (fun i => s i ≫ a₀) hgen
  let b := Spec.map (CommRingCat.ofHom T.val.toRingHom)
  let k := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom)
  have hbk : b ≫ k = Spec.map (CommRingCat.ofHom (algebraMap T₀ K)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  let f := pullback.snd f₀ k
  let a := pullback.lift a₀ (c ≫ b) (by rw [Category.assoc, hbk]; exact ha₀.w)
  have ha : IsPullback a c f b := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f₀ k) (v₁₃ := f₀) (h₂₂ := k)
      ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f₀ k)
    rw [show a ≫ pullback.fst f₀ k = a₀ from pullback.lift_fst _ _ _, hbk]
    exact ha₀
  let u (i : ι) : Spec (.of T) ⟶ pullback f₀ k :=
    pullback.lift (q i) (𝟙 _) ((hq i).trans (Category.id_comp k).symm)
  have hu (i : ι) : u i ≫ f = 𝟙 _ := pullback.lift_snd _ _ _
  have hugen (i : ι) : s i ≫ a = b ≫ u i := by
    apply pullback.hom_ext
    · simp only [a, u, Category.assoc, pullback.lift_fst]
      exact (hqgen i).symm
    · simp only [a, u, Category.assoc, pullback.lift_snd, Category.comp_id]
      rw [← Category.assoc, hs i, Category.id_comp]
  have hb : b (⊥ : PrimeSpectrum K) = (⊥ : PrimeSpectrum T) := by
    apply PrimeSpectrum.ext
    change (⊥ : Ideal K).comap T.val.toRingHom = ⊥
    exact Ideal.comap_bot_of_injective T.val.toRingHom Subtype.val_injective
  have huinj := injective_boundarySections_of_baseChange ha u s hu hs hugen
    (⊥ : PrimeSpectrum K) hinj
  rw [hb] at huinj
  obtain ⟨d, hd, hdisj⟩ := exists_nonzero_of_generically_distinct_boundarySections f u hu huinj
  exact ⟨T, hT, hE.trans hle, _, f, a, inferInstance, inferInstance, ha, u, d, hd, hu, hugen, hdisj⟩


/-- The section obtained by base changing a marked point or section. -/
noncomputable def baseChangeBoundarySection
    {B B' X : Scheme} (c : X ⟶ B) (b : B' ⟶ B) (s : B ⟶ X)
    (hs : s ≫ c = 𝟙 B) : B' ⟶ pullback c b :=
  pullback.lift (b ≫ s) (𝟙 B') (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])

/-- Projection of a base-changed section to the original marked point. -/
theorem baseChangeBoundarySection_fst
    {B B' X : Scheme} (c : X ⟶ B) (b : B' ⟶ B) (s : B ⟶ X)
    (hs : s ≫ c = 𝟙 B) :
    baseChangeBoundarySection c b s hs ≫ pullback.fst c b = b ≫ s :=
  pullback.lift_fst _ _ _

/-- The base-changed marking is a section over the new base. -/
theorem baseChangeBoundarySection_snd
    {B B' X : Scheme} (c : X ⟶ B) (b : B' ⟶ B) (s : B ⟶ X)
    (hs : s ≫ c = 𝟙 B) :
    baseChangeBoundarySection c b s hs ≫ pullback.snd c b = 𝟙 B' :=
  pullback.lift_snd _ _ _

/-- A proper smooth curve model of a split pointed curve, retaining both the
actual generic comparison and all marked sections, which are disjoint. -/
@[expose] def HasSplitMarkedProperCurveModel
    {K L R : Type} [Field K] [Field L] [CommRing R] [Algebra K L] [Algebra R L]
    {X : Scheme} (c : X ⟶ Spec (.of K)) {ι : Type}
    (s : ι → (Spec (.of K) ⟶ X)) (hs : ∀ j, s j ≫ c = 𝟙 _) : Prop :=
  let b := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let i := Spec.map (CommRingCat.ofHom (algebraMap R L))
  ∃ (Y : Scheme) (f : Y ⟶ Spec (.of R)) (a : pullback c b ⟶ Y),
    IsProper f ∧ SmoothOfRelativeDimension 1 f ∧ GeometricallyConnected f ∧
    IsPullback a (pullback.snd c b) f i ∧
    ∃ q : ι → (Spec (.of R) ⟶ Y), (∀ j, q j ≫ f = 𝟙 _) ∧
      (∀ z : PrimeSpectrum R, Function.Injective (fun j => q j z)) ∧
      ∀ j, baseChangeBoundarySection c b (s j) (hs j) ≫ a = i ≫ q j

/-- A coefficient map preserving the open of disjoint sections produces the
split marked model over an integral coefficient ring, with its literal generic fibre. -/
theorem splitMarkedCurveModel_of_integral_coefficients
    {K L R : Type} [Field K] [Field L] [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Algebra K L] [Algebra R L] [IsFractionRing R L]
    {X Y : Scheme} (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
    {ι : Type} (s : ι → (Spec (.of K) ⟶ X)) (hs : ∀ j, s j ≫ c = 𝟙 _)
    (T : Subalgebra ℤ K) (f : Y ⟶ Spec (.of T)) [IsProper f] [Smooth f] (a : X ⟶ Y)
    (ha : IsPullback a c f (Spec.map (CommRingCat.ofHom T.val.toRingHom)))
    (q : ι → (Spec (.of T) ⟶ Y)) (hq : ∀ j, q j ≫ f = 𝟙 _)
    (hgen : ∀ j, s j ≫ a = Spec.map (CommRingCat.ofHom T.val.toRingHom) ≫ q j)
    (d : T) (hsep : ∀ z : PrimeSpectrum T, d ∉ z.asIdeal → Function.Injective (fun j => q j z))
    (ψ : T →+* R) (hψ : (algebraMap R L).comp ψ = (algebraMap K L).comp T.val.toRingHom)
    (hd : IsUnit (ψ d)) : HasSplitMarkedProperCurveModel (L := L) (R := R) c s hs := by
  unfold HasSplitMarkedProperCurveModel
  intro b i
  let t := Spec.map (CommRingCat.ofHom T.val.toRingHom)
  let j := Spec.map (CommRingCat.ofHom ψ)
  have hj : i ≫ j = b ≫ t := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hψ]
  let w := pullback.fst c b ≫ a
  let g := pullback.snd c b
  have houter : IsPullback w g f (b ≫ t) :=
    (IsPullback.of_hasPullback c b).paste_horiz ha
  have hfac : w ≫ f = (g ≫ i) ≫ j :=
    houter.w.trans ((congrArg (g ≫ ·) hj.symm).trans (Category.assoc g i j).symm)
  let a' := pullback.lift w (g ≫ i) hfac
  have ha' : IsPullback a' g (pullback.snd f j) i := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f j) (v₁₃ := f) (h₂₂ := j)
      ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f j)
    rw [show a' ≫ pullback.fst f j = w from pullback.lift_fst _ _ _, hj]
    exact houter
  obtain ⟨hdim, hconnected⟩ := properCurveModel_of_generic_pullback g (pullback.snd f j) a' ha'
  let u (k : ι) := baseChangeBoundarySection f j (q k) (hq k)
  refine ⟨pullback f j, pullback.snd f j, a', inferInstance, hdim, hconnected, ha', u,
    fun _ => pullback.lift_snd _ _ _, ?_, ?_⟩
  · intro z k₁ k₂ he
    have hz : d ∉ (j z).asIdeal := Ideal.notMem_of_isUnit z.asIdeal hd
    apply hsep (j z) hz
    have hproj (k : ι) : pullback.fst f j (u k z) = q k (j z) :=
      congrArg (fun m : Spec (.of R) ⟶ Y => m z) (pullback.lift_fst _ _ _)
    exact (hproj k₁).symm.trans ((congrArg (pullback.fst f j) he).trans (hproj k₂))
  · intro k
    let sk := baseChangeBoundarySection c b (s k) (hs k)
    have hsk₁ : sk ≫ pullback.fst c b = b ≫ s k := pullback.lift_fst _ _ _
    have hsk₂ : sk ≫ g = 𝟙 _ := pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · change (sk ≫ a') ≫ pullback.fst f j = (i ≫ u k) ≫ pullback.fst f j
      simp only [a', w, u, baseChangeBoundarySection, Category.assoc, pullback.lift_fst]
      rw [reassoc_of% hsk₁, reassoc_of% hj]
      exact congrArg (b ≫ ·) (hgen k)
    · change (sk ≫ a') ≫ pullback.snd f j = (i ≫ u k) ≫ pullback.snd f j
      simp only [a', u, baseChangeBoundarySection, Category.assoc, pullback.lift_snd,
        Category.comp_id, reassoc_of% hsk₂]

/-- Integral coefficients at the chosen place give the marked model over
the original valuation ring, with the same generic curve and sections. -/
theorem splitMarkedCurveModel_at_original_valuation
    {K : Type} [Field K] [NumberField K]
    {X Y : Scheme} (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c]
    [GeometricallyConnected c]
    {ι : Type} (s : ι → (Spec (.of K) ⟶ X)) (hs : ∀ j, s j ≫ c = 𝟙 _)
    (T : Subalgebra ℤ K) (f : Y ⟶ Spec (.of T)) [IsProper f] [Smooth f] (a : X ⟶ Y)
    (ha : IsPullback a c f (Spec.map (CommRingCat.ofHom T.val.toRingHom)))
    (q : ι → (Spec (.of T) ⟶ Y)) (hq : ∀ j, q j ≫ f = 𝟙 _)
    (hgen : ∀ j, s j ≫ a = Spec.map (CommRingCat.ofHom T.val.toRingHom) ≫ q j)
    (d : T) (hsep : ∀ z : PrimeSpectrum T, d ∉ z.asIdeal → Function.Injective (fun j => q j z))
    (v : HeightOneSpectrum (𝓞 K)) (ψ : T →+* v.adicCompletionIntegers K)
    (hψ : ∀ a, (ψ a : v.adicCompletion K) = algebraMap K (v.adicCompletion K) (a : K))
    (hd : IsUnit (ψ d)) :
    HasSplitMarkedProperCurveModel (L := K) (R := (v.valuation K).valuationSubring) c s hs := by
  let R := (v.valuation K).valuationSubring
  let _ : IsDiscreteValuationRing R := by
    change IsDiscreteValuationRing ↥(v.valuation K).valuationSubring
    rw [← v.valuationSubringAtPrime_eq_valuationSubring]
    exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      (𝓞 K) v.ne_bot (v.valuationSubringAtPrime K)
  obtain ⟨g, hg, hu⟩ :=
    AlgebraicNumberTheory.PrimeSelection.exists_integralCoefficients_in_originalValuationRing
      v T.val.toRingHom ψ hψ
  have hcomp : (algebraMap R K).comp g = (algebraMap K K).comp T.val.toRingHom := by
    apply RingHom.ext
    intro t
    change (g t : K) = algebraMap K K (t : K)
    rw [hg, Algebra.algebraMap_self_apply]
    rfl
  exact splitMarkedCurveModel_of_integral_coefficients c s hs T f a ha
    q hq hgen d hsep g hcomp ((hu d).mpr hd)

private theorem isUnit_of_inverse_mem_subalgebra
    {K : Type} [Field K] {S T : Subalgebra ℤ K} (h : T ≤ S) (d : T)
    (hd : d ≠ 0) (hinv : ((d : K)⁻¹) ∈ S) : IsUnit (Subalgebra.inclusion h d) := by
  have hdK : (d : K) ≠ 0 := fun he => hd (Subtype.ext he)
  let u : Sˣ :=
    { val := Subalgebra.inclusion h d
      inv := ⟨(d : K)⁻¹, hinv⟩
      val_inv := Subtype.ext (mul_inv_cancel₀ hdK)
      inv_val := Subtype.ext (inv_mul_cancel₀ hdK) }
  exact ⟨u, rfl⟩

/-- Two split pointed number-field curves admit marked smooth models at one
common prime residue field, with distinct sections and both Cartesian generic
comparisons. A prescribed nonzero modulus is invertible at the place. -/
theorem exists_common_numberField_splitMarkedCurveModels_at_prime_residue
    (K : Type) [Field K] [NumberField K]
    {X₁ X₂ : Scheme} (c₁ : X₁ ⟶ Spec (.of K)) (c₂ : X₂ ⟶ Spec (.of K))
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyConnected c₁]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyConnected c₂]
    {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (s₁ : ι₁ → (Spec (.of K) ⟶ X₁)) (s₂ : ι₂ → (Spec (.of K) ⟶ X₂))
    (hs₁ : ∀ j, s₁ j ≫ c₁ = 𝟙 _) (hs₂ : ∀ j, s₂ j ≫ c₂ = 𝟙 _)
    (hinj₁ : Function.Injective (fun j => s₁ j (⊥ : PrimeSpectrum K)))
    (hinj₂ : Function.Injective (fun j => s₂ j (⊥ : PrimeSpectrum K)))
    (m : ℕ) (hm : m ≠ 0) (bad : Finset ℕ) :
    ∃ (p : ℕ) (v : HeightOneSpectrum (𝓞 K)),
      p.Prime ∧ p ∉ bad ∧ v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) ∧
      Nonempty (IsLocalRing.ResidueField (v.adicCompletionIntegers K) ≃+* ZMod p) ∧
      IsUnit (m : v.adicCompletionIntegers K) ∧
      let L := v.adicCompletion K
      let R := v.adicCompletionIntegers K
      HasSplitMarkedProperCurveModel (L := L) (R := R) c₁ s₁ hs₁ ∧
      HasSplitMarkedProperCurveModel (L := L) (R := R) c₂ s₂ hs₂ := by
  classical
  let : Smooth c₁ := SmoothOfRelativeDimension.smooth 1 c₁
  let : Smooth c₂ := SmoothOfRelativeDimension.smooth 1 c₂
  obtain ⟨T₁, hT₁, hm₁, Y₁, f₁, a₁, hp₁, hsm₁, ha₁, q₁, d₁, hn₁, hq₁, hg₁, disj₁⟩ :=
    exists_marked_properSmooth_coefficient_model c₁ {(m : K)⁻¹} s₁ hs₁ hinj₁
  obtain ⟨T₂, hT₂, _, Y₂, f₂, a₂, hp₂, hsm₂, ha₂, q₂, d₂, hn₂, hq₂, hg₂, disj₂⟩ :=
    exists_marked_properSmooth_coefficient_model c₂ ∅ s₂ hs₂ hinj₂
  let E : Finset K := {(d₁ : K)⁻¹, (d₂ : K)⁻¹}
  let T := (T₁ ⊔ T₂) ⊔ Algebra.adjoin ℤ (E : Set K)
  have hT : T.FG := (hT₁.sup hT₂).sup (Subalgebra.fg_adjoin_finset E)
  have hleft : T₁ ≤ T := le_sup_left.trans le_sup_left
  have hright : T₂ ≤ T := le_sup_right.trans le_sup_left
  have hE : (E : Set K) ⊆ T := fun _ hx => (show Algebra.adjoin ℤ (E : Set K) ≤ T from le_sup_right)
    (Algebra.subset_adjoin hx)
  obtain ⟨p, hp, hbad, v, hv, hdeg, _, ψ, hψ⟩ :=
    AlgebraicNumberTheory.PrimeSelection.exists_degreeOne_integral_place K T hT bad
  have hmT : IsUnit (m : T) := AlgebraicNumberTheory.PrimeSelection.isUnit_natCast_of_inverse_mem
    K T m hm (hleft (hm₁ (Finset.mem_singleton_self _)))
  have hmR : IsUnit (m : v.adicCompletionIntegers K) := (map_natCast ψ m) ▸ hmT.map ψ
  have hunit₁ := isUnit_of_inverse_mem_subalgebra hleft d₁ hn₁ (hE (Finset.mem_insert_self _ _))
  have hunit₂ := isUnit_of_inverse_mem_subalgebra hright d₂ hn₂
    (hE (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  let : IsProper f₁ := hp₁
  let : IsProper f₂ := hp₂
  let : Smooth f₁ := hsm₁
  let : Smooth f₂ := hsm₂
  let ψ₁ := ψ.comp (Subalgebra.inclusion hleft).toRingHom
  let ψ₂ := ψ.comp (Subalgebra.inclusion hright).toRingHom
  refine ⟨p, v, hp, hbad, hv, residueField_completion_equiv_zmod K p hp v hv hdeg, hmR, ?_, ?_⟩
  · exact splitMarkedCurveModel_of_integral_coefficients c₁ s₁ hs₁ T₁ f₁ a₁ ha₁
      q₁ hq₁ hg₁ d₁ disj₁ ψ₁ (RingHom.ext fun x => hψ (Subalgebra.inclusion hleft x)) (hunit₁.map ψ)
  · exact splitMarkedCurveModel_of_integral_coefficients c₂ s₂ hs₂ T₂ f₂ a₂ ha₂
      q₂ hq₂ hg₂ d₂ disj₂ ψ₂ (RingHom.ext fun x => hψ (Subalgebra.inclusion hright x))
      (hunit₂.map ψ)

/-- Two split pointed number-field curves have proper smooth models with
their actual markings over one common finite-type coefficient ring. -/
theorem exists_common_splitMarkedCurveModels_coefficients
    (K : Type) [Field K] [CharZero K] [Field.FG K]
    {X₁ X₂ : Scheme} (c₁ : X₁ ⟶ Spec (.of K)) (c₂ : X₂ ⟶ Spec (.of K))
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyConnected c₁]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyConnected c₂]
    {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (s₁ : ι₁ → (Spec (.of K) ⟶ X₁)) (s₂ : ι₂ → (Spec (.of K) ⟶ X₂))
    (hs₁ : ∀ j, s₁ j ≫ c₁ = 𝟙 _) (hs₂ : ∀ j, s₂ j ≫ c₂ = 𝟙 _)
    (hinj₁ : Function.Injective (fun j => s₁ j (⊥ : PrimeSpectrum K)))
    (hinj₂ : Function.Injective (fun j => s₂ j (⊥ : PrimeSpectrum K)))
    (m : ℕ) (hm : m ≠ 0) :
    ∃ T : Subalgebra ℤ K, T.FG ∧ IsFractionRing T K ∧ IsUnit (m : T) ∧
      HasSplitMarkedProperCurveModel (L := K) (R := T) c₁ s₁ hs₁ ∧
      HasSplitMarkedProperCurveModel (L := K) (R := T) c₂ s₂ hs₂ := by
  classical
  let : Smooth c₁ := SmoothOfRelativeDimension.smooth 1 c₁
  let : Smooth c₂ := SmoothOfRelativeDimension.smooth 1 c₂
  obtain ⟨T₁, hT₁, hm₁, Y₁, f₁, a₁, hp₁, hsm₁, ha₁, q₁, d₁, hn₁, hq₁, hg₁, disj₁⟩ :=
    exists_marked_properSmooth_coefficient_model c₁ {(m : K)⁻¹} s₁ hs₁ hinj₁
  obtain ⟨T₂, hT₂, _, Y₂, f₂, a₂, hp₂, hsm₂, ha₂, q₂, d₂, hn₂, hq₂, hg₂, disj₂⟩ :=
    exists_marked_properSmooth_coefficient_model c₂ ∅ s₂ hs₂ hinj₂
  let D : Finset K := {(d₁ : K)⁻¹, (d₂ : K)⁻¹}
  let S := (T₁ ⊔ T₂) ⊔ Algebra.adjoin ℤ (D : Set K)
  have hS : S.FG := (hT₁.sup hT₂).sup (Subalgebra.fg_adjoin_finset D)
  obtain ⟨T, hST, hT, hFrac⟩ := FieldTheory.exists_fg_superalgebra_isFractionRing K S hS
  have h₁ : T₁ ≤ T := (le_sup_left.trans le_sup_left).trans hST
  have h₂ : T₂ ≤ T := (le_sup_right.trans le_sup_left).trans hST
  have hD : (D : Set K) ⊆ T := fun _ hx =>
    hST ((show Algebra.adjoin ℤ (D : Set K) ≤ S from le_sup_right) (Algebra.subset_adjoin hx))
  let : Algebra.FiniteType ℤ T := T.fg_iff_finiteType.mp hT
  let : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing ℤ T
  let : IsFractionRing T K := hFrac
  let ψ₁ : T₁ →+* T := (Subalgebra.inclusion h₁).toRingHom
  let ψ₂ : T₂ →+* T := (Subalgebra.inclusion h₂).toRingHom
  have hcomp {B : Subalgebra ℤ K} (hBT : B ≤ T) :
      (algebraMap T K).comp (Subalgebra.inclusion hBT).toRingHom =
        (algebraMap K K).comp B.val.toRingHom := by
    apply RingHom.ext
    intro t
    exact (Algebra.algebraMap_self_apply (t : K)).symm
  have hUnit₁ := isUnit_of_inverse_mem_subalgebra h₁ d₁ hn₁ (hD (Finset.mem_insert_self _ _))
  have hUnit₂ := isUnit_of_inverse_mem_subalgebra h₂ d₂ hn₂
    (hD (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  let : IsProper f₁ := hp₁
  let : Smooth f₁ := hsm₁
  let : IsProper f₂ := hp₂
  let : Smooth f₂ := hsm₂
  exact ⟨T, hT, hFrac, AlgebraicNumberTheory.PrimeSelection.isUnit_natCast_of_inverse_mem K T m hm
      (h₁ (hm₁ (Finset.mem_singleton_self _))),
    splitMarkedCurveModel_of_integral_coefficients c₁ s₁ hs₁ T₁ f₁ a₁ ha₁
      q₁ hq₁ hg₁ d₁ disj₁ ψ₁ (hcomp h₁) hUnit₁,
    splitMarkedCurveModel_of_integral_coefficients c₂ s₂ hs₂ T₂ f₂ a₂ ha₂
      q₂ hq₂ hg₂ d₂ disj₂ ψ₂ (hcomp h₂) hUnit₂⟩

/-- Common coefficient models for the existing number-field API. -/
alias exists_common_numberField_splitMarkedCurveModels_coefficients :=
  exists_common_splitMarkedCurveModels_coefficients

end AnabelianGeometry.WeightFiltration
