module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.AffineCurves.MarkedFiniteFieldRealization
public import Mathlib.Data.ZMod.Basic

/-! # Geometric scheme realization of the marked isomorphism -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

section OriginalNativeCuspRayUnits

open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration

open AlgebraicCurve FunctionField.RayClass LocalClassFieldTheory

open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

open TopologicalSpace

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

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

local notation "S₁" => OriginalGeometricBoundaryPlace k κ c₁ j₁

local notation "S₂" => OriginalGeometricBoundaryPlace k κ c₂ j₂

local notation "Y₁" => (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)

local notation "Y₂" => (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)

local notation "Ω₁" => SeparableClosure X₁.functionField

local notation "Ω₂" => SeparableClosure X₂.functionField

local notation "x₁" => X₁.genericExtensionMorphism Ω₁

local notation "x₂" => X₂.genericExtensionMorphism Ω₂

local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁

local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂

open scoped BigOperators

/-- The scheme-induced geometric map has the prescribed action on the
geometric abelian quotient of the original tame group. -/
@[expose] def NativeGeometricSchemeMarkedRealization
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a) : Prop :=
    let M₁ := (tameCuspMarking k κ c₁ j₁).toTameGenericMarking
    let M₂ := (tameCuspMarking k κ c₂ j₂).toTameGenericMarking
    let _ : Algebra (Y₁).functionField Ω₁ := M₁.fieldAlgebra
    let _ : Algebra (Y₂).functionField Ω₂ := M₂.fieldAlgebra
    have _ : IsSepClosure (Y₁).functionField Ω₁ := M₁.geometricClosure
    have _ : IsSepClosure (Y₂).functionField Ω₂ := M₂.geometricClosure
    let y₁ := (Y₁).genericExtensionMorphism Ω₁
    let y₂ := (Y₂).genericExtensionMorphism Ω₂
    let δ₁ := pointedGeometricTameArithmeticProjection k κ c₁ j₁ y₁ x₁ M₁.overOriginal
    let δ₂ := pointedGeometricTameArithmeticProjection k κ c₂ j₂ y₂ x₂ M₂.overOriginal
    let q₁ := (AbelianProSigmaQuotient.mk Set.univ (π₁).toMonoidHom.ker).comp δ₁
    let q₂ := (AbelianProSigmaQuotient.mk Set.univ (π₂).toMonoidHom.ker).comp δ₂
    let Φab := TwoPrimeSet.abelianGeometricEquivOfMarked sigma Set.univ π₁ π₂
      (TwoPrimeSet.outerUnivEquivOfMixed sigma π₁ π₂ Φ)
      (TwoPrimeSet.outerUnivEquivOfMixed_over_base sigma π₁ π₂ Φ hΦ)
    let C₁' := originalGeometricOpenPairModel k κ c₁ j₁
    let C₂' := originalGeometricOpenPairModel k κ c₂ j₂
    let jbar₁ := coefficientModelMap (Spec.algebraMap k κ) c₁ j₁
    let jbar₂ := coefficientModelMap (Spec.algebraMap k κ) c₂ j₂
    ∃ (σ : κ ≃+* κ) (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
      (t : C₁'.C ≅ C₂'.C) (f : (Y₁) ≅ (Y₂)),
      (∀ a : κ, ψ (algebraMap κ (Y₁).functionField a) =
        algebraMap κ (Y₂).functionField (σ a)) ∧
      (∀ (γ : Gal(κ/k)) (z : (Y₁).functionField),
        ψ (coefficientBaseChangeFunctionFieldEquiv k κ (j₁ ≫ c₁) γ z) =
          coefficientBaseChangeFunctionFieldEquiv k κ (j₂ ≫ c₂) γ (ψ z)) ∧
      (t.hom ≫ C₂'.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) = C₁'.toBase) ∧
      (∀ (hdense : DenseRange t.hom) z,
        t.hom.denseFieldMap hdense (C₂'.ffEquiv z) = C₁'.ffEquiv (ψ.symm z)) ∧
      (f.hom ≫ jbar₂ = jbar₁ ≫ t.hom) ∧
      (f.hom ≫ (jbar₂ ≫ C₂'.toBase) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) =
        jbar₁ ≫ C₁'.toBase) ∧
      ∃ s : fiber (y₁ ≫ f.hom) ≅ fiber y₂,
        ∀ g : π₁ᵉᵗ(y₁), Φab (q₁ g) =
          q₂ (continuousConjAut s (fundamentalGroupHom f.hom y₁ g))

/-- The original marked map on the full geometric abelian quotient is
induced by the actual semilinear isomorphism of the literal geometric
opens. Its fiber comparison is obtained from one actual generic closure
map. This is the geometric realization step, with finite-field Frobenius
ambiguity still recorded by the coefficient automorphism. -/
theorem exists_original_geometricScheme_realization_of_marked
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr : 3 ≤ Nat.card B₁)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a) :
    NativeGeometricSchemeMarkedRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ := by
  unfold NativeGeometricSchemeMarkedRealization
  intro M₁ M₂ fieldAlgebra₁ fieldAlgebra₂ closure₁ closure₂ y₁ y₂ δ₁ δ₂ q₁ q₂ Φab
    C₁' C₂' jbar₁ jbar₂
  have native := exists_original_finiteField_realization_of_marked
    k κ c₁ c₂ j₁ j₂ sigma hprime hr Φ hΦ
  unfold NativeFiniteFieldMarkedRealization at native
  obtain ⟨σ, ψ, t, f, hcoeff, hcommute, ht, hfield, hf, hbase, a, ha, hreal, _⟩ := native
  let p₁ := (Y₁).fromSpecStalk (genericPoint Y₁)
  let p₂ := (Y₂).fromSpecStalk (genericPoint Y₂)
  have hsource : p₁ ≫ f.hom = Spec.map (CommRingCat.ofHom ψ.symm.toRingHom) ≫ p₂ :=
    literalOpenPairModel_openIso_genericSource
      (Limits.pullback.fst (Spec.algebraMap k κ) c₁)
      (Limits.pullback.fst (Spec.algebraMap k κ) c₂)
      jbar₁ jbar₂ ψ t f hf hfield
  have hcoeffSpec : Spec.map (CommRingCat.ofHom a.symm.toRingHom) ≫
      ξ (Y₂).functionField Ω₂ = ξ (Y₁).functionField Ω₁ ≫
        Spec.map (CommRingCat.ofHom ψ.symm.toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun r : (Y₂).functionField →+* Ω₁ => Spec.map (CommRingCat.ofHom r))
      (RingHom.ext (GaloisCohomology.suppliedFieldIso_symm_algebraMap ψ a ha))
  have hpoint : Spec.map (CommRingCat.ofHom a.symm.toRingHom) ≫ y₂ = y₁ ≫ f.hom := by
    calc
      _ = (Spec.map (CommRingCat.ofHom a.symm.toRingHom) ≫ ξ (Y₂).functionField Ω₂) ≫ p₂ :=
        (Category.assoc _ _ _).symm
      _ = (ξ (Y₁).functionField Ω₁ ≫ Spec.map (CommRingCat.ofHom ψ.symm.toRingHom)) ≫ p₂ :=
        congrArg (· ≫ p₂) hcoeffSpec
      _ = ξ (Y₁).functionField Ω₁ ≫ (Spec.map (CommRingCat.ofHom ψ.symm.toRingHom) ≫ p₂) :=
        Category.assoc _ _ _
      _ = ξ (Y₁).functionField Ω₁ ≫ (p₁ ≫ f.hom) :=
        congrArg (ξ (Y₁).functionField Ω₁ ≫ ·) hsource.symm
      _ = _ := (Category.assoc _ _ _).symm
  let e := Scheme.Spec.mapIso a.symm.toCommRingCatIso.op
  let s := eqToIso (congrArg fiber hpoint.symm) ≪≫ (fiberSourceIso y₂ e).symm
  have : IsNormalIntegral (Y₁) := Smooth.isNormalIntegral_of_isIntegral
    (Limits.pullback.fst (Spec.algebraMap k κ) (j₁ ≫ c₁))
  have : QuasiCompact p₁ :=
    { isCompact_preimage := fun V _ _ => (Set.toFinite (p₁ ⁻¹' V)).isCompact }
  refine ⟨σ, ψ, t, f, hcoeff, hcommute, ht, hfield, hf, hbase, s, ?_⟩
  intro g
  obtain ⟨γ, rfl⟩ := fieldSourceAbsoluteGaloisHom_surjective (Y₁).functionField Ω₁ p₁ g
  let γ' := GaloisCohomology.suppliedFieldIsoGaloisEquiv ψ a ha γ
  have hintertwine (z : Ω₂) : a.symm (γ' z) = γ (a.symm z) :=
    (congrArg a.symm (GaloisCohomology.suppliedFieldIsoGaloisEquiv_apply ψ a ha γ z)).trans
      (a.symm_apply_apply (γ (a.symm z)))
  have hn := geometricIso_fiber_conj_of_ambient f Ω₁ Ω₂ a.symm hpoint γ γ' hintertwine
  exact (hreal γ).trans (congrArg q₂ hn).symm

/-- A marked tame mixed isomorphism determines a unique semilinear isomorphism
of the open curves and their compactifications that realizes its induced
arithmetic first-quotient map up to geometric inner conjugation. -/
theorem finiteField_tameMixed_unique_curve_isomorphism
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr : 3 ≤ Nat.card B₁)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a) :
    let first₁ := (arithmeticFirstMk (π₁).toMonoidHom.ker).comp (tameProjection c₁ j₁ x₁)
    let first₂ := (arithmeticFirstMk (π₂).toMonoidHom.ker).comp (tameProjection c₂ j₂ x₂)
    let expected := firstEquivOfMarked sigma π₁ π₂ Φ hΦ
    ∃! R : (k ≃+* k) × (C₁ ≅ C₂) × (X₁ ≅ X₂),
      let (τ, t, f) := R
      j₁ ≫ t.hom = f.hom ≫ j₂ ∧
      (t.hom ≫ c₂ ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) = c₁) ∧
      (f.hom ≫ (j₂ ≫ c₂) ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) = j₁ ≫ c₁) ∧
      ∃ (s : fiber (x₁ ≫ f.hom) ≅ fiber x₂)
        (b : (arithmeticFirstProjection π₂).toMonoidHom.ker),
        ∀ u : π₁ᵉᵗ(x₁), first₂ (continuousConjAut s (fundamentalGroupHom f.hom x₁ u)) =
          b.val⁻¹ * expected (first₁ u) * b.val := by
  intro first₁ first₂ expected
  obtain ⟨τ, t, f, _, ht, hbase, hf, _, s, b, hfirst⟩ :=
    finiteField_tameMixed_curve_isomorphism k κ c₁ c₂ j₁ j₂ sigma hprime hr Φ hΦ
  refine ⟨⟨τ, t, f⟩, ⟨ht, hbase, hf, s, b, hfirst⟩, ?_⟩
  rintro ⟨ρ, v, g⟩ ⟨hv, _, hg, r, a, hother⟩
  obtain ⟨ι, _⟩ := existsUnique_original_cuspInertiaBijection_nativeRayUnits
    k κ c₁ c₂ j₁ j₂ sigma hprime hr Φ hΦ
  have hr₂ : 3 ≤ Nat.card B₂ := (Nat.card_congr ι) ▸ hr
  let u₁ : π₁ᵉᵗ(x₁) → ArithmeticFirstQuotient (π₂).toMonoidHom.ker :=
    fun z => first₂ (continuousConjAut s (fundamentalGroupHom f.hom x₁ z))
  let u₂ : π₁ᵉᵗ(x₁) → ArithmeticFirstQuotient (π₂).toMonoidHom.ker :=
    fun z => first₂ (continuousConjAut r (fundamentalGroupHom g.hom x₁ z))
  let d := b⁻¹ * a
  have hinner (z : π₁ᵉᵗ(x₁)) : u₂ z = d.val⁻¹ * u₁ z * d.val := by
    let image := expected (first₁ z)
    have left : u₁ z = b.val⁻¹ * image * b.val := hfirst z
    have right : u₂ z = a.val⁻¹ * image * a.val := hother z
    change u₂ z = (b.val⁻¹ * a.val)⁻¹ * u₁ z * (b.val⁻¹ * a.val)
    rw [left, right]
    group
  obtain ⟨hopen, hproper, hscalar⟩ :=
    nativeTameFirstIsos_eq_of_inner k κ c₁ c₂ j₁ j₂ hr hr₂ f g τ ρ t v ht hv hf hg s r d.val hinner
  exact Prod.ext hscalar.symm (Prod.ext hproper.symm hopen.symm)

/-- When the residue field is prime, the reconstructed map is over the
original residue field. It realizes the prescribed arithmetic first quotient
up to geometric conjugation. -/
theorem primeField_tameMixed_unique_curve_isomorphism
    (p : ℕ) (hp : p.Prime) (hcard : Nat.card k = p)
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr : 3 ≤ Nat.card B₁)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a) :
    let first₁ := (arithmeticFirstMk (π₁).toMonoidHom.ker).comp (tameProjection c₁ j₁ x₁)
    let first₂ := (arithmeticFirstMk (π₂).toMonoidHom.ker).comp (tameProjection c₂ j₂ x₂)
    let expected := firstEquivOfMarked sigma π₁ π₂ Φ hΦ
    ∃! R : (C₁ ≅ C₂) × (X₁ ≅ X₂),
      j₁ ≫ R.1.hom = R.2.hom ≫ j₂ ∧ (R.1.hom ≫ c₂ = c₁) ∧
      (R.2.hom ≫ (j₂ ≫ c₂) = j₁ ≫ c₁) ∧
      ∃ (s : fiber (x₁ ≫ R.2.hom) ≅ fiber x₂)
        (b : (arithmeticFirstProjection π₂).toMonoidHom.ker),
        ∀ u : π₁ᵉᵗ(x₁), first₂ (continuousConjAut s (fundamentalGroupHom R.2.hom x₁ u)) =
          b.val⁻¹ * expected (first₁ u) * b.val := by
  intro first₁ first₂ expected
  have hscalar (τ : k ≃+* k) : τ = RingEquiv.refl k := by
    let : NeZero p := ⟨hp.ne_zero⟩
    let : Fintype k := Fintype.ofFinite k
    let e := ZMod.ringEquivOfPrime k hp (Nat.card_eq_fintype_card.symm.trans hcard)
    ext a
    obtain ⟨z, rfl⟩ := e.surjective a
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective z
    simp only [map_natCast]
  have hid : Spec.map (CommRingCat.ofHom (RingEquiv.refl k).toRingHom) = 𝟙 (Spec (.of k)) :=
    Spec.map_id _
  have hex := finiteField_tameMixed_unique_curve_isomorphism
    k κ c₁ c₂ j₁ j₂ sigma hprime hr Φ hΦ
  obtain ⟨⟨τ, t, f⟩, ⟨ht, hc, hf, hreal⟩, huniq⟩ := hex
  have hτ := hscalar τ
  subst τ
  rw [hid, Category.comp_id] at hc hf
  refine ⟨⟨t, f⟩, ⟨ht, hc, hf, hreal⟩, ?_⟩
  rintro ⟨v, g⟩ ⟨hv, hvc, hgf, hother⟩
  have hvc' : v.hom ≫ c₂ ≫ Spec.map (CommRingCat.ofHom (RingEquiv.refl k).toRingHom) = c₁ := by
    rw [hid, Category.comp_id]
    exact hvc
  have hgf' : g.hom ≫ (j₂ ≫ c₂) ≫
      Spec.map (CommRingCat.ofHom (RingEquiv.refl k).toRingHom) = j₁ ≫ c₁ := by
    rw [hid, Category.comp_id]
    exact hgf
  exact congrArg Prod.snd (huniq ⟨RingEquiv.refl k, v, g⟩ ⟨hv, hvc', hgf', hother⟩)

end OriginalNativeCuspRayUnits

end EtaleFundamentalGroups.Tame
