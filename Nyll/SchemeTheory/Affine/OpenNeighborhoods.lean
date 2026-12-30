/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.SurjectiveOnStalks
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import StacksFrontier.AlgebraicGeometry.Divisors.Norm.NonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Finite
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.GenericallyFinite
public import StacksFrontier.RingTheory.MinimalPrimes.Reduced
import StacksFrontier.AlgebraicGeometry.Properties.FiniteSetInBasicOpen
public import Nyll.SchemeTheory.Descent.FiniteFlatAffine

/-!
# Affine neighborhoods and generic finiteness

Finite sets admit common affine neighborhoods under finite flat descent.
Separated quasi-finite morphisms become finite on a nonempty open neighborhood
of each minimal prime.
-/

@[expose] public section

section

namespace AlgebraicGeometry.IsAffineOpen

universe u

open CategoryTheory AlgebraicGeometry

/-- A field-valued preimmersion at a generic point of a reduced scheme is a localization. -/
theorem isLocalization_primeCompl_of_isPreimmersion_of_forall_specializes
    {X : Scheme.{u}} [IsReduced X] {V : X.Opens} (hV : IsAffineOpen V)
    (x : X) (hxV : x ∈ V) (hmax : ∀ y : X, y ⤳ x → y = x)
    (F : Type u) [Field F] (φ : Spec (CommRingCat.of F) ⟶ X) [IsPreimmersion φ]
    (hφx : φ.base (IsLocalRing.closedPoint F) = x)
    [Algebra Γ(X, V) F]
    (hφ : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) F)) ≫ hV.fromSpec = φ) :
    IsLocalization (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl F := by
  let A := Γ(X, V)
  let a : A →+* F := algebraMap A F
  let g := Spec.map (CommRingCat.ofHom a)
  let q := IsLocalRing.closedPoint F
  let p := PrimeSpectrum.comap a q
  have hpoint : hV.fromSpec p = x := by
    change (g ≫ hV.fromSpec) q = x
    rw [show g ≫ hV.fromSpec = φ from hφ]
    exact hφx
  have hprime : hV.primeIdealOf ⟨x, hxV⟩ = p :=
    hV.fromSpec.isOpenEmbedding.injective
      ((hV.fromSpec_primeIdealOf ⟨x, hxV⟩).trans hpoint.symm)
  rw [hprime]
  have hmin : p.asIdeal ∈ minimalPrimes A := by
    rw [minimalPrimes_eq_minimals]
    refine ⟨p.isPrime, fun J hJ hJp ↦ ?_⟩
    let r : PrimeSpectrum A := ⟨J, hJ⟩
    have hr : hV.fromSpec r ⤳ x :=
      hpoint ▸ ((PrimeSpectrum.le_iff_specializes r p).mp hJp).map hV.fromSpec.continuous
    have heq : r = p := hV.fromSpec.isOpenEmbedding.injective ((hmax _ hr).trans hpoint.symm)
    exact (congrArg PrimeSpectrum.asIdeal heq).symm.le
  have : IsPreimmersion (g ≫ hV.fromSpec) := by
    rw [show g ≫ hV.fromSpec = φ from hφ]
    infer_instance
  have hg : IsPreimmersion g := IsPreimmersion.of_comp g hV.fromSpec
  have hsurj : a.SurjectiveOnStalks :=
    ((IsPreimmersion.SpecMap_iff (CommRingCat.ofHom a)).mp hg).2
  have hUnits : q.asIdeal.primeCompl ≤ IsUnit.submonoid F := by
    intro b hb
    change b ∉ q.asIdeal at hb
    change IsUnit b
    exact isUnit_iff_ne_zero.mpr fun h ↦ hb (h.symm ▸ q.asIdeal.zero_mem)
  let e : Localization.AtPrime q.asIdeal ≃ₐ[F] F :=
    (IsLocalization.atUnits F q.asIdeal.primeCompl (S := Localization.AtPrime q.asIdeal)
      hUnits).symm
  let toField : Localization.AtPrime p.asIdeal →ₐ[A] F :=
    { __ := e.toRingEquiv.toRingHom.comp (Localization.localRingHom p.asIdeal q.asIdeal a rfl)
      commutes' := fun r ↦ by
        change e (Localization.localRingHom p.asIdeal q.asIdeal a rfl (algebraMap _ _ r)) = a r
        erw [Localization.localRingHom_to_map]
        exact e.commutes (a r) }
  let : Field (Localization.AtPrime p.asIdeal) :=
    (isField_localizationAtPrime_of_minimal A p.asIdeal hmin).toField
  have hToField : Function.Surjective toField := e.surjective.comp (hsurj q.asIdeal q.isPrime)
  exact IsLocalization.isLocalization_of_algEquiv _
    (AlgEquiv.ofBijective toField ⟨toField.injective, hToField⟩)

end AlgebraicGeometry.IsAffineOpen
end

namespace AlgebraicGeometry

universe u

/-- A finite set in an open subscheme of an affine scheme
lies in an affine open of that subscheme. -/
theorem exists_isAffineOpen_subset_of_finite_of_isAffine
    {X : Scheme.{u}} [IsAffine X] (V : X.Opens) (F : Set V.toScheme) (hF : F.Finite) :
    ∃ W : (V.toScheme).Opens, IsAffineOpen W ∧ F ⊆ (W : Set V.toScheme) := by
  let E : Set X := (fun x : V.toScheme ↦ x.val) '' F
  have hE : E.Finite := hF.image _
  have hEV : E ⊆ (V : Set X) := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  obtain ⟨r, hEr, hrV⟩ := (isAffineOpen_top X).exists_basicOpen_subset_of_finite hE
    (Set.subset_univ _) V hEV
  refine ⟨V.ι ⁻¹ᵁ X.basicOpen r, ?_, fun x hx ↦ hEr ⟨x, hx, rfl⟩⟩
  rw [← V.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι, inf_eq_right.mpr hrV]
  exact (isAffineOpen_top X).basicOpen r

end AlgebraicGeometry

namespace AlgebraicGeometry

universe u
open CategoryTheory CategoryTheory.Limits

/-- If the fibres over a finite set lie in a common affine open of a finite flat cover,
the finite set lies in an affine open of the base. -/
theorem exists_isAffineOpen_forall_mem_of_forall_preimage_mem_of_isFinite_of_flat_of_surjective
    {X Y : Scheme.{u}} (p : X ⟶ Y) [IsFinite p] [Flat p]
    [LocallyOfFinitePresentation p] [Surjective p]
    (S : Finset Y) (W : X.Opens) (hW : IsAffineOpen W) (hSW : ∀ x : X, p.base x ∈ S → x ∈ W) :
    ∃ V : Y.Opens, IsAffineOpen V ∧ ∀ y ∈ S, y ∈ V := by
  classical
  let T : Y.Opens := ⟨((p : X → Y) '' (W : Set X)ᶜ)ᶜ,
    (p.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
  let E : Set X := p ⁻¹' (S : Set Y)
  have hE : E.Finite := p.finite_preimage S.finite_toSet
  have hET : E ⊆ (p ⁻¹ᵁ T : Set X) := by
    intro x hx
    change p x ∉ (p : X → Y) '' (W : Set X)ᶜ
    rintro ⟨y, hy, hxy⟩
    refine hy (hSW y ?_)
    change p x ∈ S at hx
    rwa [hxy]
  obtain ⟨r, hrE, hrT⟩ :=
    hW.exists_basicOpen_subset_of_finite hE (fun x hx ↦ hSW x hx) (p ⁻¹ᵁ T) hET
  let D := X.basicOpen r
  have hD : IsAffineOpen D := hW.basicOpen r
  let R := pullback p p
  let s : R ⟶ X := pullback.fst p p
  let t : R ⟶ X := pullback.snd p p
  have hst : s ≫ p = t ≫ p := pullback.condition
  have hpoints (z : R) : p (s z) = p (t z) := congrArg (fun f : R ⟶ Y ↦ f z) hst
  have hle : s ⁻¹ᵁ D ≤ t ⁻¹ᵁ W := by
    intro z hz
    by_contra hzW
    have hzT := hrT hz
    exact hzT ⟨t z, hzW, (hpoints z).symm⟩
  let a := t.appLE W (s ⁻¹ᵁ D) hle r
  have ha : R.basicOpen a = s ⁻¹ᵁ D ⊓ t ⁻¹ᵁ D :=
    Scheme.basicOpen_appLE t (s ⁻¹ᵁ D) W hle r
  have : Stacks.Morphisms.IsFiniteLocallyFree s :=
    (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation s).mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  have hpD : IsAffineOpen (s ⁻¹ᵁ D) := IsAffineHom.isAffine_preimage D hD
  obtain ⟨hfinite, hprojective⟩ := finite_projective_app_of_isFiniteLocallyFree s hD
  let : Algebra Γ(X, D) Γ(R, s ⁻¹ᵁ D) := (s.app D).hom.toAlgebra
  let : Module.Finite Γ(X, D) Γ(R, s ⁻¹ᵁ D) := hfinite
  let : Module.Projective Γ(X, D) Γ(R, s ⁻¹ᵁ D) := hprojective
  let n := Algebra.projectiveNorm Γ(X, D) a
  let U := X.basicOpen n
  have hU (x : X) : x ∈ U ↔ ∀ y : X, p y = p x → y ∈ D := by
    constructor
    · intro hx y hy
      have hall := (mem_basicOpen_projectiveNorm_iff s hD hpD hfinite hprojective a
        (X.basicOpen_le n hx)).mp hx
      obtain ⟨z, hzx, hzy⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := p) x y hy.symm
      have hz := hall z hzx
      rw [ha] at hz
      exact hzy ▸ hz.2
    · intro hall
      have hx := hall x rfl
      refine (mem_basicOpen_projectiveNorm_iff s hD hpD hfinite hprojective a hx).mpr ?_
      intro z hz
      rw [ha]
      exact ⟨hall _ (congrArg (fun y : X ↦ p y) hz),
        hall _ ((hpoints z).symm.trans (congrArg (fun y : X ↦ p y) hz))⟩
  let V : Y.Opens := ⟨((p : X → Y) '' (D : Set X)ᶜ)ᶜ,
    (p.isClosedMap _ D.isOpen.isClosed_compl).isOpen_compl⟩
  have hpV : p ⁻¹ᵁ V = U := by
    ext x
    change (p x ∉ (p : X → Y) '' (D : Set X)ᶜ) ↔ x ∈ U
    rw [hU]
    constructor
    · intro hx y hxy
      by_contra hy
      exact hx ⟨y, hy, hxy⟩
    · rintro hall ⟨y, hy, hxy⟩
      exact hy (hall y hxy)
  have hV : IsAffineOpen V := isAffineOpen_of_finite_flat_surjective_preimage p V (by
    rw [hpV]
    exact hD.basicOpen n)
  refine ⟨V, hV, fun y hy ↦ ?_⟩
  change y ∉ (p : X → Y) '' (D : Set X)ᶜ
  rintro ⟨x, hx, hxy⟩
  exact hx (hrE (show p x ∈ S by rwa [hxy]))

end AlgebraicGeometry
end

namespace AlgebraicGeometry.LocallyQuasiFinite

universe u

open CategoryTheory TopologicalSpace

/-- Near a minimal prime of an affine base, a separated quasi-finite morphism is finite. -/
theorem exists_not_mem_isFinite_morphismRestrict_basicOpen_of_mem_minimalPrimes
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType f] [LocallyQuasiFinite f] [IsSeparated f] [QuasiCompact f]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    ∃ r : R, r ∉ p ∧ IsFinite (f ∣_ PrimeSpectrum.basicOpen r) := by
  let q : PrimeSpectrum R := ⟨p, Ideal.IsMinimalPrime.isPrime hp⟩
  have hq : q ∈ genericPoints (Spec (CommRingCat.of R)) := by
    change closure ({q} : Set (PrimeSpectrum R)) ∈ irreducibleComponents (PrimeSpectrum R)
    rw [← PrimeSpectrum.vanishingIdeal_mem_minimalPrimes, PrimeSpectrum.vanishingIdeal_singleton]
    exact hp
  obtain ⟨V, hqV, hfin⟩ :=
    (finite_preimage_singleton_iff_exists_affine_open_isFinite_restrict f q hq).mp
      (f.finite_preimage_singleton q)
  obtain ⟨_, ⟨r, rfl⟩, hqr, hrV⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hqV V.val.isOpen
  refine ⟨r, (PrimeSpectrum.mem_basicOpen r q).mp hqr, ?_⟩
  let W : (Spec (CommRingCat.of R)).Opens := PrimeSpectrum.basicOpen r
  let V' : V.val.toScheme.Opens := V.val.ι ⁻¹ᵁ W
  have hImage : V.val.ι ''ᵁ V' = W := by
    change V.val.ι ''ᵁ (V.val.ι ⁻¹ᵁ W) = W
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hrV
  have : IsZariskiLocalAtTarget (@IsFinite : MorphismProperty Scheme.{u}) :=
    isZariskiLocalAtTarget_isFinite
  have : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{u}) :=
    isZariskiLocalAtTarget_isFinite.toRespects
  have hRestrict := IsZariskiLocalAtTarget.restrict hfin V'
  have h := (MorphismProperty.arrow_mk_iso_iff @IsFinite
    (morphismRestrictRestrict f V.val V')).mp hRestrict
  rwa [hImage] at h

end AlgebraicGeometry.LocallyQuasiFinite
