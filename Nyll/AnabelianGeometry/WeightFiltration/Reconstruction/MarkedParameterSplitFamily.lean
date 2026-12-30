/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterOpenSectionCoverage
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterGenericPointSpreading
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.TotallySplit

/-! # Geometric points of the split affine parameter scheme near the generic point -/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped TensorProduct

namespace AlgebraicGeometry

universe u

/-- If all generic points of a split affine parameter scheme extend to sections,
then the same sections account for every field-valued point over some generic open. -/
theorem exists_open_fieldPoint_eq_section_of_split_genericFibre
    {R K D : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CommRing D] [Algebra R D]
    [Algebra.FiniteType R D] [Algebra.IsFiniteSplit K (K ⊗[R] D)]
    (sectionAlg : ((K ⊗[R] D) →ₐ[K] K) → D →ₐ[R] R)
    (hSection : ∀ i, (Algebra.ofId R K).comp (sectionAlg i) =
      (i.restrictScalars R).comp Algebra.TensorProduct.includeRight) :
    let f := Spec.algebraMap R D
    let sections (i : (K ⊗[R] D) →ₐ[K] K) :=
      Spec.map (CommRingCat.ofHom (sectionAlg i).toRingHom)
    ∃ U : (Spec (.of R)).Opens, genericPoint (Spec (.of R)) ∈ U ∧
      ∀ (κ : Type u) [Field κ] (p : Spec (.of κ) ⟶ Spec (.of D)),
        f (p (IsLocalRing.closedPoint κ)) ∈ U → ∃ i, p = (p ≫ f) ≫ sections i := by
  intro f sections
  let η := genericPoint (Spec (.of R))
  let g := Spec.algebraMap R K
  let F := K ⊗[R] D
  let q := pullbackSpecIso R K D
  let e := Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum K F
  have : IsArtinianRing F := isArtinian_of_tower K inferInstance
  let : Finite (F →ₐ[K] K) := Finite.of_equiv _ e.symm
  have hSections (i : F →ₐ[K] K) : sections i ≫ f = 𝟙 _ := by
    dsimp only [sections, f, Spec.algebraMap]
    have h : (sectionAlg i).toRingHom.comp (algebraMap R D) = RingHom.id R :=
      RingHom.ext (sectionAlg i).commutes
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, h, CommRingCat.ofHom_id, Spec.map_id]
  have hη : g (IsLocalRing.closedPoint K) = η := by
    rw [show η = (⊥ : PrimeSpectrum R) from genericPoint_eq_bot_of_affine (.of R),
      show IsLocalRing.closedPoint K = (⊥ : PrimeSpectrum K) from Subsingleton.elim _ _]
    apply PrimeSpectrum.ext
    change (RingHom.ker (algebraMap R K)) = ⊥
    exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)
  have hCover (x : Spec (.of D)) (hx : f x = η) : ∃ i, x ∈ Set.range (sections i) := by
    have hx' : x ∈ Set.range (pullback.snd g f) := by
      rw [Scheme.Pullback.range_snd]
      exact ⟨IsLocalRing.closedPoint K, hη.trans hx.symm⟩
    obtain ⟨y, rfl⟩ := hx'
    let i := e.symm (q.hom y)
    have hpoint : (Spec.map (CommRingCat.ofHom i.toRingHom)) (IsLocalRing.closedPoint K) =
        q.hom y := by
      rw [show IsLocalRing.closedPoint K = (⊥ : PrimeSpectrum K) from Subsingleton.elim _ _]
      exact e.apply_symm_apply _
    have hmap : Spec.map (CommRingCat.ofHom i.toRingHom) ≫ q.inv ≫ pullback.snd g f =
        g ≫ sections i := by
      rw [show q.inv ≫ pullback.snd g f =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
          D →ₐ[R] F).toRingHom) from pullbackSpecIso_inv_snd R K D]
      dsimp only [g, sections, Spec.algebraMap]
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun s : D →ₐ[R] K => Spec.map (CommRingCat.ofHom s.toRingHom))
        (hSection i).symm
    refine ⟨i, η, ?_⟩
    let x₀ : Spec (.of K) := IsLocalRing.closedPoint K
    have hy : q.inv (q.hom y) = y :=
      congrArg (fun a : pullback g f ⟶ pullback g f => a y) q.hom_inv_id
    calc
      (sections i) η = (g ≫ sections i) x₀ := congrArg (sections i) hη.symm
      _ = (Spec.map (CommRingCat.ofHom i.toRingHom) ≫ q.inv ≫ pullback.snd g f) x₀ :=
        congrArg (fun a : Spec (.of K) ⟶ Spec (.of D) => a x₀) hmap.symm
      _ = (pullback.snd g f) (q.inv (q.hom y)) :=
        congrArg (fun z => (pullback.snd g f) (q.inv z)) hpoint
      _ = _ := congrArg (pullback.snd g f) hy
  have hFP : Algebra.FinitePresentation R D :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let : LocallyOfFinitePresentation f :=
    (LocallyOfFinitePresentation.SpecMap_iff (CommRingCat.ofHom (algebraMap R D))).mpr
      (RingHom.finitePresentation_algebraMap.mpr hFP)
  let : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing R D
  let : IsLocallyNoetherian (Spec (.of D)) :=
    (isLocallyNoetherian_Spec (R := .of D)).mpr inferInstance
  exact f.exists_generic_open_fieldPoint_eq_section sections hSections (genericPoint_spec _) hCover

end AlgebraicGeometry

namespace AnabelianGeometry.WeightFiltration

open AlgebraicGeometry

universe u

/-- Over a principal open every point of a split finite-type affine
parameter scheme is the reduction of a point of its generic fibre. -/
theorem exists_away_finiteTypeAlgebra_genericPointCoverage
    {R K D : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CommRing D] [Algebra R D]
    [Algebra.FiniteType R D] [Algebra.IsFiniteSplit K (K ⊗[R] D)] :
    let F := K ⊗[R] D
    ∃ (r : R), r ≠ 0 ∧
        let S := Localization.Away r
        let T := S ⊗[R] D
        ∃ (sections : (F →ₐ[K] K) → D →ₐ[R] S) (d : S), d ≠ 0 ∧
          ∀ (κ : Type u) [Field κ] (p : Spec (.of κ) ⟶ Spec (.of T)),
            (Spec.algebraMap S T) (p (IsLocalRing.closedPoint κ)) ∈
                PrimeSpectrum.basicOpen d →
              ∃ i : F →ₐ[K] K,
                p = (p ≫ Spec.algebraMap S T) ≫ Spec.map (CommRingCat.ofHom
                  (AlgHom.liftEquiv R S D S (sections i)).toRingHom) := by
  intro F
  classical
  let : CommRing F := inferInstanceAs (CommRing (K ⊗[R] D))
  let : Algebra K F := inferInstanceAs (Algebra K (K ⊗[R] D))
  let : Algebra.IsFiniteSplit K F := inferInstanceAs
    (Algebra.IsFiniteSplit K (K ⊗[R] D))
  have hEquiv : ∃ n : ℕ, Nonempty (F ≃ₐ[K] Fin n → K) := by
    exact Algebra.IsFiniteSplit.nonempty_algEquiv_fun K (K ⊗[R] D)
  obtain ⟨_, ⟨eSplit⟩⟩ := hEquiv
  let : Module.Finite K F := Module.Finite.of_surjective eSplit.symm.toLinearMap
    eSplit.symm.surjective
  have : IsArtinianRing F := IsArtinianRing.of_finite K F
  let I := F →ₐ[K] K
  let : Finite I := Finite.of_equiv _
    (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum K F).symm
  let generic (i : I) : D →ₐ[R] K :=
    (i.restrictScalars R).comp Algebra.TensorProduct.includeRight
  obtain ⟨r, hr, toGeneric, sections, hSections⟩ :=
    exists_away_finiteTypeAlgHom_of_finite_family generic
  let S := Localization.Away r
  let T := S ⊗[R] D
  let : CommRing T := inferInstanceAs (CommRing (Localization.Away r ⊗[R] D))
  let : Algebra S T := inferInstanceAs (Algebra (Localization.Away r) (Localization.Away r ⊗[R] D))
  let : Algebra S K := toGeneric.toRingHom.toAlgebra
  have : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq fun a =>
    (toGeneric.commutes a).symm
  have : IsDomain S := Localization.Away.isDomain hr
  have : IsFractionRing S K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers r) S K
  let e := Algebra.TensorProduct.cancelBaseChange R S K K D
  let : Algebra.IsFiniteSplit K (K ⊗[S] T) := Algebra.IsFiniteSplit.of_algEquiv e.symm
  let index (i : (K ⊗[S] T) →ₐ[K] K) : I := i.comp e.symm.toAlgHom
  let sec (i : (K ⊗[S] T) →ₐ[K] K) : T →ₐ[S] S :=
    AlgHom.liftEquiv R S D S (sections (index i))
  have hSec (i : (K ⊗[S] T) →ₐ[K] K) : (Algebra.ofId S K).comp (sec i) =
      (i.restrictScalars S).comp Algebra.TensorProduct.includeRight := by
    apply Algebra.TensorProduct.ext_ring (R := R)
    ext x
    change toGeneric ((AlgHom.liftEquiv R S D S (sections (index i))) (1 ⊗ₜ[R] x)) =
      i (1 ⊗ₜ[S] (1 ⊗ₜ[R] x))
    rw [AlgHom.liftEquiv_tmul, one_smul]
    have hx := DFunLike.congr_fun (hSections (index i)) x
    change toGeneric (sections (index i) x) = i (e.symm (1 ⊗ₜ[R] x)) at hx
    exact hx.trans (congrArg i
      (Algebra.TensorProduct.cancelBaseChange_symm_tmul R S K K D (1 : K) x))
  obtain ⟨U, hη, hU⟩ := exists_open_fieldPoint_eq_section_of_split_genericFibre sec hSec
  let η := genericPoint (Spec (.of S))
  obtain ⟨_, ⟨d, rfl⟩, hd, hSub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show η ∈ U from hη) U.is_open'
  have hd₀ : d ≠ 0 := by
    intro h
    have hmem : η ∈ PrimeSpectrum.basicOpen d := hd
    rw [h, PrimeSpectrum.basicOpen_zero] at hmem
    exact hmem
  refine ⟨r, hr, sections, d, hd₀, fun κ _ p hp => ?_⟩
  obtain ⟨i, hi⟩ := hU κ p (hSub hp)
  exact ⟨index i, hi⟩

/-- After localizing the coefficient ring, every point of a marked parameter
scheme over a further principal open is the reduction of a generic point.
The sections and their equations are those of the original parameter algebra. -/
theorem exists_away_markedParameter_genericPointCoverage
    {R K V E : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Finite V]
    (equations : E → MvPolynomial V R)
    [Algebra.IsFiniteSplit K (K ⊗[R] (MvPolynomial V R ⧸ markedIsomEquationIdeal equations))] :
    let D := MvPolynomial V R ⧸ markedIsomEquationIdeal equations
    let F := K ⊗[R] D
    ∃ (r : R), r ≠ 0 ∧
        let S := Localization.Away r
        let T := S ⊗[R] D
        ∃ (sections : (F →ₐ[K] K) → D →ₐ[R] S) (d : S), d ≠ 0 ∧
          ∀ (κ : Type u) [Field κ] (p : Spec (.of κ) ⟶ Spec (.of T)),
            (Spec.algebraMap S T) (p (IsLocalRing.closedPoint κ)) ∈
                PrimeSpectrum.basicOpen d →
              ∃ i : F →ₐ[K] K,
                p = (p ≫ Spec.algebraMap S T) ≫ Spec.map (CommRingCat.ofHom
                  (AlgHom.liftEquiv R S D S (sections i)).toRingHom) := by
  intro D F
  exact exists_away_finiteTypeAlgebra_genericPointCoverage (R := R) (K := K) (D := D)

end AnabelianGeometry.WeightFiltration
