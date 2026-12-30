/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.IntegrallyClosed.Stability
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SectionGaloisAffineRootCharts
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SectionNeighborhoodCoverage
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SmoothNormalizationFromSectionCharts
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SectionFiniteEtaleBoundary

/-! # Smoothness of the actual Galois normalization of a marked affine chart -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial
open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

/-- A finite Galois cover étale away from a section and of invertible
degree has smooth normalization and finite étale reduced boundary
over the original strictly Henselian regular base. -/
theorem smooth_and_finiteEtale_sectionGaloisNormalization
    (B R L : Type u) [CommRing B] [IsDomain B] [CharZero B] [IsRegularRing B]
    [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    [CommRing R] [IsDomain R] [Algebra B R] [Algebra B[X] R]
    [IsScalarTower B B[X] R] [Algebra.Etale B[X] R] (s : R →ₐ[B] B)
    (hs : RingHom.ker s.toRingHom = Ideal.span {algebraMap B[X] R X}) :
    let a := algebraMap B[X] R X
    let ha := prime_etale_coordinate_of_section_kernel B R s.toRingHom hs
    let P := Ideal.span ({a} : Set R)
    let : P.IsPrime := Ideal.isPrime_span_singleton_of_prime ha
    let K := FractionRing (Localization.AtPrime P)
    ∀ [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
        [FiniteDimensional K L] [IsGalois K L],
      let N := integralClosure R L
      (Localization.awayMap (algebraMap R N) a).Etale →
      IsUnit ((Module.finrank K L : ℕ) : B) →
      let : Algebra B N := ((algebraMap R N).comp (algebraMap B R)).toAlgebra
      Algebra.Smooth B N ∧ (Algebra.Etale B (N ⧸ (Ideal.span {algebraMap R N a}).radical) ∧
      Module.Finite B (N ⧸ (Ideal.span {algebraMap R N a}).radical)) := by
  intro a ha P hP K hL aKL aRL hRKL hFinite hGalois N hAway hUnit hBN
  let : IsScalarTower B R N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.Smooth B B[X] := Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv B (Fin 1))
  let : Algebra.Smooth B R := Algebra.Smooth.comp B B[X] R
  let : IsRegularRing R := Algebra.isRegularRing_of_smooth B R
  let : IsIntegrallyClosed R := IsRegularRing.isIntegrallyClosed R
  let : Algebra (Localization.AtPrime P) K := OreLocalization.instAlgebra
  let : IsFractionRing R K := SchemeTheory.isFractionRing_of_localizationAtPrime P
  let : Module.Finite R N := IsIntegralClosure.finite R K L N
  have hft : Algebra.FiniteType B N :=
    Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  let : Algebra.FinitePresentation B N := Algebra.FinitePresentation.of_finiteType.mp hft
  obtain ⟨V, v, hV, I, hI, m, hm, e⟩ :=
    exists_affine_rootCharts_sectionGaloisNormalization B R L s hs hAway hUnit
  let : IsAffine V.left := hV
  let : Finite I := hI
  let A := Γ(V.left, ⊤)
  let β := (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ V.hom.appTop).hom)
  let : Algebra R A := β.toAlgebra
  let : Algebra B A := (β.comp (algebraMap B R)).toAlgebra
  let : IsScalarTower B R A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.Etale R A := affineEtaleNeighborhood_structureMap_etale V
  have hSmooth : Algebra.Smooth B (A ⊗[R] N) :=
    smooth_tensorProduct_of_affine_rootCharts B R N V m (fun i ↦ (hm i).1) e
  have hsurj : Function.Surjective s := fun x ↦ ⟨algebraMap B R x, s.commutes x⟩
  have hCover (p : PrimeSpectrum R) (hp : a ∈ p.asIdeal) :
      ∃ P : PrimeSpectrum A, PrimeSpectrum.comap (algebraMap R A) P = p := by
    have hp' : RingHom.ker s.toRingHom ≤ p.asIdeal := by
      rw [hs]
      exact (Ideal.span_singleton_le_iff_mem p.asIdeal).mpr hp
    exact exists_prime_of_affine_etaleNeighborhood_of_section s.toRingHom hsurj
      (IsLocalRing.residue B) V v p hp'
  refine ⟨smooth_of_affine_etale_and_away a hAway hSmooth hCover, ?_⟩
  let n := Module.finrank K L
  let W := A ⊗[R] N
  have hBoundary : Algebra.Etale B
      (W ⧸ (Ideal.span {algebraMap A W (algebraMap R A a)}).radical) :=
    etale_reducedBoundary_of_affine_rootCharts B R N V a s hs m n Module.finrank_pos hm e
  let : Algebra N W := Algebra.TensorProduct.rightAlgebra
  let : IsScalarTower B N W := IsScalarTower.of_algebraMap_eq fun b ↦ by
    change algebraMap B A b ⊗ₜ[R] (1 : N) = (1 : A) ⊗ₜ[R] algebraMap B N b
    rw [IsScalarTower.algebraMap_apply B R A, IsScalarTower.algebraMap_apply B R N]
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul (algebraMap B R b)
  let : Algebra.Etale N W := Algebra.Etale.of_equiv (Algebra.TensorProduct.commRight R N A)
  have hCoverW (p : PrimeSpectrum N) (hp : algebraMap R N a ∈ p.asIdeal) :
      ∃ P : PrimeSpectrum W, PrimeSpectrum.comap (algebraMap N W) P = p := by
    obtain ⟨q, hq⟩ := hCover (PrimeSpectrum.comap (algebraMap R N) p) hp
    obtain ⟨P, _, hP⟩ := PrimeSpectrum.exists_tensorProduct_of_comap_eq R A N q p hq
    exact ⟨P, hP⟩
  have haW : algebraMap N W (algebraMap R N a) = algebraMap A W (algebraMap R A a) :=
    (Algebra.TensorProduct.tmul_one_eq_one_tmul a).symm
  exact finiteEtale_reducedBoundary_of_etale_chart a s hs hCoverW (by rw [haW]; exact hBoundary)

end EtaleFundamentalGroups.Kummer
