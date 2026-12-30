/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.IntegrallyClosed.Stability
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.ReducedSectionBoundary
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RootNormalizationGenericFiber
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SectionRootNormalization
import StacksFrontier.RingTheory.Nagata.PthRoot

/-! # The finite étale normalization in the coefficient-root presentation -/

@[expose] public section

noncomputable section

open Polynomial
open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

/-- Transport both properties along the same algebra isomorphism. -/
private theorem finiteEtale_of_coordinate_equiv {A C E : Type u}
    [CommRing A] [CommRing C] [CommRing E] [Algebra A C] [Algebra A E]
    [Algebra.Etale A C] [Module.Finite A C] (e : C ≃ₐ[A] E) :
    Algebra.Etale A E ∧ Module.Finite A E :=
  ⟨Algebra.Etale.of_equiv e, Module.Finite.equiv e.toLinearEquiv⟩

/-- For the root chart at a section, the normalization in the algebra
obtained by taking the root in the cover field is finite étale over the
root chart and smooth over the original base. Its reduced inverse image of
the original section is finite étale over that base. The coefficient-root
presentation is the one carrying the original root scalings. -/
theorem finiteEtale_sectionCoordinateGaloisDegree_coefficientNormalization
    (B R L : Type u) [CommRing B] [IsDomain B] [CharZero B] [IsRegularRing B]
    [CommRing R] [IsDomain R] [Algebra B R] [Algebra B[X] R]
    [IsScalarTower B B[X] R] [Algebra.Etale B[X] R] (s : R →ₐ[B] B)
    (hs : RingHom.ker s.toRingHom = Ideal.span {algebraMap B[X] R X}) :
    let p := algebraMap B[X] R X
    let hp := prime_etale_coordinate_of_section_kernel B R s.toRingHom hs
    let P := Ideal.span ({p} : Set R)
    let : P.IsPrime := Ideal.isPrime_span_singleton_of_prime hp
    let V := Localization.AtPrime P
    let K := FractionRing V
    ∀ [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
      [FiniteDimensional K L] [IsGalois K L],
      (Localization.awayMap (algebraMap R (integralClosure R L)) p).Etale →
      let n := Module.finrank K L
      let D := AdjoinRoot (Polynomial.X ^ n - C p)
      let T := AdjoinRoot (Polynomial.X ^ n - C (algebraMap R L p))
      let : Algebra D T := rootBaseChangeRootAlgebra R L n p
      let E := integralClosure D T
      let : Algebra B E := ((algebraMap D E).comp (algebraMap B D)).toAlgebra
      (Algebra.Etale D E ∧ Module.Finite D E) ∧ Algebra.Smooth B E ∧
        (Algebra.Etale B (E ⧸ (Ideal.span {algebraMap D E (algebraMap R D p)}).radical) ∧
          Module.Finite B (E ⧸ (Ideal.span {algebraMap D E (algebraMap R D p)}).radical)) := by
  intro p hp P hP V K hFieldL aKL aRL hRKL hFiniteL hGaloisL hAway n D T aDT E aBE
  let : Algebra.Smooth B B[X] := Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv B (Fin 1))
  let : Algebra.Smooth B R := Algebra.Smooth.comp B B[X] R
  let : IsRegularRing R := Algebra.isRegularRing_of_smooth B R
  let : IsIntegrallyClosed R := IsRegularRing.isIntegrallyClosed R
  let hn : 0 < n := Module.finrank_pos
  let q := Ideal.span {AdjoinRoot.root (Polynomial.X ^ n - C p)}
  let : q.IsPrime := Ideal.isPrime_span_singleton_of_prime (prime_adjoinRoot_root_of_prime hn hp)
  let : q.LiesOver P := span_root_liesOver_span_radicand hn hp
  let W := Localization.AtPrime q
  let : Algebra V W := Localization.AtPrime.algebraOfLiesOver P q
  let : IsDomain D := isDomain_adjoinRoot_X_pow_sub_C_of_prime hn _ hp
  let : IsDomain W := (adjoinRootLocalizationAtRootPrime_dvr hn hp).choose
  let : IsDiscreteValuationRing W := (adjoinRootLocalizationAtRootPrime_dvr hn hp).choose_spec
  let Rn := AdjoinRoot (Polynomial.X ^ n - C (algebraMap R V p))
  let eLocal : Rn ≃ₐ[V] W := adjoinRootLocalizationAtRootPrimeAlgEquiv hn hp
  let : Module.Free V Rn :=
    @AlgebraicGeometry.standardTamelyRamifiedAlgebra_free _ _ (algebraMap R V p) _ ⟨hn.ne'⟩
  let : Module.Free V W := Module.Free.of_equiv eLocal.toLinearEquiv
  let F := FractionRing W
  let : Algebra V K := OreLocalization.instAlgebra
  let : IsFractionRing R K := SchemeTheory.isFractionRing_of_localizationAtPrime P
  let : Algebra W F := OreLocalization.instAlgebra
  let : IsFractionRing D F := SchemeTheory.isFractionRing_of_localizationAtPrime q
  let : Algebra K F := FractionRing.liftAlgebra V F
  let : IsScalarTower V K F := FractionRing.isScalarTower_liftAlgebra V F
  let : IsScalarTower R V F := IsScalarTower.to₁₂₄ R V W F
  let : IsScalarTower R K F := IsScalarTower.to₁₃₄ R V K F
  let G := F ⊗[K] L
  let : Algebra D G := genericTensorProductLeftScalarAlgebra
  have h := finiteEtale_sectionCoordinateGaloisDegree_normalization B R L s hs hAway
  let : Module.Finite D (integralClosure D G) := h.2.2.1
  let : Algebra.Etale D (integralClosure D G) := h.2.2.2.1
  let e : T ≃ₐ[D] G := rootNormalizationGenericTensorAlgEquiv R K F L p n hn
  let eN : integralClosure D G ≃ₐ[D] E := e.mapIntegralClosure.symm
  obtain ⟨hEtale, hFinite⟩ :=
    finiteEtale_of_coordinate_equiv (A := D) (C := ↥(integralClosure D G)) (E := ↥E) eN
  let : Algebra.Smooth B D := h.1
  let : IsScalarTower B D E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨eRoot⟩ := h.2.1
  refine ⟨⟨hEtale, hFinite⟩, Algebra.Smooth.comp B D E, ?_⟩
  have hpow : (algebraMap D E (AdjoinRoot.root (Polynomial.X ^ n - C p))) ^ n =
      algebraMap D E (algebraMap R D p) := by
    rw [← map_pow, Stacks.Nagata.PthRootDescent.root_pow_eq]
  exact hpow ▸ finiteEtale_reduced_kummer_boundary
    (AdjoinRoot.root (Polynomial.X ^ n - C p)) eRoot n hn

end EtaleFundamentalGroups.Kummer
