/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SectionGaloisNormalization

/-! # The original section normalization over the chosen generic field -/

public section

noncomputable section

open Polynomial

namespace EtaleFundamentalGroups.Kummer

universe u

/-- The section normalization theorem uses the given fraction field of the
whole affine chart, in particular the function field of the ambient curve. -/
theorem smooth_and_finiteEtale_sectionGaloisNormalization_of_isFractionRing
    (B R K L : Type u) [CommRing B] [IsDomain B] [CharZero B] [IsRegularRing B]
    [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    [CommRing R] [IsDomain R] [Algebra B R] [Algebra B[X] R]
    [IsScalarTower B B[X] R] [Algebra.Etale B[X] R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field L]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L] [IsGalois K L]
    (s : R →ₐ[B] B) (hs : RingHom.ker s.toRingHom = Ideal.span {algebraMap B[X] R X}) :
    let a := algebraMap B[X] R X
    let N := integralClosure R L
    (Localization.awayMap (algebraMap R N) a).Etale →
    IsUnit ((Module.finrank K L : ℕ) : B) →
    let : Algebra B N := ((algebraMap R N).comp (algebraMap B R)).toAlgebra
    Algebra.Smooth B N ∧ (Algebra.Etale B (N ⧸ (Ideal.span {algebraMap R N a}).radical) ∧
      Module.Finite B (N ⧸ (Ideal.span {algebraMap R N a}).radical)) := by
  intro a N hAway hUnit hBN
  have ha : Prime a := prime_etale_coordinate_of_section_kernel B R s.toRingHom hs
  let P := Ideal.span ({a} : Set R)
  let : P.IsPrime := Ideal.isPrime_span_singleton_of_prime ha
  let F := FractionRing (Localization.AtPrime P)
  let : Algebra (Localization.AtPrime P) F := OreLocalization.instAlgebra
  let : IsFractionRing R F := SchemeTheory.isFractionRing_of_localizationAtPrime P
  let e : F ≃ₐ[R] K := IsLocalization.algEquiv (nonZeroDivisors R) F K
  let : Algebra F L := ((algebraMap K L).comp e.toRingHom).toAlgebra
  let : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R L r = algebraMap K L (e (algebraMap R F r))
    rw [e.commutes, IsScalarTower.algebraMap_apply R K L]
  have hcomp : (algebraMap F L).comp e.symm.toRingHom =
      (RingHom.id L).comp (algebraMap K L) := by
    apply RingHom.ext
    intro x
    change algebraMap K L (e (e.symm x)) = algebraMap K L x
    rw [e.apply_symm_apply]
  let : FiniteDimensional F L := Module.Finite.of_equiv_equiv
    e.symm.toRingEquiv (RingEquiv.refl L) hcomp
  let : IsGalois F L := IsGalois.of_equiv_equiv (f := e.symm.toRingEquiv)
    (g := RingEquiv.refl L) hcomp
  have hdegree : Module.finrank K L = Module.finrank F L :=
    Algebra.finrank_eq_of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl L) hcomp
  exact smooth_and_finiteEtale_sectionGaloisNormalization B R L s hs hAway (hdegree ▸ hUnit)

end EtaleFundamentalGroups.Kummer
