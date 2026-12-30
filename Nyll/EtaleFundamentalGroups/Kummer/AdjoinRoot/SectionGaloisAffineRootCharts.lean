/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.IntegrallyClosed.Stability
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SectionNormalizationAffineRootCharts
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SectionCoefficientNormalization
import StacksFrontier.RingTheory.DiscreteValuationRing.StrictlyHenselianKummerUnits

/-! # Local Kummer charts for the original Galois normalization -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial
open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

/-- A Galois cover of invertible degree, étale off a marked section, has
the lower-degree Kummer charts on an actual étale neighborhood at that
section. The geometric point is the closed point of the given section
with its own separably closed residue field. -/
theorem exists_affine_rootCharts_sectionGaloisNormalization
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
      (Localization.awayMap (algebraMap R (integralClosure R L)) a).Etale →
      let n := Module.finrank K L
      IsUnit (n : B) →
      let φ := (IsLocalRing.residue B).comp s.toRingHom
      ∃ (V : (Spec (CommRingCat.of R)).Etale)
        (_ : (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom φ))).fiber.obj V),
        IsAffine V.left ∧
        let A := Γ(V.left, ⊤)
        let : Algebra R A :=
          (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ V.hom.appTop).hom).toAlgebra
        ∃ (I : Type u) (_ : Finite I) (m : I → ℕ), (∀ i, 0 < m i ∧ m i ∣ n) ∧
          Nonempty ((A ⊗[R] integralClosure R L) ≃ₐ[A]
            ((i : I) → AdjoinRoot ((X : A[X]) ^ m i - C (algebraMap R A a)))) := by
  intro a ha P hP K hL aKL aRL hRKL hFinite hGalois hAway n hUnit φ
  let : Algebra.Smooth B B[X] := Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv B (Fin 1))
  let : Algebra.Smooth B R := Algebra.Smooth.comp B B[X] R
  let : IsRegularRing R := Algebra.isRegularRing_of_smooth B R
  let : IsIntegrallyClosed R := IsRegularRing.isIntegrallyClosed R
  let : Algebra (Localization.AtPrime P) K := OreLocalization.instAlgebra
  let : IsFractionRing R K := SchemeTheory.isFractionRing_of_localizationAtPrime P
  let : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr (by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K))
  have hleft : Function.LeftInverse s (algebraMap B R) := s.commutes
  obtain ⟨z, hz⟩ := Stacks.StrictlyHenselianKummer.exists_isPrimitiveRoot B hUnit
  let : NeZero n := ⟨Nat.ne_of_gt (Module.finrank_pos (R := K) (M := L))⟩
  have hzR := hz.map_of_injective (f := algebraMap B R) hleft.injective
  let ζ : rootsOfUnity n R := hzR.toRootsOfUnity
  have hζ : IsPrimitiveRoot (ζ.val : R) n := hzR
  let D := AdjoinRoot (Polynomial.X ^ n - C a)
  let T := AdjoinRoot (Polynomial.X ^ n - C (algebraMap R L a))
  let : Algebra D T := rootBaseChangeRootAlgebra R L n a
  let E := integralClosure D T
  obtain ⟨hEtale, hFinite⟩ : Algebra.Etale D E ∧ Module.Finite D E :=
    (finiteEtale_sectionCoordinateGaloisDegree_coefficientNormalization B R L s hs hAway).1
  let : Algebra.Etale D E := hEtale
  let : Module.Finite D E := hFinite
  exact exists_affine_rootCharts_integralClosure_of_section R B L (IsLocalRing.ResidueField B)
    s.toRingHom hleft.surjective (IsLocalRing.residue B) a ha hs n Module.finrank_pos ζ hζ

end EtaleFundamentalGroups.Kummer
