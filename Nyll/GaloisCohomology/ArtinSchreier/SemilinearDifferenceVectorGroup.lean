/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ArtinSchreier.SemilinearDifferencePolynomial
public import Nyll.SchemeTheory.GroupSchemes.EtaleGroupPointSurjectivity
public import Nyll.SchemeTheory.GroupSchemes.VectorGroup
public import Mathlib.RingTheory.FinitePresentation

/-!
# Semilinear Frobenius differences on the actual vector group

The concrete polynomial morphism has derivative minus the identity. Its
point formula retains the original coefficient algebra on every test
scheme; it is an etale group homomorphism for an arbitrary matrix.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite MvPolynomial
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped BigOperators CategoryTheory.MonObj

namespace ArtinSchreierTheory

variable {Jdx K : Type*} [Fintype Jdx] [CommRing K]

/-- Finite presentation upgrades the proved infinitesimal lifting to etaleness. -/
theorem matrixFrobeniusPolynomialMap_etale [IsNoetherianRing K]
    (p : ℕ) [Fact p.Prime] (hp : (p : K) = 0) (A : Jdx → Jdx → K) :
    (matrixFrobeniusPolynomialMap p A).toRingHom.Etale := by
  let h := (matrixFrobeniusPolynomialMap p A).toRingHom
  have hC : h.comp (C : K →+* MvPolynomial Jdx K) = C := by
    apply RingHom.ext
    exact matrixFrobeniusPolynomialMap_C p A
  have hftC : (C : K →+* MvPolynomial Jdx K).FiniteType :=
    RingHom.finiteType_algebraMap.mpr inferInstance
  have hft : h.FiniteType := RingHom.FiniteType.of_comp_finiteType (hC.symm ▸ hftC)
  have hfp : h.FinitePresentation := RingHom.FinitePresentation.of_finiteType.mp hft
  let := h.toAlgebra
  exact ⟨matrixFrobeniusPolynomialMap_formallyEtale p hp A, hfp⟩

/-- The matrix Frobenius difference is additive, including over zero test rings. -/
def matrixFrobeniusDifferenceAddHom (p : ℕ) [Fact p.Prime]
    (hp : (p : K) = 0) (A : Jdx → Jdx → K) : (Jdx → K) →+ (Jdx → K) where
  toFun := matrixFrobeniusDifference p A
  map_zero' := by
    funext i
    simp only [matrixFrobeniusDifference, Pi.zero_apply,
      zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, Finset.sum_const_zero, sub_zero]
  map_add' x y := by
    funext i
    have hpow (j : Jdx) : (x j + y j) ^ p = x j ^ p + y j ^ p := by
      obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) (x j) (y j)
      rw [hr, hp, zero_mul, zero_mul, zero_mul, add_zero]
    simp only [matrixFrobeniusDifference, Pi.add_apply, hpow, mul_add, Finset.sum_add_distrib]
    abel

end ArtinSchreierTheory

namespace AlgebraicGeometry.GroupSchemes

open ArtinSchreierTheory SchemeTheory.Affine.ScalarQuotientSchemePresheaf

universe u

variable {K : Type u} [CommRing K] (n p : ℕ) (A : Fin n → Fin n → K)

/-- The actual polynomial morphism over the original coefficient spectrum. -/
def matrixFrobeniusVectorMorphism : (vectorGroup K n).X ⟶ (vectorGroup K n).X :=
  (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom
    (matrixFrobeniusPolynomialMap p A)).op

/-- On every test scheme this morphism is the original matrix Frobenius difference. -/
theorem matrixFrobeniusVectorMorphism_points
    (T : Over (Spec (CommRingCat.of K))) (x : T ⟶ (vectorGroup K n).X) :
    vectorGroupPointEquiv K n T (x ≫ matrixFrobeniusVectorMorphism n p A) =
      Multiplicative.ofAdd (matrixFrobeniusDifference p
        (fun i j => algebraMap K (sectionsAlgebra K T) (A i j))
        (Multiplicative.toAdd (vectorGroupPointEquiv K n T x))) := by
  apply Multiplicative.toAdd.injective
  funext i
  have hpost := affinePointEquiv_symm_postcomp
    (B := CommAlgCat.of K (MvPolynomial (Fin n) K))
    (B' := CommAlgCat.of K (MvPolynomial (Fin n) K)) x
    (matrixFrobeniusPolynomialMap p A)
  have hi := congrArg (fun h : MvPolynomial (Fin n) K →ₐ[K] sectionsAlgebra K T =>
    h (X i)) hpost
  refine hi.trans ?_
  change ((affinePointEquiv (CommAlgCat.of K (MvPolynomial (Fin n) K)) T).symm x)
      (matrixFrobeniusPolynomialMap p A (X i)) = _
  rw [matrixFrobeniusPolynomialMap_X, map_sub, map_sum]
  simp only [map_mul, map_pow, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
  rfl

/-- The polynomial morphism is an actual homomorphism of vector groups. -/
def matrixFrobeniusVectorHom [Fact p.Prime] (hp : (p : K) = 0) :
    vectorGroup K n ⟶ vectorGroup K n := by
  let φ := matrixFrobeniusVectorMorphism n p A
  have hpT (T : Over (Spec (CommRingCat.of K))) : (p : sectionsAlgebra K T) = 0 := by
    rw [← map_natCast (algebraMap K (sectionsAlgebra K T)) p, hp, map_zero]
  have hone (T : Over (Spec (CommRingCat.of K))) : (1 : T ⟶ (vectorGroup K n).X) ≫ φ = 1 := by
    apply (vectorGroupPointEquiv K n T).injective
    rw [matrixFrobeniusVectorMorphism_points, map_one]
    change matrixFrobeniusDifference p
      (fun i j => algebraMap K (sectionsAlgebra K T) (A i j)) 0 = 0
    exact (matrixFrobeniusDifferenceAddHom p (hpT T)
      (fun i j => algebraMap K (sectionsAlgebra K T) (A i j))).map_zero
  have hmul (T : Over (Spec (CommRingCat.of K))) (x y : T ⟶ (vectorGroup K n).X) :
      (x * y) ≫ φ = (x ≫ φ) * (y ≫ φ) := by
    apply (vectorGroupPointEquiv K n T).injective
    rw [map_mul]
    change vectorGroupPointEquiv K n T ((x * y) ≫ matrixFrobeniusVectorMorphism n p A) =
      vectorGroupPointEquiv K n T (x ≫ matrixFrobeniusVectorMorphism n p A) *
        vectorGroupPointEquiv K n T (y ≫ matrixFrobeniusVectorMorphism n p A)
    rw [matrixFrobeniusVectorMorphism_points, matrixFrobeniusVectorMorphism_points,
      matrixFrobeniusVectorMorphism_points, map_mul]
    exact (matrixFrobeniusDifferenceAddHom p (hpT T)
      (fun i j => algebraMap K (sectionsAlgebra K T) (A i j))).map_add _ _
  have hmon : IsMonHom φ :=
    { one_hom := by
        simpa only [Hom.one_def, toUnit_unit, Category.id_comp] using hone (𝟙_ (Over _))
      mul_hom := by
        simpa only [Hom.mul_def, lift_fst_snd, Category.id_comp, lift_fst_comp_snd_comp]
          using hmul ((vectorGroup K n).X ⊗ (vectorGroup K n).X)
            (CartesianMonoidalCategory.fst _ _) (CartesianMonoidalCategory.snd _ _) }
  exact InducedCategory.homMk (Grp.homMk' { hom := φ, isMonHom_hom := hmon })

/-- The actual vector-group homomorphism is etale for every matrix. -/
theorem matrixFrobeniusVectorHom_etale [IsNoetherianRing K] [Fact p.Prime]
    (hp : (p : K) = 0) : Etale (matrixFrobeniusVectorHom n p A hp).hom.hom.hom.left := by
  change Etale (Spec.map (CommRingCat.ofHom (matrixFrobeniusPolynomialMap p A).toRingHom))
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  exact matrixFrobeniusPolynomialMap_etale p hp A

end AlgebraicGeometry.GroupSchemes
