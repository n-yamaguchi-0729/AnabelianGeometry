/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.TameAbelianRayComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointSemilinearNaturality

/-! # Arithmetic labels of the actual first quotient of a constant cover -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

open CategoryTheory.PreGaloisCategory AlgebraicCurve SchemeTheory

open AnabelianGeometry.ArithmeticIsomorphisms

section NativeTameConstantCover

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosed κ]
  (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X U : Scheme.{u}} [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) (j : U ⟶ X) [GeometricallyConnected (j ≫ c)]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xC : Spec (.of Ω) ⟶ U)

local notation "fC" => j ≫ c

local notation "WC" => CategoryTheory.Functor.obj
  (C := FiniteEtale (Spec (CommRingCat.of k))) (D := FiniteEtale U) (pullback fC)
  (originalConstantFieldCover k E)

local notation "cE" => constantBaseChangeCompactificationStructure k E c

local notation "jE" => constantBaseChangeOpen k E c j

local notation "xE" => arithmeticConstantFieldLift k E κ fC xC

local notation "iE" => pointedFundamentalGroupHom
  (CategoryTheory.Comma.hom (MorphismProperty.Comma.toComma WC)) xE xC
  (arithmeticConstantFieldLift_comp k E κ fC xC)

local notation "πC" => arithmeticFundamentalGroupHom k κ fC xC

variable [Finite k] [IsSepClosure k κ] [FiniteDimensional k E] [IsSepClosure E κ]

local instance nativePointCoefficientPullback_isIntegral :
    IsIntegral (Limits.pullback (Spec.algebraMap k E) fC) :=
  (inferInstance : IsIntegral (WC).left)

/-- Moving the actual constant-cover point by a coefficient automorphism
conjugates its entire pointed Galois map in the original étale group. -/
theorem exists_constantCoverPointGaloisHom_coefficient
    (g : π₁ᵉᵗ(xC))
    (P : {P : Spec (.of E) ⟶ (WC).left // P ≫ (jE ≫ cE) = 𝟙 _})
    (sP : fiber (ξ E κ ≫ P.val) ≅ fiber xE) :
    let _ : Finite E := Module.finite_of_finite k
    let Q := constantCoverCoefficientRationalPoint k κ E c j ((πC g).restrictNormal E) P
    ∃ sQ : fiber (ξ E κ ≫ Q.val) ≅ fiber xE, ∀ σ : Gal(κ/E),
      iE (repointedFieldPointGaloisHom E κ Q.val xE sQ σ) =
        g⁻¹ * iE (repointedFieldPointGaloisHom E κ P.val xE sP σ) * g := by
  intro finiteE
  let γ := πC g
  let τ := γ.restrictNormal E
  let θ := (coefficientBaseChangeIso k E (j ≫ c) τ).hom
  let Q := constantCoverCoefficientRationalPoint k κ E c j τ P
  have hdeck : ∃ t : pullback θ ⋙ fiber xE ≅ fiber xE,
      ∀ a : π₁ᵉᵗ(xE),
        iE (autHomOfCompIso (pullback θ) t a) = g⁻¹ * iE a * g := by
    dsimp only [θ]
    rw [← constantFieldDeck_hom_eq_coefficientBaseChangeIso k E fC τ]
    exact exists_arithmeticConstantFieldDeckFiberIso k E κ fC xC g
  obtain ⟨t, ht⟩ := hdeck
  have hP : P.val ≫ Limits.pullback.fst (Spec.algebraMap k E) (j ≫ c) = 𝟙 _ := by
    change P.val ≫ Limits.pullback.fst (originalConstantFieldCover k E).hom fC = _
    rw [← constantBaseChangeOpen_structure k E c j]
    exact P.property
  have hpoint : Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ (ξ E κ ≫ Q.val) =
      (ξ E κ ≫ P.val) ≫ θ :=
    coefficientBaseChangeRationalPoint_source k E (j ≫ c) τ κ γ
      (fun a => (AlgEquiv.restrictNormal_commutes γ E a).symm) ⟨P.val, hP⟩
  obtain ⟨sQ, hsQ⟩ := exists_repointedFieldPointGaloisHom_semilinear_pushforward
    k E κ Ω θ P.val Q.val xE γ hpoint sP t
  refine ⟨sQ, fun σ => ?_⟩
  exact (congrArg iE (hsQ σ)).trans (ht _)

end NativeTameConstantCover

end EtaleFundamentalGroups.Tame
