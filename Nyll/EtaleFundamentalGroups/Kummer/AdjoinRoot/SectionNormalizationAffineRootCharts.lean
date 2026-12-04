/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.AffineRootChartDescent
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.StrictHenselianNormalizationBaseChange
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkStrictQuotient
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkNormalDomain
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkNormal
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkResidue

/-! # Root charts for the original normalization at a closed section -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial
open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

/-- If the normalization after taking the full root is finite étale,
the normalization before taking roots splits into smaller root charts
on a genuine affine étale neighborhood of the point of the section. -/
theorem exists_affine_rootCharts_integralClosure_of_section
    (R B L Ω : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    [CommRing B] [IsDomain B] [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    [CommRing L] [IsDomain L] [Algebra R L] [FaithfulSMul R L] [Field Ω] [IsSepClosed Ω]
    (q : R →+* B) (hq : Function.Surjective q) (ψ : B →+* Ω) [IsLocalHom ψ]
    (a : R) (ha : Prime a) (hker : RingHom.ker q = Ideal.span {a})
    (n : ℕ) (hn : 0 < n) (ζ : rootsOfUnity n R) (hζ : IsPrimitiveRoot (ζ.val : R) n) :
    let D := AdjoinRoot (X ^ n - C a)
    let T := AdjoinRoot (X ^ n - C (algebraMap R L a))
    let : Algebra D T := rootBaseChangeRootAlgebra R L n a
    let E := integralClosure D T
    ∀ [Module.Finite D E] [Algebra.Etale D E],
    let φ := ψ.comp q
    ∃ (V : (Spec (CommRingCat.of R)).Etale)
      (_ : (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom φ))).fiber.obj V),
      IsAffine V.left ∧
      let A := Γ(V.left, ⊤)
      let : Algebra R A := (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ V.hom.appTop).hom).toAlgebra
      ∃ (I : Type u) (_ : Finite I) (m : I → ℕ), (∀ i, 0 < m i ∧ m i ∣ n) ∧
        Nonempty ((A ⊗[R] integralClosure R L) ≃ₐ[A]
          ((i : I) → AdjoinRoot ((X : A[X]) ^ m i - C (algebraMap R A a)))) := by
  intro D T hDT E hFinite hEtale φ
  let : IsScalarTower R D T := IsScalarTower.of_algebraMap_eq
    (fun r ↦ (rootBaseChangeRootAlgebra_base R L n a r).symm)
  let hETower : IsScalarTower R D E := IsScalarTower.of_algebraMap_eq
    fun r ↦ Subtype.ext (IsScalarTower.algebraMap_apply R D T r)
  let H := StrictHenselian.geometricStalk (Spec.map (CommRingCat.ofHom φ))
  let : Algebra R H := (StrictHenselian.geometricStalkStructureMap φ).toAlgebra
  let : Module.Flat R H := StrictHenselian.geometricStalkStructureMap_flat φ
  let : FaithfulSMul R H := (faithfulSMul_iff_algebraMap_injective R H).mpr
    (StrictHenselian.geometricStalkStructureMap_injective_of_isDomain φ)
  obtain ⟨hPrime, hMax⟩ :=
    StrictHenselian.geometricStalk_prime_coordinate_of_surjective q hq ψ a ha hker
  obtain ⟨I, hI, m, hm, ⟨e⟩⟩ :=
    exists_strictHenselianBaseChange_integralClosure_algEquiv_pi R H L a n hn ζ hζ hPrime hMax
  let : Module.Finite R D := (monic_X_pow_sub_C a hn.ne').finite_adjoinRoot
  let E_R := E.restrictScalars R
  let : Module.Finite R E_R := @Module.Finite.trans R D E _ _ _ _ _ _ hETower _ hFinite
  let : IsNoetherian R E_R := inferInstance
  obtain ⟨f, _⟩ := exists_integralClosureAlgEquiv_rootNormalization_fixed R L a n hn ζ hζ
  let Q := AlgHom.equalizer (rootNormalizationScaleHom R L a n ζ) (AlgHom.id R E_R)
  let g : integralClosure R L →ₐ[R] E_R := Q.val.comp f.toAlgHom
  let : Module.Finite R (integralClosure R L) :=
    Module.Finite.of_injective g.toLinearMap (Subtype.val_injective.comp f.injective)
  let : Algebra.FinitePresentation R (integralClosure R L) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Finite I := hI
  obtain ⟨V, v, hV, f'⟩ := geometricStalk_exists_affine_rootCharts φ a m (fun i ↦ (hm i).1) ⟨e⟩
  exact ⟨V, v, hV, I, hI, m, hm, f'⟩

end EtaleFundamentalGroups.Kummer
