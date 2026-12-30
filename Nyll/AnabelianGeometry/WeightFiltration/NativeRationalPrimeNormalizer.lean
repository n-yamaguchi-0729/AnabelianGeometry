module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.RationalCuspDecompositionConstants
public import Nyll.EtaleFundamentalGroups.Inertia.RationalCuspArithmeticNormalizer
public import Nyll.AnabelianGeometry.WeightFiltration.ArithmeticInertiaNormalizerGroupBridge
public import Nyll.AlgebraicCurves.Models.Ramification.GeometricCuspValuationResidue
public import Nyll.EtaleFundamentalGroups.Inertia.GeometricNormalizationPrimeTransport

/-! # The retained decomposition image at the same original rational prime -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open scoped Pointwise

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] normalizationCommAlgGaloisAction

universe u

/-- The arithmetic normalization prime selected by a cover place can be used
directly in the retained group. Its image is the normalizer of the given
geometric inertia image, with all constants realized in the same stabilizer. -/
theorem nativeRationalPrime_decompositionImage_eq_normalizer
    (k A F κ Ω : Type u)
    [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Field κ] [Field Ω]
    [Algebra k A] [Algebra k F] [Algebra k κ] [Algebra k Ω]
    [Algebra A F] [IsFractionRing A F]
    [Algebra F Ω] [Algebra A Ω] [Algebra κ Ω]
    [IsScalarTower A F Ω] [IsScalarTower k A Ω]
    [IsScalarTower k F Ω] [IsScalarTower k κ Ω]
    [IsGalois F Ω] [IsAlgClosed κ] [IsAlgClosure k κ]
    (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal]
    (r : A →ₐ[k] k) (hr : RingHom.ker r.toRingHom = IsLocalRing.maximalIdeal A)
    {G P : Type*} [Group G] [Group P]
    (m : Gal(Ω/F) →* P) (π : P →* Gal(κ/k))
    (α : Gal(κ/k))
    (hl : ∀ γ, π (m γ) = MulAut.conj α ((γ.restrictScalars k).restrictNormal κ))
    (i : G →* P) (hi : Function.Injective i) (hexact : i.range = π.ker)
    (I : Subgroup G) (hI : Subgroup.normalizer (I : Set G) = I)
    (hMap : (Q.inertia Gal(Ω/F)).map m = I.map i) :
    (MulAction.stabilizer Gal(Ω/F) Q).map m = Subgroup.normalizer (I.map i : Set P) := by
  apply arithmeticImage_normalizer_eq_of_full_image i π hi hexact I hI
  · rw [← hMap]
    exact Subgroup.map_mono (Ideal.inertia_le_stabilizer Q)
  · rw [← hMap]
    exact (Subgroup.map_mono fun γ hγ =>
      rationalCusp_decomposition_mem_inertia_normalizer A F Ω Q ⟨γ, hγ⟩).trans
        (Subgroup.le_normalizer_map m)
  · intro σ
    let c := MulAut.conj α
    obtain ⟨d, hd⟩ := exists_normalizationDecomposition_lift_constants
      k A F κ Ω Q r hr (c.symm σ)
    exact ⟨m d.val, ⟨d.val, d.property, rfl⟩,
      (hl d.val).trans ((congrArg c hd).trans (c.apply_symm_apply σ))⟩

/-- At the original scheme point, apply the rational-prime comparison using
its actual arithmetic marking and actual field-source representatives. -/
theorem nativeRationalPrime_decompositionImage_of_markedPoint
    (k A F κ Ω : Type u)
    [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Field κ] [Field Ω]
    [Algebra k A] [Algebra k F] [Algebra k κ] [Algebra k Ω]
    [Algebra A F] [IsFractionRing A F]
    [Algebra F Ω] [Algebra A Ω] [Algebra κ Ω]
    [IsScalarTower A F Ω] [IsScalarTower k A Ω]
    [IsScalarTower k F Ω] [IsScalarTower k κ Ω]
    [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ]
    [IsSepClosure F Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))
    (j : Spec (.of F) ⟶ X) (hbase : (ξ F Ω ≫ j) ≫ f = ξ k Ω)
    (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal]
    (r : A →ₐ[k] k) (hr : RingHom.ker r.toRingHom = IsLocalRing.maximalIdeal A)
    {G P : Type*} [Group G] [Group P]
    (m : π₁ᵉᵗ(ξ F Ω ≫ j) →* P) (π : P →* Gal(κ/k))
    (hm : ∀ a, π (m a) = arithmeticFundamentalGroupHom k κ f (ξ F Ω ≫ j) a)
    (i : G →* P) (hi : Function.Injective i) (hexact : i.range = π.ker)
    (I : Subgroup G) (hI : Subgroup.normalizer (I : Set G) = I) :
    let n := m.comp (fieldSourceAbsoluteGaloisHom F Ω j).toMonoidHom
    (Q.inertia Gal(Ω/F)).map n = I.map i →
      (MulAction.stabilizer Gal(Ω/F) Q).map n = Subgroup.normalizer (I.map i : Set P) := by
  intro n hn
  obtain ⟨α, hα⟩ := exists_fieldSource_arithmetic_restriction_label k F κ Ω f j hbase
  exact nativeRationalPrime_decompositionImage_eq_normalizer
    k A F κ Ω Q r hr n π α (fun a => (hm _).trans (hα a)) i hi hexact I hI hn

/-- At a rational cusp of the actual model, any two original primes give
geometrically conjugate peripheral images at the same marked point. -/
theorem rationalPlace_nativePeripheralImages_geometric_conjugate
    (k κ F Ω : Type u) [Field k] [Field κ] [Field F] [Field Ω]
    [Algebra k F] [Algebra k κ] [Algebra k Ω] [Algebra κ Ω] [Algebra F Ω]
    [IsScalarTower k κ Ω] [IsScalarTower k F Ω]
    [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ]
    [IsSepClosure F Ω] [IsSepClosed Ω]
    (p : Place k F) (hp : p.IsRational) [Algebra p.toValuationSubring Ω]
    [IsScalarTower p.toValuationSubring F Ω]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))
    (j : Spec (.of F) ⟶ X) (hbase : (ξ F Ω ≫ j) ≫ f = ξ k Ω)
    (Q Q' : Ideal (normalizationCommAlgCat p.toValuationSubring Ω))
    [Q.IsMaximal] [Q'.IsMaximal] :
    let m := (fieldSourceAbsoluteGaloisHom F Ω j).toMonoidHom
    let q := arithmeticFundamentalGroupHom k κ f (ξ F Ω ≫ j)
    ∃ c : π₁ᵉᵗ(ξ F Ω ≫ j), q c = 1 ∧
      (Q'.inertia Gal(Ω/F)).map m =
        ((Q.inertia Gal(Ω/F)).map m).map (MulAut.conj c).toMonoidHom ∧
      (MulAction.stabilizer Gal(Ω/F) Q').map m =
        ((MulAction.stabilizer Gal(Ω/F) Q).map m).map (MulAut.conj c).toMonoidHom := by
  intro m q
  let A := p.toValuationSubring
  let : IsScalarTower k A Ω := IsScalarTower.of_algebraMap_eq fun a =>
    (IsScalarTower.algebraMap_apply k F Ω a).trans
      (IsScalarTower.algebraMap_apply A F Ω (algebraMap k A a)).symm
  obtain ⟨α, hα⟩ := exists_fieldSource_arithmetic_restriction_label k F κ Ω f j hbase
  let d := MulAut.conj α
  have hQ : Function.Surjective ((q.toMonoidHom.comp m).comp
      (MulAction.stabilizer Gal(Ω/F) Q).subtype) := by
    intro σ
    obtain ⟨a, ha⟩ := exists_normalizationDecomposition_lift_constants
      k A F κ Ω Q (p.rationalResidueAlgHom hp) (p.rationalResidueAlgHom_ker hp) (d.symm σ)
    exact ⟨a, (hα a.val).trans ((congrArg d ha).trans (d.apply_symm_apply σ))⟩
  obtain ⟨σ, _, hs, hI, hD⟩ := peripheralImages_geometric_conjugate_of_translate
    Q Q' m q.toMonoidHom hQ (exists_smul_nativeNormalizationPrime_eq p Q Q')
  exact ⟨m σ, hs, hI, hD⟩

end AnabelianGeometry.WeightFiltration
