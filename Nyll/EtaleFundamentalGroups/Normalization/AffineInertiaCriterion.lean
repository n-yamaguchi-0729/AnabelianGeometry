/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.FundamentalGroup.NormalUnramifiedTFAE
public import Nyll.SchemeTheory.Normalization.GenericFiber.GenericExtension
public import Nyll.EtaleFundamentalGroups.Normalization.GenericNormalizationChartAction
public import Nyll.EtaleFundamentalGroups.Normalization.UnramifiedGeometricInertia
public import Nyll.EtaleFundamentalGroups.Inertia.AffineGeometricPoint
public import Nyll.EtaleFundamentalGroups.Inertia.OriginalNormalizationInertiaAction
public import Nyll.SchemeTheory.Morphisms.ResiduePointFixedness
public import Nyll.SchemeTheory.Normalization.FiniteSeparable
public import Nyll.SchemeTheory.Normalization.Normal
public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Original affine inertia criterion for the actual global normalization

The actual genericNormalizationChart pullback identifies etaleness of the
global normalization with etaleness of its literal integral-closure charts.
For a finite Galois field extension,
  Stacks Tag 0BTF identifies global etaleness with trivial
original ideal inertia
at every prime on every nonempty affine chart. No scheme/affine comparison
is assumed and no Noetherian hypothesis is added. The final theorem uses
proved chart equivariance and residue-field naturality to identify this with
the original global fixed-point and trivial-residue-action condition.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace EtaleFundamentalGroups

universe u

/-- Etaleness of the actual global normalization is equivalent to
etaleness of its original integral closures on all nonempty affine charts. -/
theorem etale_genericNormalization_iff_affineIntegralClosure_etale
    (X : Scheme.{u}) [IsIntegral X]
    (L : Type u) [Field L] [Algebra X.functionField L] :
    Etale (X.genericExtensionMorphism L).fromNormalization ↔
      ∀ (U : X.affineOpens) [Nonempty U.val],
        let : Algebra Γ(X, U.val) L := X.affineExtensionAlgebra U.val L
        Algebra.Etale Γ(X, U.val) (integralClosure Γ(X, U.val) L) := by
  have hAffine : HasAffineProperty (@Etale : MorphismProperty Scheme.{u})
      (sourceAffineLocally RingHom.Etale) :=
    HasRingHomProperty.HasAffineProperty (@Etale : MorphismProperty Scheme.{u})
  have hLocal : IsZariskiLocalAtTarget (@Etale : MorphismProperty Scheme.{u}) :=
    ((HasAffineProperty.iff (P := (@Etale : MorphismProperty Scheme.{u}))
      (Q := sourceAffineLocally RingHom.Etale)).mp hAffine).1
  have hIso : MorphismProperty.RespectsIso (@Etale : MorphismProperty Scheme.{u}) := by
    have hAffineLocal := hAffine.isLocal_affineProperty
    rw [hAffine.eq_targetAffineLocally']
    infer_instance
  have hBase : MorphismProperty.IsStableUnderBaseChange
      (@Etale : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.isStableUnderBaseChange
      (P := (@Etale : MorphismProperty Scheme.{u})) RingHom.Etale.isStableUnderBaseChange
  constructor
  · intro hEtale U hNonempty actualAlgebra
    have hSpec : Etale (Spec.map (CommRingCat.ofHom
        (algebraMap Γ(X, U.val) (integralClosure Γ(X, U.val) L)))) :=
      MorphismProperty.of_isPullback (P := (@Etale : MorphismProperty Scheme.{u}))
        (isPullback_genericNormalizationChart X L U.val U.property).flip hEtale
    exact RingHom.etale_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := (@Etale : MorphismProperty Scheme.{u}))).mp hSpec)
  · intro hlocal
    let F := (X.genericExtensionMorphism L).fromNormalization
    apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
      (P := (@Etale : MorphismProperty Scheme.{u})) (f := F)
    intro x
    obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset
      (X := X) (U := ⊤) (x := x) (by trivial)
    have : Nonempty U := ⟨⟨x, hxU⟩⟩
    let : Algebra Γ(X, U) L := X.affineExtensionAlgebra U L
    have hSpec : Etale (Spec.map (CommRingCat.ofHom
        (algebraMap Γ(X, U) (integralClosure Γ(X, U) L)))) :=
      (HasRingHomProperty.Spec_iff (P := (@Etale : MorphismProperty Scheme.{u}))).mpr
        (RingHom.etale_algebraMap.mpr (hlocal ⟨U, hU⟩))
    have H := (isPullback_genericNormalizationChart X L U hU).flip
    have hcomp : Etale (H.isoPullback.hom ≫ pullback.snd F hU.fromSpec) := by
      rw [H.isoPullback_hom_snd]
      exact hSpec
    have hpull : Etale (pullback.snd F hU.fromSpec) :=
      (MorphismProperty.cancel_left_of_respectsIso
        (@Etale : MorphismProperty Scheme.{u}) H.isoPullback.hom
        (pullback.snd F hU.fromSpec)).mp hcomp
    have hrestrict : Etale (F ∣_ U) := by
      have h := (MorphismProperty.arrow_mk_iso_iff (P := (@Etale : MorphismProperty Scheme.{u}))
        (morphismRestrictOpensRange F hU.fromSpec)).mpr hpull
      exact (congrArg (fun V : X.Opens => Etale (F ∣_ V))
        hU.opensRange_fromSpec).mp h
    exact ⟨U, hxU, hrestrict⟩

/-- For the original finite Galois function-field extension of an integral
normal scheme, global etaleness of the literal normalization is equivalent
to trivial original inertia at every prime in every nonempty affine chart. -/
theorem etale_genericNormalization_iff_all_affine_inertia_eq_bot
    (X : Scheme.{u}) [IsIntegral X] [IsNormalIntegral X]
    (L : Type u) [Field L] [Algebra X.functionField L]
    [FiniteDimensional X.functionField L] [IsGalois X.functionField L] :
    Etale (X.genericExtensionMorphism L).fromNormalization ↔
      ∀ (U : X.affineOpens) [Nonempty U.val],
        let : Algebra Γ(X, U.val) L := X.affineExtensionAlgebra U.val L
        let : IsFractionRing Γ(X, U.val) X.functionField :=
          functionField_isFractionRing_of_isAffineOpen X U.val U.property
        let : IsScalarTower Γ(X, U.val) X.functionField L :=
          IsScalarTower.of_algebraMap_eq' rfl
        let : MulSemiringAction Gal(L/X.functionField) (integralClosure Γ(X, U.val) L) :=
          IsIntegralClosure.MulSemiringAction Γ(X, U.val) X.functionField L
            (integralClosure Γ(X, U.val) L)
        ∀ (Q : Ideal (integralClosure Γ(X, U.val) L)) [Q.IsPrime],
          Q.inertia Gal(L/X.functionField) = ⊥ := by
  have : IsNormal X := IsNormalIntegral.isNormal X
  let f := X.genericExtensionMorphism L
  have criteria := normalization_unramified_tfae X L f rfl
  apply (criteria.out 2 1).trans
  apply (normalization_unramified_iff_trivialInertia X L f rfl).trans
  constructor
  · intro h U hU alg frac tower action Q hQ
    apply (Subgroup.eq_bot_iff_forall (Q.inertia Gal(L/X.functionField))).mpr
    intro σ hσ
    apply h U.val U.property Q hQ σ
    refine ⟨?_, Ideal.mem_inertia.mp hσ⟩
    intro y
    have eq : Ideal.Quotient.mk Q (σ • y) = Ideal.Quotient.mk Q y :=
      Ideal.Quotient.eq.mpr (Ideal.mem_inertia.mp hσ y)
    change y ∈ Q ↔ σ • y ∈ Q
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, eq]
  · intro h U hU inhabited Q hQ σ hσ
    let : Algebra Γ(X, U) L := X.affineExtensionAlgebra U L
    have : IsFractionRing Γ(X, U) X.functionField :=
      functionField_isFractionRing_of_isAffineOpen X U hU
    have : IsScalarTower Γ(X, U) X.functionField L := IsScalarTower.of_algebraMap_eq' rfl
    let : MulSemiringAction Gal(L/X.functionField) (integralClosure Γ(X, U) L) :=
      IsIntegralClosure.MulSemiringAction Γ(X, U) X.functionField L (integralClosure Γ(X, U) L)
    have mem : σ ∈ Q.inertia Gal(L/X.functionField) := Ideal.mem_inertia.mpr hσ.2
    exact (Subgroup.eq_bot_iff_forall _).mp (h ⟨U, hU⟩ Q) σ mem

/-- For the original finite Galois function-field extension, the literal
global normalization is etale exactly when every original automorphism
fixing a normalization point and acting trivially on its residue field is
identity. This is the equivalence of (3) and (9) in Stacks Tag 0BTF. -/
theorem etale_genericNormalization_iff_trivial_point_residue_inertia
    (X : Scheme.{u}) [IsIntegral X] [IsNormalIntegral X]
    (L : Type u) [Field L] [Algebra X.functionField L]
    [FiniteDimensional X.functionField L] [IsGalois X.functionField L] :
    Etale (X.genericExtensionMorphism L).fromNormalization ↔
      ∀ (σ : L ≃ₐ[X.functionField] L)
        (y : (X.genericExtensionMorphism L).normalization)
        (hy : Inertia.normalizationEndomorphism (X.genericExtensionMorphism L)
          (Spec.map (CommRingCat.ofHom σ.toRingHom))
          (genericExtensionMorphism_specMap_algEquiv X L σ) y = y),
        (Inertia.normalizationEndomorphism (X.genericExtensionMorphism L)
            (Spec.map (CommRingCat.ofHom σ.toRingHom))
            (genericExtensionMorphism_specMap_algEquiv X L σ)).residueFieldMap y =
          ((X.genericExtensionMorphism L).normalization.residueFieldCongr hy).hom → σ = 1 := by
  constructor
  · intro hEtale σ y hy hres
    have : Etale (X.genericExtensionMorphism L).fromNormalization := hEtale
    exact genericNormalization_automorphism_eq_one_of_trivial_residue X L
      ⟨inferInstance, inferInstance⟩ σ y hy hres
  · intro hI
    apply (etale_genericNormalization_iff_all_affine_inertia_eq_bot X L).mpr
    intro U hNonempty actualAlgebra actualFraction actualTower actualAction Q hQ
    apply (Subgroup.eq_bot_iff_forall (Q.inertia Gal(L/X.functionField))).mpr
    intro σ hσ
    let B := integralClosure Γ(X, U.val) L
    let f : Spec (.of L) ⟶ X := X.genericExtensionMorphism L
    let c : Spec (.of B) ⟶ f.normalization := genericNormalizationChart X L U.val U.property
    let e : f.normalization ⟶ f.normalization :=
      Inertia.normalizationEndomorphism f (Spec.map (CommRingCat.ofHom σ.toRingHom))
        (genericExtensionMorphism_specMap_algEquiv X L σ)
    let φ : B →+* Q.ResidueField := algebraMap B Q.ResidueField
    let z₀ : Spec (.of Q.ResidueField) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom φ)
    let z : Spec (.of Q.ResidueField) ⟶ f.normalization := z₀ ≫ c
    have hker : RingHom.ker φ = Q := Ideal.ker_algebraMap_residueField Q
    have hσker : σ ∈ (RingHom.ker φ).inertia Gal(L/X.functionField) := by
      rw [hker]
      exact hσ
    have hfix : z₀ ≫ Spec.map (CommRingCat.ofHom
        (MulSemiringAction.toRingHom Gal(L/X.functionField) B σ)) = z₀ :=
      (Inertia.mem_idealInertia_iff_fixes_affineGeometricPoint
        Gal(L/X.functionField) φ σ).mp hσker
    have haction : MulSemiringAction.toRingHom Gal(L/X.functionField) B σ =
        (σ.restrictScalars Γ(X, U.val)).mapIntegralClosure.toRingHom :=
      (Inertia.normalizationGaloisRingHom_eq_original Γ(X, U.val) X.functionField L σ).symm
    rw [haction] at hfix
    have hchart : Spec.map (CommRingCat.ofHom
        (σ.restrictScalars Γ(X, U.val)).mapIntegralClosure.toRingHom) ≫ c = c ≫ e :=
      genericNormalizationChart_endomorphism X L U.val U.property σ
    have hz : z ≫ e = z := by
      change (z₀ ≫ c) ≫ e = z₀ ≫ c
      rw [Category.assoc, ← hchart, ← Category.assoc, hfix]
    let t : Spec (.of Q.ResidueField) := IsLocalRing.closedPoint Q.ResidueField
    obtain ⟨hy, hres⟩ := Scheme.Hom.residueFieldMap_eq_of_comp_eq_self e z hz t
    exact hI σ (z t) hy hres

end EtaleFundamentalGroups
