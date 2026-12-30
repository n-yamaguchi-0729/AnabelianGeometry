/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Affine.FlatBaseChangeSections
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Smooth.IntegralClosure
public import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Localization of an affine base commutes with relative normalization

The source is any qcqs morphism. Flat base change computes global sections
by a tensor product, and localization commutes with integral closure. These
identifications agree with the actual canonical normalizationPullback map.

The comparison is characterized by the two legs of the affine pushout.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace EtaleFundamentalGroups.Inertia

universe u

/-- Relative normalization commutes with a flat base change wherever the
actual map on affine sections is a localization. The source need only be qcqs. -/
theorem isIso_normalizationPullback_restrict_of_isLocalization
    {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [Flat g]
    {U : S.Opens} {V : T.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hVU : V ≤ g ⁻¹ᵁ U) (M : Submonoid Γ(S, U)) :
    let : Algebra Γ(S, U) Γ(T, V) := (g.appLE U V hVU).hom.toAlgebra
    IsLocalization M Γ(T, V) →
      IsIso (morphismRestrict (f.normalizationPullback g)
        (pullback.snd f.fromNormalization g ⁻¹ᵁ V)) := by
  intro hRT hLoc
  let W := pullback.snd f.fromNormalization g ⁻¹ᵁ V
  apply (isIso_morphismRestrict_iff_isIso_app _ (U := W) (hV.preimage _)).mpr
  have square := isPushout_affinePullbackSections f.fromNormalization g hU hV hVU
  let : Algebra Γ(S, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  let : Algebra Γ(T, V) Γ(pullback f g, pullback.snd f g ⁻¹ᵁ V) :=
    ((pullback.snd f g).app V).hom.toAlgebra
  let e := affinePullbackSectionsTensorEquiv f g hU hV hVU
  let ψ : Γ(T, V) ⊗[Γ(S, U)] integralClosure Γ(S, U) Γ(X, f ⁻¹ᵁ U) →ₐ[Γ(T, V)]
      integralClosure Γ(T, V) Γ(pullback f g, pullback.snd f g ⁻¹ᵁ V) :=
    e.mapIntegralClosure.toAlgHom.comp (TensorProduct.toIntegralClosure _ _ _)
  have hψ : Function.Bijective ψ := e.mapIntegralClosure.bijective.comp
    (TensorProduct.toIntegralClosure_bijective_of_isLocalization M)
  let r := pullback.snd f g
  let p := f.normalizationPullback g
  have hp : p ⁻¹ᵁ W = r.fromNormalization ⁻¹ᵁ V := by
    dsimp only [p, W, r]
    rw [← Scheme.Hom.comp_preimage, Scheme.Hom.normalizationPullback_snd]
  let m := p.appLE W (r.fromNormalization ⁻¹ᵁ V) hp.ge ≫ (r.normalizationObjIso hV).hom
  have transport : IsPushout (g.appLE U V hVU) (f.fromNormalization.app U)
      ((pullback.snd f.fromNormalization g).app V ≫ m)
      ((pullback.fst f.fromNormalization g).appLE (f.fromNormalization ⁻¹ᵁ U) W
        (by
          dsimp only [W]
          rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]
          exact Scheme.Hom.preimage_mono _ hVU) ≫ m) := by
    refine (CommRingCat.isPushout_tensorProduct Γ(S, U) Γ(T, V)
      (integralClosure Γ(S, U) Γ(X, f ⁻¹ᵁ U))).of_iso (Iso.refl _) (Iso.refl _)
        (f.normalizationObjIso hU).symm
        (RingEquiv.ofBijective ψ.toRingHom hψ).toCommRingCatIso ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · simp only [Scheme.Hom.fromNormalization_app _ hU, Iso.refl_hom, Category.id_comp,
        Iso.symm_hom]
    · simp only [m, p, r, Iso.refl_hom, Category.id_comp]
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ (congrArg (· ≫ (r.normalizationObjIso hV).hom)
        (Scheme.Hom.comp_appLE p (pullback.snd f.fromNormalization g) V _ hp.ge))
      simp only [p, r, Scheme.Hom.normalizationPullback_snd]
      simp only [← Scheme.Hom.app_eq_appLE, Scheme.Hom.fromNormalization_app _ hV,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact congrArg CommRingCat.ofHom ψ.comp_algebraMap
    · apply (cancel_epi (f.normalizationObjIso hU).hom).mp
      let val := CommRingCat.ofHom (integralClosure Γ(T, V)
        Γ(pullback f g, r ⁻¹ᵁ V)).val.toRingHom
      have : Mono val := ConcreteCategory.mono_of_injective _ Subtype.val_injective
      apply (cancel_mono val).mp
      have H : r ⁻¹ᵁ V ≤ pullback.fst f g ⁻¹ᵁ (f ⁻¹ᵁ U) := by
        dsimp only [r]
        rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]
        exact Scheme.Hom.preimage_mono _ hVU
      have natural : CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫
          (RingEquiv.ofBijective ψ.toRingHom hψ).toCommRingCatIso.hom ≫ val =
          CommRingCat.ofHom (integralClosure Γ(S, U) Γ(X, f ⁻¹ᵁ U)).val.toRingHom ≫
            (pullback.fst f g).appLE _ _ H := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        exact affinePullbackSectionsTensorEquiv_one_tmul f g hU hV hVU
          (x : Γ(X, f ⁻¹ᵁ U))
      simp only [m, Iso.symm_hom, Iso.hom_inv_id_assoc, Category.assoc, natural]
      simp only [val, p, r, Scheme.Hom.normalizationObjIso_hom_val,
        reassoc_of% Scheme.Hom.normalizationObjIso_hom_val, Scheme.Hom.appLE_comp_appLE,
        Category.assoc, Scheme.Hom.toNormalization_normalizationPullback_fst]
  have hm : m = (square.isoIsPushout _ _ transport).hom := by
    apply square.hom_ext
    · exact (IsPushout.inl_isoIsPushout_hom _ _ square transport).symm
    · exact (IsPushout.inr_isoIsPushout_hom _ _ square transport).symm
  have iso : IsIso m := hm.symm ▸ inferInstanceAs (IsIso (square.isoIsPushout _ _ transport).hom)
  have app : IsIso (p.appLE W (r.fromNormalization ⁻¹ᵁ V) hp.ge) :=
    (isIso_comp_right_iff _ (r.normalizationObjIso hV).hom).mp iso
  suffices ∀ (Z : r.normalization.Opens) (h : p ⁻¹ᵁ W = Z),
      IsIso (p.appLE W Z h.ge) → IsIso (p.app W) from this _ hp app
  rintro _ rfl
  rw [Scheme.Hom.appLE_eq_app]
  exact id

/-- If an affine base change lies in one affine open and its actual section
map is a localization, the canonical normalization comparison is an isomorphism. -/
theorem isIso_normalizationPullback_of_affineLocalizationSections
    {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [Flat g] [IsAffine T]
    {U : S.Opens} (hU : IsAffineOpen U)
    (hTU : (⊤ : T.Opens) ≤ g ⁻¹ᵁ U) (M : Submonoid Γ(S, U)) :
    let : Algebra Γ(S, U) Γ(T, ⊤) := (g.appLE U ⊤ hTU).hom.toAlgebra
    IsLocalization M Γ(T, ⊤) → IsIso (f.normalizationPullback g) := by
  intro hRT hLoc
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := .isomorphisms _) fun x ↦ ?_
  refine ⟨pullback.snd f.fromNormalization g ⁻¹ᵁ ⊤, trivial, ?_⟩
  exact isIso_normalizationPullback_restrict_of_isLocalization
    f g hU (isAffineOpen_top T) hTU M hLoc

end EtaleFundamentalGroups.Inertia
