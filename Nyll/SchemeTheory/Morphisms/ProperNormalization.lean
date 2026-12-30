/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.UniversallyClosed
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Proper

/-! # Affine description of the intermediate scheme in Stein factorization -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S)

namespace Scheme.Hom

/-- The integral closure used to build the normalization is the full section ring
for a universally closed morphism. -/
lemma integralClosure_eq_top_of_universallyClosed [UniversallyClosed f]
    {U : S.Opens} (hU : IsAffineOpen U) :
    let : Algebra Γ(S, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
    integralClosure Γ(S, U) Γ(X, f ⁻¹ᵁ U) = ⊤ := by
  intro sectionAlgebra
  rw [integralClosure_eq_top_iff, ← algebraMap_isIntegral_iff,
    RingHom.algebraMap_toAlgebra]
  exact isIntegral_app_of_universallyClosed f hU

variable [QuasiCompact f] [QuasiSeparated f]

instance isAffine_normalization [IsAffine S] : IsAffine f.normalization :=
  isAffine_of_isAffineHom f.fromNormalization

instance isIso_toNormalization_appTop_of_universallyClosed
    [UniversallyClosed f] [IsAffine S] : IsIso f.toNormalization.appTop := by
  exact f.isIso_toNormalization_app (isAffineOpen_top S)

/-- Over an affine base, the native relative normalization of a universally
closed qcqs morphism is the spectrum of the source's global sections. -/
def normalizationIsoSpec [UniversallyClosed f] [IsAffine S] :
    f.normalization ≅ Spec Γ(X, ⊤) :=
  f.normalization.isoSpec ≪≫
    (asIso (Spec.map f.toNormalization.appTop)).symm

/-- The identification with the spectrum of global sections carries the native
normalization map to the canonical affinization map. -/
@[reassoc]
lemma toNormalization_normalizationIsoSpec_hom
    [UniversallyClosed f] [IsAffine S] :
    f.toNormalization ≫ f.normalizationIsoSpec.hom = X.toSpecΓ := by
  change f.toNormalization ≫ f.normalization.toSpecΓ ≫
      inv (Spec.map f.toNormalization.appTop) = X.toSpecΓ
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

instance isProper_toNormalization [IsProper f] : IsProper f.toNormalization :=
  Stacks.SteinFactorization.isProper_toNormalization f

end Scheme.Hom

end AlgebraicGeometry
