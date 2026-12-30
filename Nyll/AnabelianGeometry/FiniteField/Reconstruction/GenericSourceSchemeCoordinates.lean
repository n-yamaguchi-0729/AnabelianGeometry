/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GenericSourceNativeCoordinates
public import Nyll.AlgebraicCurves.Models.Construction.GenericSourceCurveModel
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSource
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismSource
public import
  Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FieldIsomorphismRayNaturality
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Iso
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The actual scheme-induced map in supplied and canonical field coordinates

The canonical field map is the given supplied-field map conjugated by the
actual generic-stalk isomorphisms. The canonical closure map is conjugated
by the same specified native coordinate changes. Their source squares and
their full first maps commute on original absolute Galois representatives.
No equality of scheme-induced group maps is an additional hypothesis.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale TopologicalSpace
open EtaleFundamentalGroups ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {U₁ U₂ : Scheme} [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsIntegral U₂] [IsNormalIntegral U₂]
  {F₁ F₂ : Type} [Field F₁] [Field F₂]
  (p₁ : Spec (.of F₁) ⟶ U₁) [IsDominant p₁] [IsPreimmersion p₁]
  (p₂ : Spec (.of F₂) ⟶ U₂) [IsDominant p₂] [IsPreimmersion p₂]

local notation "K₁" => U₁.functionField
local notation "K₂" => U₂.functionField
local notation "Ω₁" => SeparableClosure K₁
local notation "Ω₂" => SeparableClosure K₂
local notation "N₁" => SeparableClosure F₁
local notation "N₂" => SeparableClosure F₂
local notation "r₁" => genericFieldSourceRingEquiv p₁
local notation "r₂" => genericFieldSourceRingEquiv p₂
local notation "ε₁" => sourceCanonicalNativeClosureEquiv p₁
local notation "ε₂" => sourceCanonicalNativeClosureEquiv p₂
local notation "pC₁" => U₁.fromSpecStalk (genericPoint U₁)
local notation "pC₂" => U₂.fromSpecStalk (genericPoint U₂)
local notation "T₁" => sourceCanonicalNativeGroupEquiv p₁
local notation "T₂" => sourceCanonicalNativeGroupEquiv p₂

/-- The given field map expressed in the original generic-stalk coordinates. -/
def genericSourceCanonicalFieldEquiv (Φ : F₁ ≃+* F₂) : K₁ ≃+* K₂ :=
  (r₁).trans (Φ.trans (r₂).symm)

/-- The same closure extension expressed in the original native coordinates. -/
def genericSourceCanonicalClosureEquiv (a : N₁ ≃+* N₂) : Ω₁ ≃+* Ω₂ := by
  let _ : Algebra F₁ Ω₁ := sourceCanonicalNativeClosureAlgebra p₁
  let _ : Algebra F₂ Ω₂ := sourceCanonicalNativeClosureAlgebra p₂
  exact (ε₁).symm.toRingEquiv.trans (a.trans (ε₂).toRingEquiv)

variable (Φ : F₁ ≃+* F₂) (a : (SeparableClosure F₁) ≃+* (SeparableClosure F₂))
  (ha : ∀ x, a (algebraMap F₁ (SeparableClosure F₁) x) = algebraMap F₂ (SeparableClosure F₂) (Φ x))

local notation "ΦC" => genericSourceCanonicalFieldEquiv p₁ p₂ Φ
local notation "aC" => genericSourceCanonicalClosureEquiv p₁ p₂ a

omit [IsNormalIntegral U₁] [IsNormalIntegral U₂] in
include ha in
/-- The transported native closure map extends the same transported field map. -/
theorem genericSourceCanonicalClosureEquiv_algebraMap (x : K₁) :
    aC (algebraMap K₁ Ω₁ x) = algebraMap K₂ Ω₂ (ΦC x) := by
  let _ : Algebra F₁ Ω₁ := sourceCanonicalNativeClosureAlgebra p₁
  let _ : Algebra F₂ Ω₂ := sourceCanonicalNativeClosureAlgebra p₂
  change ε₂ (a ((ε₁).symm (algebraMap K₁ Ω₁ x))) =
    algebraMap K₂ Ω₂ ((r₂).symm (Φ (r₁ x)))
  rw [sourceCanonicalNativeClosureEquiv_symm_algebraMap, ha,
    sourceCanonicalNativeClosureEquiv_algebraMap]

local notation "haC" => genericSourceCanonicalClosureEquiv_algebraMap p₁ p₂ Φ a ha

variable (u : U₁ ≅ U₂)
  (hsource : p₁ ≫ u.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p₂)

omit [IsNormalIntegral U₁] [IsNormalIntegral U₂] in
include hsource in
/-- The actual generic-source square is unchanged by passing to the
canonical function fields of the original schemes. -/
theorem genericSourceCanonicalSchemeSquare :
    pC₁ ≫ u.hom = Spec.map (CommRingCat.ofHom (ΦC).symm.toRingHom) ≫ pC₂ := by
  have hcoeff : CommRingCat.ofHom (ΦC).symm.toRingHom ≫ CommRingCat.ofHom (r₁).toRingHom =
      CommRingCat.ofHom (r₂).toRingHom ≫ CommRingCat.ofHom Φ.symm.toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change r₁ ((r₁).symm (Φ.symm (r₂ z))) = Φ.symm (r₂ z)
    rw [(r₁).apply_symm_apply]
  let sourceMap₁ : Spec (.of F₁) ⟶ Spec U₁.functionField :=
    Spec.map (CommRingCat.ofHom (r₁).toRingHom)
  let sourceMap₂ : Spec (.of F₂) ⟶ Spec U₂.functionField :=
    Spec.map (CommRingCat.ofHom (r₂).toRingHom)
  let suppliedMap : Spec (.of F₁) ⟶ Spec (.of F₂) :=
    Spec.map (CommRingCat.ofHom Φ.symm.toRingHom)
  let canonicalMap : Spec U₁.functionField ⟶ Spec U₂.functionField :=
    Spec.map (CommRingCat.ofHom (ΦC).symm.toRingHom)
  have sourcePoint₁ : sourceMap₁ ≫ pC₁ = p₁ :=
    genericFieldSourceIso_hom_fromSpecStalk p₁
  have sourcePoint₂ : sourceMap₂ ≫ pC₂ = p₂ :=
    genericFieldSourceIso_hom_fromSpecStalk p₂
  have mappedCoefficients : sourceMap₁ ≫ canonicalMap = suppliedMap ≫ sourceMap₂ :=
    (Spec.map_comp (CommRingCat.ofHom (ΦC).symm.toRingHom)
      (CommRingCat.ofHom (r₁).toRingHom)).symm.trans
      ((congrArg (fun ringMap : CommRingCat.of K₂ ⟶ CommRingCat.of F₁ =>
        Spec.map ringMap) hcoeff).trans
        (Spec.map_comp (CommRingCat.ofHom (r₂).toRingHom)
          (CommRingCat.ofHom Φ.symm.toRingHom)))
  have : IsIso sourceMap₁ := (genericFieldSourceIso p₁).isIso_hom
  apply (cancel_epi sourceMap₁).mp
  calc
    sourceMap₁ ≫ (pC₁ ≫ u.hom) = (sourceMap₁ ≫ pC₁) ≫ u.hom :=
      (Category.assoc sourceMap₁ pC₁ u.hom).symm
    _ = p₁ ≫ u.hom :=
      congrArg (fun morphism : Spec (.of F₁) ⟶ U₁ => morphism ≫ u.hom) sourcePoint₁
    _ = suppliedMap ≫ p₂ := hsource
    _ = suppliedMap ≫ (sourceMap₂ ≫ pC₂) :=
      congrArg (fun morphism : Spec (.of F₂) ⟶ U₂ => suppliedMap ≫ morphism)
        sourcePoint₂.symm
    _ = (suppliedMap ≫ sourceMap₂) ≫ pC₂ :=
      (Category.assoc suppliedMap sourceMap₂ pC₂).symm
    _ = (sourceMap₁ ≫ canonicalMap) ≫ pC₂ :=
      congrArg (fun morphism : Spec (.of F₁) ⟶ Spec U₂.functionField => morphism ≫ pC₂)
        mappedCoefficients.symm
    _ = sourceMap₁ ≫ (canonicalMap ≫ pC₂) :=
      Category.assoc sourceMap₁ canonicalMap pC₂

local notation "hsourceC" => genericSourceCanonicalSchemeSquare p₁ p₂ Φ u hsource
local notation "S" => schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ u hsource
local notation "SC" => schemeIsoFieldSourceGroupEquiv ΦC aC haC pC₁ pC₂ u hsourceC

omit [IsNormalIntegral U₂] in
include ha hsource in
/-- The original scheme-induced full groups commute with the actual
supplied-to-canonical coordinate changes. -/
theorem genericSourceCanonicalGroupSquare
    (g : π₁ᵉᵗ(ξ F₁ N₁ ≫ p₁)) : T₂ (S g) = SC (T₁ g) := by
  let _ : Algebra F₁ Ω₁ := sourceCanonicalNativeClosureAlgebra p₁
  let _ : Algebra F₂ Ω₂ := sourceCanonicalNativeClosureAlgebra p₂
  obtain ⟨σ, rfl⟩ := fieldSourceAbsoluteGaloisHom_surjective F₁ N₁ p₁ g
  rw [schemeIsoFieldSourceGroupEquiv_galois, sourceCanonicalNativeGroupEquiv_galois,
    sourceCanonicalNativeGroupEquiv_galois, schemeIsoFieldSourceGroupEquiv_galois]
  apply congrArg (fieldSourceAbsoluteGaloisHom K₂ Ω₂ pC₂)
  apply AlgEquiv.ext
  intro z
  simp only [FunctionField.nativeFieldIsoGaloisEquiv_apply]
  change ε₂ (a (σ (a.symm ((ε₂).symm z)))) =
    ε₂ (a ((ε₁).symm (ε₁ (σ ((ε₁).symm (ε₁ (a.symm ((ε₂).symm z))))))))
  rw [(ε₁).symm_apply_apply, (ε₁).symm_apply_apply]

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  [Algebra k F₁] [Algebra k F₂]
  (f₁ : U₁ ⟶ Spec (.of k)) (f₂ : U₂ ⟶ Spec (.of k))
  (hp₁ : p₁ ≫ f₁ = Spec.map (CommRingCat.ofHom (algebraMap k F₁)))
  (hp₂ : p₂ ≫ f₂ = Spec.map (CommRingCat.ofHom (algebraMap k F₂)))

variable (τ : k ≃+* k)
  (hΦ : ∀ x, Φ (algebraMap k F₁ x) = algebraMap k F₂ (τ x))

omit [IsNormalIntegral U₁] [IsNormalIntegral U₂] [Finite k] in
include hp₁ hp₂ hΦ in
/-- The same finite scalar automorphism is retained in canonical field coordinates. -/
theorem genericSourceCanonicalFieldEquiv_base (x : k) :
    let _ : Algebra k K₁ := f₁.functionFieldAlgebra
    let _ : Algebra k K₂ := f₂.functionFieldAlgebra
    ΦC (algebraMap k K₁ x) = algebraMap k K₂ (τ x) := by
  intro firstBaseAlgebra secondBaseAlgebra
  change (r₂).symm (Φ (r₁ (algebraMap k K₁ x))) = algebraMap k K₂ (τ x)
  have firstBase : r₁ (algebraMap k K₁ x) = algebraMap k F₁ x :=
    AlgebraicCurve.CurveModel.genericFieldSourceRingEquiv_base f₁ p₁ hp₁ x
  have secondBase : r₂ (algebraMap k K₂ (τ x)) = algebraMap k F₂ (τ x) :=
    AlgebraicCurve.CurveModel.genericFieldSourceRingEquiv_base f₂ p₂ hp₂ (τ x)
  apply (r₂).injective
  exact ((r₂).apply_symm_apply (Φ (r₁ (algebraMap k K₁ x)))).trans
    ((congrArg Φ firstBase).trans ((hΦ x).trans secondBase.symm))

local notation "hΦC" => genericSourceCanonicalFieldEquiv_base p₁ p₂ Φ k f₁ f₂ hp₁ hp₂ τ hΦ
local notation "πs₁" => arithmeticFundamentalGroupHom k κ f₁ (ξ F₁ N₁ ≫ p₁)
local notation "πs₂" => arithmeticFundamentalGroupHom k κ f₂ (ξ F₂ N₂ ≫ p₂)
local notation "πc₁" => arithmeticFundamentalGroupHom k κ f₁ (U₁.genericExtensionMorphism Ω₁)
local notation "πc₂" => arithmeticFundamentalGroupHom k κ f₂ (U₂.genericExtensionMorphism Ω₂)
local notation "D₁" => sourceCanonicalNativeFirstEquiv p₁ k κ f₁
local notation "D₂" => sourceCanonicalNativeFirstEquiv p₂ k κ f₂
local notation "S¹" => schemeIsoFieldSourceFirstEquiv Φ a ha p₁ p₂ u hsource
  k κ f₁ f₂ hp₁ hp₂ τ hΦ
local notation "SC¹" => schemeIsoFieldSourceFirstEquiv ΦC aC haC pC₁ pC₂ u hsourceC
  k κ f₁ f₂ (AlgebraicCurve.fromSpecStalk_genericPoint_comp_base f₁)
  (AlgebraicCurve.fromSpecStalk_genericPoint_comp_base f₂) τ hΦC

omit [IsNormalIntegral U₂] in
include hp₁ hp₂ hΦ in
/-- The actual scheme-induced full first map commutes with the same
original source-coordinate maps on every representative. -/
theorem genericSourceCanonicalFirstSquare
    (g : ArithmeticFirstQuotient (πs₁).toMonoidHom.ker) :
    let _ : Algebra k K₁ := f₁.functionFieldAlgebra
    let _ : Algebra k K₂ := f₂.functionFieldAlgebra
    D₂ (S¹ g) = SC¹ (D₁ g) := by
  intro firstBaseAlgebra secondBaseAlgebra
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel (πs₁).toMonoidHom.ker) g
  have canonicalBase₁ : pC₁ ≫ f₁ = Spec.map (CommRingCat.ofHom (algebraMap k K₁)) :=
    AlgebraicCurve.fromSpecStalk_genericPoint_comp_base f₁
  have canonicalBase₂ : pC₂ ≫ f₂ = Spec.map (CommRingCat.ofHom (algebraMap k K₂)) :=
    AlgebraicCurve.fromSpecStalk_genericPoint_comp_base f₂
  have sourceRepresentative := congrArg D₂
    (schemeIsoFieldSourceFirstEquiv_mk Φ a ha p₁ p₂ u hsource
      k κ f₁ f₂ hp₁ hp₂ τ hΦ z)
  have secondCoordinate := sourceCanonicalNativeFirstEquiv_mk p₂ k κ f₂ (S z)
  have groupCoordinate := congrArg (arithmeticFirstMk (πc₂).toMonoidHom.ker)
    (genericSourceCanonicalGroupSquare p₁ p₂ Φ a ha u hsource z)
  have canonicalRepresentative :
      SC¹ (arithmeticFirstMk (πc₁).toMonoidHom.ker (T₁ z)) =
        arithmeticFirstMk (πc₂).toMonoidHom.ker (SC (T₁ z)) :=
    schemeIsoFieldSourceFirstEquiv_mk ΦC aC haC pC₁ pC₂ u hsourceC
      k κ f₁ f₂ canonicalBase₁ canonicalBase₂ τ hΦC (T₁ z)
  have firstCoordinate := congrArg SC¹
    (sourceCanonicalNativeFirstEquiv_mk p₁ k κ f₁ z)
  exact sourceRepresentative.trans (secondCoordinate.trans
    (groupCoordinate.trans (canonicalRepresentative.symm.trans firstCoordinate.symm)))

end AnabelianGeometry.FiniteField
