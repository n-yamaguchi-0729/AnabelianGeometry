/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceClosureComparison
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso
public import Nyll.GaloisCohomology.Topology.FieldIsomorphismClosure
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.SemilinearConstantDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.OriginalArithmeticDegree
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackEquivalence
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FieldIsomorphismRayNaturality
public import Nyll.EtaleFundamentalGroups.GaloisCategories.Functoriality

/-!
# The original group map induced by a field-compatible scheme isomorphism

Extension of the original geometric point along the specified native
closure map, followed by the actual scheme pullback and equality of the
target point, constructs the group equivalence. Its original absolute
Galois square is proved on actual geometric-point actions.

For finite constants, the original semilinear coefficient square proves
preservation of the arithmetic marking. This supplies the induced full
first map without a separate group, marking or geometric-kernel premise.
-/

@[expose] public section

noncomputable section

attribute [local instance] AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isIso

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry TopologicalSpace
open ProCGroups.Abelian LocalClassFieldTheory

namespace AlgebraicGeometry.FiniteEtale

variable {F₁ F₂ : Type} [Field F₁] [Field F₂]
  {U₁ U₂ : Scheme} [IsIntegral U₁] [IsIntegral U₂]
  (Φ : F₁ ≃+* F₂)
  (a : SeparableClosure F₁ ≃+* SeparableClosure F₂)
  (ha : ∀ x, a (algebraMap F₁ (SeparableClosure F₁) x) =
    algebraMap F₂ (SeparableClosure F₂) (Φ x))
  (p₁ : Spec (.of F₁) ⟶ U₁) (p₂ : Spec (.of F₂) ⟶ U₂)
  (u : U₁ ≅ U₂)
  (hsource : p₁ ≫ u.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p₂)

local notation "Ω₁" => SeparableClosure F₁
local notation "Ω₂" => SeparableClosure F₂
local notation "s₁" => ξ F₁ Ω₁ ≫ p₁
local notation "s₂" => ξ F₂ Ω₂ ≫ p₂

include ha hsource in
omit [IsIntegral U₁] [IsIntegral U₂] in
/-- The actual closure spectrum map intertwines the original geometric
sources of the given scheme isomorphism. -/
theorem schemeIsoFieldSource_closurePoint :
    Spec.map (CommRingCat.ofHom a.symm.toRingHom) ≫ s₂ = s₁ ≫ u.hom := by
  have hcoeff : CommRingCat.ofHom (algebraMap F₂ Ω₂) ≫
      CommRingCat.ofHom a.symm.toRingHom =
        CommRingCat.ofHom Φ.symm.toRingHom ≫
          CommRingCat.ofHom (algebraMap F₁ Ω₁) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change a.symm (algebraMap F₂ Ω₂ x) = algebraMap F₁ Ω₁ (Φ.symm x)
    apply a.injective
    rw [a.apply_symm_apply, ha, Φ.apply_symm_apply]
  rw [Category.assoc, hsource, ← Category.assoc, ← Category.assoc]
  change (Spec.map (CommRingCat.ofHom a.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F₂ Ω₂))) ≫ p₂ =
    (Spec.map (CommRingCat.ofHom (algebraMap F₁ Ω₁)) ≫
      Spec.map (CommRingCat.ofHom Φ.symm.toRingHom)) ≫ p₂
  rw [← Spec.map_comp, hcoeff, Spec.map_comp]

include hsource in
omit [IsIntegral U₁] [IsIntegral U₂] in
/-- The transported target closure gives the original target geometric point. -/
theorem schemeIsoFieldSource_point :
    let _ : Algebra F₁ Ω₂ := GaloisCohomology.fieldIsoClosureAlgebra Φ
    (ξ F₁ Ω₂ ≫ p₁) ≫ u.hom = s₂ := by
  intro transportedClosureAlgebra
  have hcoeff : CommRingCat.ofHom Φ.symm.toRingHom ≫
      CommRingCat.ofHom (algebraMap F₁ Ω₂) =
        CommRingCat.ofHom (algebraMap F₂ Ω₂) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change algebraMap F₂ Ω₂ (Φ (Φ.symm x)) = algebraMap F₂ Ω₂ x
    rw [Φ.apply_symm_apply]
  rw [Category.assoc, hsource, ← Category.assoc]
  change (Spec.map (CommRingCat.ofHom (algebraMap F₁ Ω₂)) ≫
    Spec.map (CommRingCat.ofHom Φ.symm.toRingHom)) ≫ p₂ = _
  rw [← Spec.map_comp, hcoeff]

/-- The actual pointed group map of the original scheme isomorphism,
with the point comparison given by the specified closure extension. -/
def schemeIsoFieldSourceGroupEquiv : π₁ᵉᵗ(s₁) ≃ₜ* π₁ᵉᵗ(s₂) := by
  have : (pullback u.hom).IsEquivalence := by
    unfold AlgebraicGeometry.FiniteEtale.pullback
    infer_instance
  let _ : Algebra F₁ Ω₂ := GaloisCohomology.fieldIsoClosureAlgebra Φ
  let _ : IsSepClosure F₁ Ω₂ := GaloisCohomology.fieldIsoClosure_isSepClosure Φ
  let ea : Ω₁ ≃ₐ[F₁] Ω₂ := AlgEquiv.ofCommutes a ha
  exact (fieldSourceClosureGroupEquiv p₁ ea).trans
    ((fundamentalGroupEquivOfPullbackEquivalence u.hom (ξ F₁ Ω₂ ≫ p₁)).trans
      (continuousConjAut
        (eqToIso (congrArg fiber (schemeIsoFieldSource_point Φ p₁ p₂ u hsource)))))

/-- The native closure comparison and actual scheme pullback give a
single comparison of the original fiber functors. -/
def schemeIsoFieldSourceFiberIso : pullback u.hom ⋙ fiber s₁ ≅ fiber s₂ := by
  let _ : Algebra F₁ Ω₂ := GaloisCohomology.fieldIsoClosureAlgebra Φ
  let _ : IsSepClosure F₁ Ω₂ := GaloisCohomology.fieldIsoClosure_isSepClosure Φ
  let ea : Ω₁ ≃ₐ[F₁] Ω₂ := AlgEquiv.ofCommutes a ha
  exact Functor.isoWhiskerLeft (pullback u.hom) (fieldSourceClosureFiberIso p₁ ea) ≪≫
    pullbackFiberIso u.hom (ξ F₁ Ω₂ ≫ p₁) ≪≫
      eqToIso (congrArg fiber (schemeIsoFieldSource_point Φ p₁ p₂ u hsource))

/-- The native scheme group map is induced by its actual fiber comparison. -/
theorem schemeIsoFieldSourceGroupEquiv_eq_autHom (g : π₁ᵉᵗ(s₁)) :
    schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ u hsource g =
      CategoryTheory.PreGaloisCategory.autHomOfCompIso (pullback u.hom)
        (schemeIsoFieldSourceFiberIso Φ a ha p₁ p₂ u hsource) g := by
  apply Aut.ext
  ext Z z
  rfl

/-- Comparing the native closure pointing with any other actual pointing
changes the scheme-induced map by an explicit inner automorphism. -/
theorem schemeIsoFieldSourceGroupEquiv_inner_of_comparison
    (t : pullback u.hom ⋙ fiber s₁ ≅ fiber s₂) :
    ∃ δ : π₁ᵉᵗ(s₂), ∀ g : π₁ᵉᵗ(s₁),
      schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ u hsource g =
        δ * CategoryTheory.PreGaloisCategory.autHomOfCompIso (pullback u.hom) t g * δ⁻¹ := by
  refine ⟨Aut.of (t.symm ≪≫ schemeIsoFieldSourceFiberIso Φ a ha p₁ p₂ u hsource), ?_⟩
  intro g
  rw [schemeIsoFieldSourceGroupEquiv_eq_autHom]
  exact CategoryTheory.PreGaloisCategory.autHomOfCompIso_eq_conj (pullback u.hom)
    t (schemeIsoFieldSourceFiberIso Φ a ha p₁ p₂ u hsource) g

/-- On every original absolute automorphism the scheme-induced map is
the literal native conjugation by the specified closure isomorphism. -/
theorem schemeIsoFieldSourceGroupEquiv_galois (σ : Gal(Ω₁/F₁)) :
    schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ u hsource
        (fieldSourceAbsoluteGaloisHom F₁ Ω₁ p₁ σ) =
      fieldSourceAbsoluteGaloisHom F₂ Ω₂ p₂
        (FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ) := by
  let _ : Algebra F₁ Ω₂ := GaloisCohomology.fieldIsoClosureAlgebra Φ
  let _ : IsSepClosure F₁ Ω₂ := GaloisCohomology.fieldIsoClosure_isSepClosure Φ
  let : Algebra F₂ F₁ := Φ.symm.toRingHom.toAlgebra
  have : IsScalarTower F₂ F₁ Ω₂ := IsScalarTower.of_algebraMap_eq (fun x => by
    change algebraMap F₂ Ω₂ x = algebraMap F₂ Ω₂ (Φ (Φ.symm x))
    rw [Φ.apply_symm_apply])
  let ea : Ω₁ ≃ₐ[F₁] Ω₂ := AlgEquiv.ofCommutes a ha
  let δ := AlgEquiv.autCongr ea σ
  have hδ : δ.restrictScalars F₂ = FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ := by
    apply AlgEquiv.ext
    intro x
    change a (σ (a.symm x)) = FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ x
    exact (FunctionField.nativeFieldIsoGaloisEquiv_apply Φ a ha σ x).symm
  change continuousConjAut
      (eqToIso (congrArg fiber (schemeIsoFieldSource_point Φ p₁ p₂ u hsource)))
        (fundamentalGroupHom u.hom (ξ F₁ Ω₂ ≫ p₁)
          (fieldSourceClosureGroupEquiv p₁ ea
            (fieldSourceAbsoluteGaloisHom F₁ Ω₁ p₁ σ))) = _
  rw [fieldSourceClosureGroupEquiv_galois]
  exact (fieldSourceAbsoluteGaloisHom_naturality F₂ F₁ Ω₂ u.hom p₁ p₂
    (schemeIsoFieldSource_point Φ p₁ p₂ u hsource) δ).trans
      (congrArg (fieldSourceAbsoluteGaloisHom F₂ Ω₂ p₂) hδ)

include hsource in
omit [IsIntegral U₁] [IsIntegral U₂] in
/-- The coefficient equation of the actual generic field map follows
from the semilinear scheme square and the two original generic sources. -/
theorem schemeIsoFieldSource_coefficients
    (k : Type) [Field k] [Algebra k F₁] [Algebra k F₂]
    (f₁ : U₁ ⟶ Spec (.of k)) (f₂ : U₂ ⟶ Spec (.of k))
    (hp₁ : p₁ ≫ f₁ = Spec.map (CommRingCat.ofHom (algebraMap k F₁)))
    (hp₂ : p₂ ≫ f₂ = Spec.map (CommRingCat.ofHom (algebraMap k F₂)))
    (τ : k ≃+* k)
    (hbase : u.hom ≫ f₂ ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) = f₁)
    (r : k) : Φ (algebraMap k F₁ r) = algebraMap k F₂ (τ r) := by
  have hs : Spec.map (CommRingCat.ofHom τ.toRingHom ≫
      CommRingCat.ofHom (algebraMap k F₂) ≫ CommRingCat.ofHom Φ.symm.toRingHom) =
      Spec.map (CommRingCat.ofHom (algebraMap k F₁)) := by
    rw [Spec.map_comp, Spec.map_comp, ← hp₂, ← Category.assoc, ← hsource]
    simp only [Category.assoc, hbase]
    exact hp₁
  have h := congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of F₁ => f r)
    (Spec.map_injective hs)
  exact (congrArg Φ h).symm.trans (Φ.apply_symm_apply _)

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  [Algebra k F₁] [Algebra k F₂]
  [IsNormalIntegral U₁] [IsDominant p₁] [IsPreimmersion p₁]
  (f₁ : U₁ ⟶ Spec (.of k)) (f₂ : U₂ ⟶ Spec (.of k))
  (hp₁ : p₁ ≫ f₁ = Spec.map (CommRingCat.ofHom (algebraMap k F₁)))
  (hp₂ : p₂ ≫ f₂ = Spec.map (CommRingCat.ofHom (algebraMap k F₂)))
  (τ : k ≃+* k)
  (hΦ : ∀ c, Φ (algebraMap k F₁ c) = algebraMap k F₂ (τ c))

local notation "π₁" => arithmeticFundamentalGroupHom k κ f₁ s₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ f₂ s₂
local notation "T" => schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ u hsource

include hp₁ hp₂ hΦ in
/-- A semilinear scheme isomorphism over finite constants preserves the
original arithmetic marking on the entire original fundamental group. -/
theorem schemeIsoFieldSourceGroupEquiv_over_base (g : π₁ᵉᵗ(s₁)) :
    π₂ (T g) = π₁ g := by
  let _ : Algebra k Ω₁ := ((algebraMap F₁ Ω₁).comp (algebraMap k F₁)).toAlgebra
  let _ : Algebra k Ω₂ := ((algebraMap F₂ Ω₂).comp (algebraMap k F₂)).toAlgebra
  let _ : IsScalarTower k F₁ Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsScalarTower k F₂ Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Fintype k := Fintype.ofFinite k
  obtain ⟨σ, rfl⟩ := fieldSourceAbsoluteGaloisHom_surjective F₁ Ω₁ p₁ g
  have hb₁ : (ξ F₁ Ω₁ ≫ p₁) ≫ f₁ = ξ k Ω₁ := by
    rw [Category.assoc, hp₁]
    rw [← Spec.map_comp]
    rfl
  have hb₂ : (ξ F₂ Ω₂ ≫ p₂) ≫ f₂ = ξ k Ω₂ := by
    rw [Category.assoc, hp₂]
    rw [← Spec.map_comp]
    rfl
  apply (residueAbsoluteFrobeniusEquivIn k κ).symm.injective
  change residueAbsoluteDegreeIn k κ
      (π₂ (T (fieldSourceAbsoluteGaloisHom F₁ Ω₁ p₁ σ))) =
    residueAbsoluteDegreeIn k κ (π₁ (fieldSourceAbsoluteGaloisHom F₁ Ω₁ p₁ σ))
  rw [schemeIsoFieldSourceGroupEquiv_galois,
    arithmeticDegree_fieldSource_eq_absoluteConstantDegree k F₂ Ω₂ f₂ p₂ κ hb₂,
    arithmeticDegree_fieldSource_eq_absoluteConstantDegree k F₁ Ω₁ f₁ p₁ κ hb₁]
  exact FunctionField.nativeFieldIsoGaloisEquiv_constantDegree τ Φ hΦ a ha σ

include hp₁ hp₂ hΦ in
/-- The geometric kernel comparison is a consequence of the actual
semilinear arithmetic square, not an extra geometricity input. -/
theorem schemeIsoFieldSourceGroupEquiv_geometricKernel :
    (π₁).toMonoidHom.ker.map (T).toMonoidHom = (π₂).toMonoidHom.ker := by
  have hT := schemeIsoFieldSourceGroupEquiv_over_base
    Φ a ha p₁ p₂ u hsource k κ f₁ f₂ hp₁ hp₂ τ hΦ
  apply Subgroup.ext
  intro g
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact (hT b).trans hb
  · intro hg
    refine ⟨(T).symm g, ?_, (T).apply_symm_apply g⟩
    have h := hT ((T).symm g)
    rw [(T).apply_symm_apply] at h
    exact h.symm.trans hg

/-- The full first map induced by the actual semilinear scheme
isomorphism and its specified extension of generic geometric points. -/
def schemeIsoFieldSourceFirstEquiv :
    ArithmeticFirstQuotient (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (π₂).toMonoidHom.ker :=
  arithmeticFirstCongr (π₁).toMonoidHom.ker (π₂).toMonoidHom.ker T
    (schemeIsoFieldSourceGroupEquiv_geometricKernel
      Φ a ha p₁ p₂ u hsource k κ f₁ f₂ hp₁ hp₂ τ hΦ)

/-- Every original first representative retains its actual scheme image. -/
theorem schemeIsoFieldSourceFirstEquiv_mk (g : π₁ᵉᵗ(s₁)) :
    schemeIsoFieldSourceFirstEquiv Φ a ha p₁ p₂ u hsource
        k κ f₁ f₂ hp₁ hp₂ τ hΦ (arithmeticFirstMk (π₁).toMonoidHom.ker g) =
      arithmeticFirstMk (π₂).toMonoidHom.ker (T g) := rfl

/-- The induced full first map retains the same arithmetic label. -/
theorem schemeIsoFieldSourceFirstEquiv_over_base
    (g : ArithmeticFirstQuotient (π₁).toMonoidHom.ker) :
    arithmeticFirstProjection π₂
        (schemeIsoFieldSourceFirstEquiv Φ a ha p₁ p₂ u hsource
          k κ f₁ f₂ hp₁ hp₂ τ hΦ g) = arithmeticFirstProjection π₁ g := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel (π₁).toMonoidHom.ker) g
  have hrepresentative :
      schemeIsoFieldSourceFirstEquiv Φ a ha p₁ p₂ u hsource
          k κ f₁ f₂ hp₁ hp₂ τ hΦ (arithmeticFirstMk (π₁).toMonoidHom.ker b) =
        arithmeticFirstMk (π₂).toMonoidHom.ker (T b) :=
    schemeIsoFieldSourceFirstEquiv_mk
      Φ a ha p₁ p₂ u hsource k κ f₁ f₂ hp₁ hp₂ τ hΦ b
  have htarget :
      arithmeticFirstProjection π₂ (arithmeticFirstMk (π₂).toMonoidHom.ker (T b)) =
        π₂ (T b) := arithmeticFirstProjection_apply_mk π₂ (T b)
  have hsourceLabel :
      arithmeticFirstProjection π₁ (arithmeticFirstMk (π₁).toMonoidHom.ker b) = π₁ b :=
    arithmeticFirstProjection_apply_mk π₁ b
  exact ((congrArg (arithmeticFirstProjection π₂) hrepresentative).trans htarget).trans
    ((schemeIsoFieldSourceGroupEquiv_over_base
      Φ a ha p₁ p₂ u hsource k κ f₁ f₂ hp₁ hp₂ τ hΦ b).trans hsourceLabel.symm)

end AlgebraicGeometry.FiniteEtale
