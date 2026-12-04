/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildAbelianImages
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildRayComparison
public import Nyll.EtaleFundamentalGroups.GaloisCovers.CurveRayArtinKernel
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayWildImageTransport
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.ArithmeticConstantScaling
public import Nyll.ClassFieldTheory.AbstractClassFieldTheory.Degree.Fields
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGalois
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayArtinRamification
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayArtinSeparation
public import Nyll.ProCGroups.Abelian.FirstQuotientRamification
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization

/-!
# Ray transport for actual generic field sources

An isomorphism of the original fundamental-group abelianizations which
preserves their original ordinary-inertia images also preserves their
original principal-unit images. The actual boundary correspondence then
preserves the actual abelian image of the boundary-wild kernel.

Quotienting these original abelianizations and using the proved native
boundary-wild/ray comparisons constructs the actual ray isomorphism. Its
square with the original fundamental-group ray maps is proved on the
same original representatives. The arithmetic degree follows from that
square and the original marked arithmetic character.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve SchemeTheory LocalClassFieldTheory TopologicalSpace

namespace EtaleFundamentalGroups.Tame


section GenericAbelianMap

variable {k F : Type u} [Field k] [Finite k] [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F] [HasPrincipalDivisors k F]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]
  (p : Spec (.of F) ⟶ U) [IsDominant p] [IsPreimmersion p]
  (hp : p ≫ (j ≫ c) = Spec.map (CommRingCat.ofHom (algebraMap k F)))

local notation "Ω" => SeparableClosure F
local notation "Π" => π₁ᵉᵗ(ξ F Ω ≫ p)
local notation "G" => Gal(SeparableClosure F/F)
local notation "m" => Inertia.genericSourceBoundaryModulus c j p hp
local notation "Ab" => ProCGroups.Abelian.TopologicalAbelianization.mk

/-- The actual original ray map factored through the original
fundamental-group abelianization. -/
def genericBoundaryRayAbelianHom :
    TopologicalAbelianization Π →ₜ*
      (localAbsoluteAbelianProfinite F ⧸ FunctionField.RayClass.artinRaySubgroup m) := by
  let : CommGroup (localAbsoluteAbelianProfinite F) :=
    inferInstanceAs (CommGroup (TopologicalAbelianization G))
  have : IsClosed (FunctionField.RayClass.artinRaySubgroup m :
      Set (localAbsoluteAbelianProfinite F)) := FunctionField.RayClass.isClosed_artinRaySubgroup m
  exact ProCGroups.Abelian.TopologicalAbelianization.lift (genericBoundaryRayHom c j p hp)

/-- The abelian map retains each original fundamental-group representative. -/
theorem genericBoundaryRayAbelianHom_mk (γ : Π) :
    genericBoundaryRayAbelianHom c j p hp (Ab Π γ) = genericBoundaryRayHom c j p hp γ := rfl

/-- The induced generic absolute Galois map followed by the ray map is
 the original ray quotient on every absolute abelian class. -/
theorem genericBoundaryRayAbelianHom_fieldSource
    (a : localAbsoluteAbelianProfinite F) :
    genericBoundaryRayAbelianHom c j p hp
        (ProCGroups.Abelian.TopologicalAbelianization.map
          (fieldSourceAbsoluteGaloisHom F (SeparableClosure F) p) a) =
      QuotientGroup.mk' (FunctionField.RayClass.artinRaySubgroup m) a := by
  obtain ⟨σ, rfl⟩ := ProCGroups.Abelian.TopologicalAbelianization.surjective_mk G a
  rw [ProCGroups.Abelian.TopologicalAbelianization.map_apply_mk,
    genericBoundaryRayAbelianHom_mk, genericBoundaryRayHom_fieldSource]

/-- Every actual ray class comes from an original fundamental-group
abelian class, by the original generic Galois map. -/
theorem genericBoundaryRayAbelianHom_surjective :
    Function.Surjective (genericBoundaryRayAbelianHom c j p hp) := by
  intro a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective
    (FunctionField.RayClass.artinRaySubgroup m) a
  obtain ⟨σ, rfl⟩ := ProCGroups.Abelian.TopologicalAbelianization.surjective_mk G b
  exact ⟨Ab Π (fieldSourceAbsoluteGaloisHom F Ω p σ),
    genericBoundaryRayHom_fieldSource c j p hp σ⟩

/-- Mapping an original subgroup through the actual ray map agrees with
first taking its original abelian image. -/
theorem genericBoundaryRayAbelianHom_subgroup (H : Subgroup Π) :
    (H.map (Ab Π)).map (genericBoundaryRayAbelianHom c j p hp).toMonoidHom =
      H.map (genericBoundaryRayHom c j p hp).toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

section Arithmetic

/-- The original arithmetic character on the same abelian ray
representative is scaled by the actual finite constant degree. This
formula also applies when the original base does not contain all constants. -/
theorem genericBoundaryRayAbelianHom_scaled_degree (a : TopologicalAbelianization Π) :
    let _ : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
    let _ : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
    ProCGroups.Abelian.TopologicalAbelianization.lift
        (originalArithmeticDegree k F Ω (j ≫ c) p) a =
      Multiplicative.ofAdd
        (Module.finrank k (algebraicClosure k F) •
          (FunctionField.RayClass.rayAbelianDegree m
            (genericBoundaryRayAbelianHom c j p hp a)).toAdd) := by
  intro closureAlgebra closureTower
  obtain ⟨g, rfl⟩ := ProCGroups.Abelian.TopologicalAbelianization.surjective_mk Π a
  obtain ⟨σ, rfl⟩ := fieldSourceAbsoluteGaloisHom_surjective F Ω p g
  have hbase : (ξ F Ω ≫ p) ≫ (j ≫ c) = ξ k Ω := by
    rw [Category.assoc, hp]
    rw [← Spec.map_comp]
    exact congrArg (fun h : k →+* Ω => Spec.map (CommRingCat.ofHom h))
      (IsScalarTower.algebraMap_eq k F Ω).symm
  rw [ProCGroups.Abelian.TopologicalAbelianization.lift_apply_mk,
    genericBoundaryRayAbelianHom_mk, genericBoundaryRayHom_fieldSource]
  exact FunctionField.RayClass.originalArithmeticDegree_fieldSource_ray_scaled
    k F (j ≫ c) p m hbase σ

variable [GeometricallyIntegral (j ≫ c)]

/-- The actual ray degree on every original abelian representative is
the lift of the original arithmetic Frobenius character. -/
theorem genericBoundaryRayAbelianHom_degree (a : TopologicalAbelianization Π) :
    let _ : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
    let _ : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
    FunctionField.RayClass.rayAbelianDegree m (genericBoundaryRayAbelianHom c j p hp a) =
      ProCGroups.Abelian.TopologicalAbelianization.lift
        (originalArithmeticDegree k F Ω (j ≫ c) p) a := by
  intro closureAlgebra closureTower
  obtain ⟨γ, rfl⟩ := ProCGroups.Abelian.TopologicalAbelianization.surjective_mk Π a
  exact genericBoundaryWildRayEquiv_degree c j p hp γ

end Arithmetic

end GenericAbelianMap

section TwoGenericSources

variable {k₁ k₂ F₁ F₂ : Type u}
  [Field k₁] [Finite k₁] [Field k₂] [Finite k₂]
  [Field F₁] [Algebra k₁ F₁] [Field F₂] [Algebra k₂ F₂]
  [Algebra (RatFunc k₁) F₁] [IsScalarTower k₁ (RatFunc k₁) F₁]
  [FunctionField k₁ F₁] [HasPrincipalDivisors k₁ F₁]
  [Algebra (RatFunc k₂) F₂] [IsScalarTower k₂ (RatFunc k₂) F₂]
  [FunctionField k₂ F₂] [HasPrincipalDivisors k₂ F₂]
  {X₁ U₁ X₂ U₂ : Scheme.{u}}
  [IsIntegral X₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsIntegral X₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : X₁ ⟶ Spec (.of k₁)) [SmoothOfRelativeDimension 1 c₁] [IsProper c₁]
  (j₁ : U₁ ⟶ X₁) [IsOpenImmersion j₁]
  (p₁ : Spec (.of F₁) ⟶ U₁) [IsDominant p₁] [IsPreimmersion p₁]
  (hp₁ : p₁ ≫ (j₁ ≫ c₁) = Spec.map (CommRingCat.ofHom (algebraMap k₁ F₁)))
  (c₂ : X₂ ⟶ Spec (.of k₂)) [SmoothOfRelativeDimension 1 c₂] [IsProper c₂]
  (j₂ : U₂ ⟶ X₂) [IsOpenImmersion j₂]
  (p₂ : Spec (.of F₂) ⟶ U₂) [IsDominant p₂] [IsPreimmersion p₂]
  (hp₂ : p₂ ≫ (j₂ ≫ c₂) = Spec.map (CommRingCat.ofHom (algebraMap k₂ F₂)))

local notation "Ω₁" => SeparableClosure F₁
local notation "Ω₂" => SeparableClosure F₂
local notation "Π₁" => π₁ᵉᵗ(ξ F₁ Ω₁ ≫ p₁)
local notation "Π₂" => π₁ᵉᵗ(ξ F₂ Ω₂ ≫ p₂)
local notation "N₁" => boundaryWildKernel k₁ F₁ Ω₁ c₁ j₁ p₁
local notation "N₂" => boundaryWildKernel k₂ F₂ Ω₂ c₂ j₂ p₂
local notation "B₁" => BoundaryWildQuotient k₁ F₁ Ω₁ c₁ j₁ p₁
local notation "B₂" => BoundaryWildQuotient k₂ F₂ Ω₂ c₂ j₂ p₂
local notation "m₁" => Inertia.genericSourceBoundaryModulus c₁ j₁ p₁ hp₁
local notation "m₂" => Inertia.genericSourceBoundaryModulus c₂ j₂ p₂ hp₂
local notation "a₁" => Inertia.absoluteAbelianMap (K := F₁)
  (fieldSourceAbsoluteGaloisHom F₁ Ω₁ p₁)
local notation "a₂" => Inertia.absoluteAbelianMap (K := F₂)
  (fieldSourceAbsoluteGaloisHom F₂ Ω₂ p₂)
local notation "Ab" => ProCGroups.Abelian.TopologicalAbelianization.mk

variable (hchar : ringChar k₁ = ringChar k₂)
  (α : TopologicalAbelianization
      (π₁ᵉᵗ(Spec.map (CommRingCat.ofHom (algebraMap F₁ (SeparableClosure F₁))) ≫ p₁)) ≃ₜ*
    TopologicalAbelianization
      (π₁ᵉᵗ(Spec.map (CommRingCat.ofHom (algebraMap F₂ (SeparableClosure F₂))) ≫ p₂)))
  (eX : closedPoints X₁ ≃ closedPoints X₂)
  (hboundary : ∀ x : closedPoints X₁,
    x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂)
  (hinertia : ∀ x : closedPoints X₁,
    ((FunctionField.RayClass.placeArtinUnitImage
      (Inertia.genericSourcePlaceEquiv c₁ j₁ p₁ hp₁ x) 0).map
      (Inertia.absoluteAbelianMap (K := F₁)
        (fieldSourceAbsoluteGaloisHom F₁ (SeparableClosure F₁) p₁)).toMonoidHom).map
      (ContinuousMulEquiv.toMulEquiv α).toMonoidHom =
        (FunctionField.RayClass.placeArtinUnitImage
          (Inertia.genericSourcePlaceEquiv c₂ j₂ p₂ hp₂ (eX x)) 0).map
            (Inertia.absoluteAbelianMap (K := F₂)
              (fieldSourceAbsoluteGaloisHom F₂ (SeparableClosure F₂) p₂)).toMonoidHom)

include hchar hinertia in
omit [IsNormalIntegral U₁] in
/-- Ordinary-inertia image preservation forces actual principal-unit
image preservation in the original fundamental-group abelianization. -/
theorem genericPrincipalUnitImage_transport (x : closedPoints X₁) :
    ((FunctionField.RayClass.placeArtinUnitImage
      (Inertia.genericSourcePlaceEquiv c₁ j₁ p₁ hp₁ x) 1).map
      (a₁).toMonoidHom).map (ContinuousMulEquiv.toMulEquiv α).toMonoidHom =
        (FunctionField.RayClass.placeArtinUnitImage
          (Inertia.genericSourcePlaceEquiv c₂ j₂ p₂ hp₂ (eX x)) 1).map (a₂).toMonoidHom := by
  let f := (ContinuousMonoidHom.toContinuousMonoidHom α).comp a₁
  have hzero :
      (FunctionField.RayClass.placeArtinUnitImage
        (Inertia.genericSourcePlaceEquiv c₁ j₁ p₁ hp₁ x) 0).map
        f.toMonoidHom =
          (FunctionField.RayClass.placeArtinUnitImage
            (Inertia.genericSourcePlaceEquiv c₂ j₂ p₂ hp₂ (eX x)) 0).map (a₂).toMonoidHom := by
    change (FunctionField.RayClass.placeArtinUnitImage
      (Inertia.genericSourcePlaceEquiv c₁ j₁ p₁ hp₁ x) 0).map
        ((ContinuousMulEquiv.toMulEquiv α).toMonoidHom.comp (a₁).toMonoidHom) = _
    rw [← Subgroup.map_map]
    exact hinertia x
  have ha₂ : Function.Surjective (a₂) :=
    ProCGroups.Abelian.TopologicalAbelianization.surjective_map_of_surjective
      (fieldSourceAbsoluteGaloisHom F₂ Ω₂ p₂)
      (fieldSourceAbsoluteGaloisHom_surjective F₂ Ω₂ p₂)
  let Q : Type u := localAbsoluteAbelianProfinite F₂ ⧸ (a₂).toMonoidHom.ker
  let eQ : Q ≃* TopologicalAbelianization Π₂ :=
    QuotientGroup.quotientKerEquivOfSurjective (a₂).toMonoidHom ha₂
  have heQ : Continuous eQ := by
    refine (QuotientGroup.isQuotientMap_mk (a₂).toMonoidHom.ker).continuous_iff.2 ?_
    convert (a₂).continuous_toFun using 1
    funext g
    rfl
  let qEquiv : Q ≃ₜ* TopologicalAbelianization Π₂ :=
    ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
      eQ.toMonoidHom heQ eQ.bijective
  have : T2Space Q := qEquiv.symm.toHomeomorph.t2Space
  let r : TopologicalAbelianization Π₂ →ₜ* Q :=
    ContinuousMonoidHom.toContinuousMonoidHom qEquiv.symm
  have hzeroQ := congrArg (Subgroup.map r.toMonoidHom) hzero
  rw [Subgroup.map_map, Subgroup.map_map] at hzeroQ
  have honeQ := FunctionField.RayClass.placeArtinUnitImage_one_map_eq_of_zero_images_eq
    (Inertia.genericSourcePlaceEquiv c₁ j₁ p₁ hp₁ x)
    (Inertia.genericSourcePlaceEquiv c₂ j₂ p₂ hp₂ (eX x))
    (r.comp f) (r.comp a₂) hchar hzeroQ
  rw [Subgroup.map_map]
  apply Subgroup.map_injective (f := r.toMonoidHom) qEquiv.symm.injective
  rw [Subgroup.map_map, Subgroup.map_map]
  exact honeQ

include hchar eX hboundary hinertia in
omit [IsNormalIntegral U₁] in
/-- The actual abelian images of the original closed boundary-wild
kernels correspond. This is derived from ordinary inertia and the actual
boundary correspondence, without a wild-image preservation premise. -/
theorem genericBoundaryWildKernel_abelian_image_transport :
    ((N₁).map (Ab Π₁)).map (ContinuousMulEquiv.toMulEquiv α).toMonoidHom = (N₂).map (Ab Π₂) := by
  rw [genericBoundaryWildKernel_abelian_localUnits c₁ j₁ p₁ hp₁,
    genericBoundaryWildKernel_abelian_localUnits c₂ j₂ p₂ hp₂,
    ProCGroups.Abelian.subgroup_topologicalClosure_map_equiv]
  apply congrArg Subgroup.topologicalClosure
  simp only [Subgroup.map_iSup]
  apply le_antisymm
  · apply iSup_le
    intro x
    apply iSup_le
    intro hx
    have heq := genericPrincipalUnitImage_transport c₁ j₁ p₁ hp₁
      c₂ j₂ p₂ hp₂ hchar α eX hinertia x
    exact heq.le.trans
      (le_iSup_of_le (eX x) (le_iSup_of_le ((hboundary x).mp hx) le_rfl))
  · apply iSup_le
    intro y
    apply iSup_le
    intro hy
    have hx : (eX.symm y).val ∉ Set.range j₁ := by
      apply (hboundary (eX.symm y)).mpr
      simpa only [Equiv.apply_symm_apply] using hy
    have heq := genericPrincipalUnitImage_transport c₁ j₁ p₁ hp₁
      c₂ j₂ p₂ hp₂ hchar α eX hinertia (eX.symm y)
    rw [Equiv.apply_symm_apply] at heq
    exact heq.symm.le.trans (le_iSup_of_le (eX.symm y) (le_iSup_of_le hx le_rfl))

/-- The actual abelianized boundary-wild quotients reconstructed from
original abelian inertia images. -/
def genericBoundaryWildAbelianEquivOfInertia :
    TopologicalAbelianization B₁ ≃ₜ* TopologicalAbelianization B₂ :=
  ProCGroups.Abelian.closedNormalAbelianQuotientCongr N₁ N₂
    (boundaryWildKernel_isClosed k₁ F₁ Ω₁ c₁ j₁ p₁)
    (boundaryWildKernel_isClosed k₂ F₂ Ω₂ c₂ j₂ p₂) α
    (genericBoundaryWildKernel_abelian_image_transport c₁ j₁ p₁ hp₁
      c₂ j₂ p₂ hp₂ hchar α eX hboundary hinertia)

/-- The actual reduced ray isomorphism constructed from the original
fundamental-group abelianization and its recovered ordinary inertia. -/
def genericRayEquivOfInertia :
    (localAbsoluteAbelianProfinite F₁ ⧸ FunctionField.RayClass.artinRaySubgroup m₁) ≃ₜ*
      (localAbsoluteAbelianProfinite F₂ ⧸ FunctionField.RayClass.artinRaySubgroup m₂) :=
  (genericBoundaryWildRayEquiv c₁ j₁ p₁ hp₁).symm.trans
    ((genericBoundaryWildAbelianEquivOfInertia c₁ j₁ p₁ hp₁
      c₂ j₂ p₂ hp₂ hchar α eX hboundary hinertia).trans
      (genericBoundaryWildRayEquiv c₂ j₂ p₂ hp₂))

/-- The reconstructed ray isomorphism commutes with the actual original
abelian ray maps on every original abelian representative. -/
theorem genericRayEquivOfInertia_abelian (a : TopologicalAbelianization Π₁) :
    genericRayEquivOfInertia c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar α eX hboundary hinertia
      (genericBoundaryRayAbelianHom c₁ j₁ p₁ hp₁ a) =
        genericBoundaryRayAbelianHom c₂ j₂ p₂ hp₂ (α a) := by
  obtain ⟨g, rfl⟩ := ProCGroups.Abelian.TopologicalAbelianization.surjective_mk Π₁ a
  obtain ⟨h, hh⟩ := ProCGroups.Abelian.TopologicalAbelianization.surjective_mk Π₂ (α (Ab Π₁ g))
  let β := genericBoundaryWildAbelianEquivOfInertia c₁ j₁ p₁ hp₁
    c₂ j₂ p₂ hp₂ hchar α eX hboundary hinertia
  have hβ : β (Ab B₁ (boundaryWildProjection k₁ F₁ Ω₁ c₁ j₁ p₁ g)) =
      Ab B₂ (boundaryWildProjection k₂ F₂ Ω₂ c₂ j₂ p₂ h) :=
    ProCGroups.Abelian.closedNormalAbelianQuotientCongr_mk N₁ N₂
      (boundaryWildKernel_isClosed k₁ F₁ Ω₁ c₁ j₁ p₁)
      (boundaryWildKernel_isClosed k₂ F₂ Ω₂ c₂ j₂ p₂) α
      (genericBoundaryWildKernel_abelian_image_transport c₁ j₁ p₁ hp₁
        c₂ j₂ p₂ hp₂ hchar α eX hboundary hinertia)
      g h hh.symm
  rw [← hh]
  change genericBoundaryWildRayEquiv c₂ j₂ p₂ hp₂
    (β ((genericBoundaryWildRayEquiv c₁ j₁ p₁ hp₁).symm
      (genericBoundaryWildRayEquiv c₁ j₁ p₁ hp₁
        (Ab B₁ (boundaryWildProjection k₁ F₁ Ω₁ c₁ j₁ p₁ g))))) =
    genericBoundaryWildRayEquiv c₂ j₂ p₂ hp₂ (Ab B₂ (boundaryWildProjection k₂ F₂ Ω₂ c₂ j₂ p₂ h))
  rw [ContinuousMulEquiv.symm_apply_apply, hβ]

/-- Corresponding original abelian subgroup images have corresponding
actual ray images under the constructed ray map. -/
theorem genericRayEquivOfInertia_subgroup (H : Subgroup Π₁) (J : Subgroup Π₂)
    (hHJ : (H.map (Ab Π₁)).map (ContinuousMulEquiv.toMulEquiv α).toMonoidHom = J.map (Ab Π₂)) :
    (H.map (genericBoundaryRayHom c₁ j₁ p₁ hp₁).toMonoidHom).map
      (genericRayEquivOfInertia c₁ j₁ p₁ hp₁
        c₂ j₂ p₂ hp₂ hchar α eX hboundary hinertia).toMulEquiv.toMonoidHom =
        J.map (genericBoundaryRayHom c₂ j₂ p₂ hp₂).toMonoidHom := by
  have hsquare :
      (genericRayEquivOfInertia c₁ j₁ p₁ hp₁
        c₂ j₂ p₂ hp₂ hchar α eX hboundary hinertia).toMulEquiv.toMonoidHom.comp
        (genericBoundaryRayAbelianHom c₁ j₁ p₁ hp₁).toMonoidHom =
      (genericBoundaryRayAbelianHom c₂ j₂ p₂ hp₂).toMonoidHom.comp
        (ContinuousMulEquiv.toMulEquiv α).toMonoidHom := by
    apply MonoidHom.ext
    intro a
    exact genericRayEquivOfInertia_abelian c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar α eX hboundary hinertia a
  rw [← genericBoundaryRayAbelianHom_subgroup c₁ j₁ p₁ hp₁ H, Subgroup.map_map,
    hsquare, ← Subgroup.map_map, hHJ, genericBoundaryRayAbelianHom_subgroup]

section Arithmetic

/-- Preservation of the original arithmetic abelian character implies
preservation of the actual ray degree for the constructed ray map.
The constant degrees agree because their arithmetic images agree; neither
geometric integrality over the original base nor degree equality is assumed. -/
theorem genericRayEquivOfInertia_degree :
    let _ : Algebra k₁ Ω₁ := ((algebraMap F₁ Ω₁).comp (algebraMap k₁ F₁)).toAlgebra
    let _ : IsScalarTower k₁ F₁ Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k₂ Ω₂ := ((algebraMap F₂ Ω₂).comp (algebraMap k₂ F₂)).toAlgebra
    let _ : IsScalarTower k₂ F₂ Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (_ : ∀ a : TopologicalAbelianization Π₁,
      ProCGroups.Abelian.TopologicalAbelianization.lift
        (originalArithmeticDegree k₂ F₂ Ω₂ (j₂ ≫ c₂) p₂) (α a) =
      ProCGroups.Abelian.TopologicalAbelianization.lift
        (originalArithmeticDegree k₁ F₁ Ω₁ (j₁ ≫ c₁) p₁) a)
    (g : localAbsoluteAbelianProfinite F₁ ⧸ FunctionField.RayClass.artinRaySubgroup m₁),
    FunctionField.RayClass.rayAbelianDegree m₂
      (genericRayEquivOfInertia c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar α eX hboundary hinertia g) =
        FunctionField.RayClass.rayAbelianDegree m₁ g := by
  intro firstClosureAlgebra firstClosureTower secondClosureAlgebra secondClosureTower hdegree g
  apply (FunctionField.RayClass.rayAbelianDegree_map_of_scaled_marking
    k₁ F₁ m₁ m₂
    (genericRayEquivOfInertia c₁ j₁ p₁ hp₁
      c₂ j₂ p₂ hp₂ hchar α eX hboundary hinertia).toMulEquiv ?_).2 g
  intro x
  obtain ⟨a, rfl⟩ := genericBoundaryRayAbelianHom_surjective c₁ j₁ p₁ hp₁ x
  let mark₂ :
      (localAbsoluteAbelianProfinite F₂ ⧸
        FunctionField.RayClass.artinRaySubgroup m₂) → ClassFormation.ZHatMul :=
    fun y => Multiplicative.ofAdd
      (Module.finrank k₂ (algebraicClosure k₂ F₂) •
        (FunctionField.RayClass.rayAbelianDegree m₂ y).toAdd)
  have hsquare := genericRayEquivOfInertia_abelian
    c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar α eX hboundary hinertia a
  have hfirst := genericBoundaryRayAbelianHom_scaled_degree c₁ j₁ p₁ hp₁ a
  have hsecond := genericBoundaryRayAbelianHom_scaled_degree c₂ j₂ p₂ hp₂ (α a)
  exact hfirst.symm.trans ((hdegree a).symm.trans
    (hsecond.trans (congrArg mark₂ hsquare).symm))

end Arithmetic

end TwoGenericSources

end EtaleFundamentalGroups.Tame
