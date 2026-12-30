/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import StacksFrontier.FieldTheory.CommonExtensionTensor

/-! # Comparing field-valued points after field extension -/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- Universal injectivity can be checked on points over algebraically closed fields. -/
theorem UniversallyInjective.of_forall_isAlgClosed_points_eq
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (x y : Spec (CommRingCat.of K) ⟶ X),
      x ≫ f = y ≫ f → x = y) :
    UniversallyInjective f := by
  apply ((tfae_universallyInjective f).out 1 2).mpr
  intro K _ x y hxy
  change x ≫ f = y ≫ f at hxy
  let i := Spec.algebraMap K (AlgebraicClosure K)
  have : Epi i := Flat.epi_of_flat_of_surjective (Spec.algebraMap K (AlgebraicClosure K))
  apply (cancel_epi i).mp
  exact h (AlgebraicClosure K) (i ≫ x) (i ≫ y) (by rw [Category.assoc, Category.assoc, hxy])

namespace Scheme

private theorem exists_residueField_factor_of_range_subset_singleton
    {T : Scheme.{u}} (x : T) {K : Type u} [Field K] (s : Spec (CommRingCat.of K) ⟶ T)
    (hs : Set.range ⇑s ⊆ {x}) :
    ∃ i : T.residueField x ⟶ CommRingCat.of K, Spec.map i ≫ T.fromSpecResidueField x = s := by
  obtain ⟨⟨y, i⟩, hi⟩ := (T.SpecToEquivOfField K).symm.surjective s
  change Spec.map i ≫ T.fromSpecResidueField y = s at hi
  have hy : s (IsLocalRing.closedPoint K) = x :=
    Set.mem_singleton_iff.mp (hs ⟨IsLocalRing.closedPoint K, rfl⟩)
  erw [← hi, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at hy
  subst x
  exact ⟨i, hi⟩

/-- Two field-valued points with a common center agree after extension to a common
algebraically closed field. The extensions agree on the residue field at that center. -/
theorem exists_isAlgClosed_factor_residueField_of_range_subset_singleton
    {T : Scheme.{u}} (x : T)
    {k₁ : Type u} [Field k₁] (s₁ : Spec (CommRingCat.of k₁) ⟶ T) (hs₁ : Set.range ⇑s₁ ⊆ {x})
    {k₂ : Type u} [Field k₂] (s₂ : Spec (CommRingCat.of k₂) ⟶ T) (hs₂ : Set.range ⇑s₂ ⊆ {x}) :
    ∃ (ι₁ : T.residueField x ⟶ CommRingCat.of k₁) (ι₂ : T.residueField x ⟶ CommRingCat.of k₂)
      (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k₁ Ω) (_ : Algebra k₂ Ω),
      Spec.map ι₁ ≫ T.fromSpecResidueField x = s₁ ∧
      Spec.map ι₂ ≫ T.fromSpecResidueField x = s₂ ∧
      ι₁ ≫ CommRingCat.ofHom (algebraMap k₁ Ω) = ι₂ ≫ CommRingCat.ofHom (algebraMap k₂ Ω) ∧
      Spec.map (CommRingCat.ofHom (algebraMap k₁ Ω)) ≫ s₁ =
        Spec.map (CommRingCat.ofHom (algebraMap k₂ Ω)) ≫ s₂ := by
  obtain ⟨ι₁, hι₁⟩ := exists_residueField_factor_of_range_subset_singleton x s₁ hs₁
  obtain ⟨ι₂, hι₂⟩ := exists_residueField_factor_of_range_subset_singleton x s₂ hs₂
  let : Algebra (T.residueField x) k₁ := ι₁.hom.toAlgebra
  let : Algebra (T.residueField x) k₂ := ι₂.hom.toAlgebra
  obtain ⟨L, _, _, _, _, _, _⟩ := exists_field_isScalarTower_isScalarTower (T.residueField x) k₁ k₂
  let Ω := AlgebraicClosure L
  let f₁ : k₁ →+* Ω := (algebraMap L Ω).comp (algebraMap k₁ L)
  let f₂ : k₂ →+* Ω := (algebraMap L Ω).comp (algebraMap k₂ L)
  have hcomp : ι₁ ≫ CommRingCat.ofHom f₁ = ι₂ ≫ CommRingCat.ofHom f₂ := by
    ext a
    change algebraMap L Ω (algebraMap k₁ L (algebraMap (T.residueField x) k₁ a)) =
      algebraMap L Ω (algebraMap k₂ L (algebraMap (T.residueField x) k₂ a))
    rw [← IsScalarTower.algebraMap_apply (T.residueField x) k₁ L,
      ← IsScalarTower.algebraMap_apply (T.residueField x) k₂ L]
  refine ⟨ι₁, ι₂, Ω, inferInstance, inferInstance, f₁.toAlgebra, f₂.toAlgebra, hι₁, hι₂, hcomp, ?_⟩
  change Spec.map (CommRingCat.ofHom f₁) ≫ s₁ = Spec.map (CommRingCat.ofHom f₂) ≫ s₂
  rw [← hι₁, ← hι₂, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, hcomp]

end Scheme

end AlgebraicGeometry
