/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.Unramified.Finite

/-!
# Finite étaleness from geometric tangent spaces

At an algebraically closed point of an affine scheme over a field, the geometric tangent
space is the fiber of reduction on dual-number valued points. For an affine scheme of
finite type, subsingleton fibers imply finite étaleness over the field.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Algebra

variable {K : Type u} {A : Type v} {L : Type w}
variable [Field K] [CommRing A] [Field L] [Algebra K A] [Algebra K L]

/-- The dual-number lift associated to a derivation with values at an algebra point. -/
private def derivationPointLift [Algebra A L] [IsScalarTower K A L]
    (d : Derivation K A L) : A →ₐ[K] DualNumber L where
  toFun a := (algebraMap A L a, d a)
  map_one' := TrivSqZeroExt.ext (map_one _) d.map_one_eq_zero
  map_mul' a b := by
    refine TrivSqZeroExt.ext (map_mul _ _ _) ?_
    change d (a * b) = algebraMap A L a * d b + d a * algebraMap A L b
    rw [d.leibniz, Algebra.smul_def, Algebra.smul_def, mul_comm (algebraMap A L b) (d a)]
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero d)
  map_add' a b := TrivSqZeroExt.ext (map_add _ _ _) (map_add d _ _)
  commutes' k := by
    rw [TrivSqZeroExt.algebraMap_eq_inl']
    exact TrivSqZeroExt.ext ((IsScalarTower.algebraMap_apply K A L k).symm)
      (d.map_algebraMap k)

private theorem subsingleton_derivation_of_subsingleton_lifts
    [Algebra A L] [IsScalarTower K A L]
    (h : Subsingleton {f : A →ₐ[K] DualNumber L //
      (TrivSqZeroExt.fstHom K L L).comp f = IsScalarTower.toAlgHom K A L}) :
    Subsingleton (Derivation K A L) := by
  let lift (d : Derivation K A L) : {f : A →ₐ[K] DualNumber L //
      (TrivSqZeroExt.fstHom K L L).comp f = IsScalarTower.toAlgHom K A L} :=
    ⟨derivationPointLift d, AlgHom.ext fun _ => rfl⟩
  refine ⟨fun d e => Derivation.ext fun a => ?_⟩
  have hl : lift d = lift e := h.elim _ _
  exact congrArg (fun f => TrivSqZeroExt.snd (f.val a)) hl

private theorem subsingleton_geometricKaehlerFiber
    [Algebra A L] [IsScalarTower K A L]
    (h : Subsingleton (Derivation K A L)) : Subsingleton (L ⊗[A] Ω[A⁄K]) := by
  have : Subsingleton (Ω[A⁄K] →ₗ[A] L) :=
    (KaehlerDifferential.linearMapEquivDerivation K A).injective.subsingleton
  have hd : Subsingleton (Module.Dual L (L ⊗[A] Ω[A⁄K])) :=
    (LinearMap.liftBaseChangeEquiv L).surjective.subsingleton
  exact (Module.subsingleton_dual_iff L).mp hd

/-- Subsingleton geometric tangent spaces at the points over one algebraically closed
extension imply formal unramifiedness of a finite-type algebra over a field. -/
theorem formallyUnramified_of_subsingleton_geometricPointLifts
    [Algebra.FiniteType K A] [IsAlgClosed L]
    (h : ∀ x : A →ₐ[K] L, Subsingleton {f : A →ₐ[K] DualNumber L //
      (TrivSqZeroExt.fstHom K L L).comp f = x}) :
    Algebra.FormallyUnramified K A := by
  constructor
  apply (Module.support_eq_empty_iff (R := A)).mp
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  let q : PrimeSpectrum A := ⟨m, hm.isPrime⟩
  have hq := Module.mem_support_mono (q := q) hpm hp
  have hnon : Nontrivial (m.ResidueField ⊗[A] Ω[A⁄K]) :=
    (Module.mem_support_iff_nontrivial_residueField_tensorProduct q).mp hq
  have : Algebra.FiniteType K m.ResidueField := Algebra.FiniteType.of_surjective
    (IsScalarTower.toAlgHom K A m.ResidueField) m.algebraMap_residueField_surjective
  have : Module.Finite K m.ResidueField :=
    finite_of_finite_type_of_isJacobsonRing K m.ResidueField
  let i : m.ResidueField →ₐ[K] L := IsAlgClosed.lift
  let x : A →ₐ[K] L := i.comp (IsScalarTower.toAlgHom K A m.ResidueField)
  let : Algebra m.ResidueField L := i.toRingHom.toAlgebra
  let : Algebra A L := x.toRingHom.toAlgebra
  have : IsScalarTower A m.ResidueField L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower K A L := IsScalarTower.of_algebraMap_eq' x.comp_algebraMap.symm
  have hx : IsScalarTower.toAlgHom K A L = x := AlgHom.ext fun _ => rfl
  have hxLift : Subsingleton {f : A →ₐ[K] DualNumber L //
      (TrivSqZeroExt.fstHom K L L).comp f = IsScalarTower.toAlgHom K A L} := by
    rw [hx]
    exact h x
  have hl := subsingleton_derivation_of_subsingleton_lifts hxLift
  have : Subsingleton (L ⊗[A] Ω[A⁄K]) := subsingleton_geometricKaehlerFiber hl
  let cancel := TensorProduct.AlgebraTensorModule.cancelBaseChange A m.ResidueField L L Ω[A⁄K]
  have ht : Subsingleton (L ⊗[m.ResidueField] (m.ResidueField ⊗[A] Ω[A⁄K])) :=
    cancel.injective.subsingleton
  have hm' : Subsingleton (m.ResidueField ⊗[A] Ω[A⁄K]) :=
    (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right m.ResidueField L).mp ht
  exact not_nontrivial_iff_subsingleton.mpr hm' hnon

/-- A finite-type algebra over a field is finite étale if each geometric point over
an algebraically closed extension has at most one lift to the dual numbers. -/
theorem finite_etale_of_subsingleton_geometricPointLifts
    [Algebra.FiniteType K A] [IsAlgClosed L]
    (h : ∀ x : A →ₐ[K] L, Subsingleton {f : A →ₐ[K] DualNumber L //
      (TrivSqZeroExt.fstHom K L L).comp f = x}) :
    Module.Finite K A ∧ Algebra.Etale K A := by
  have : Algebra.FormallyUnramified K A :=
    formallyUnramified_of_subsingleton_geometricPointLifts h
  have : Algebra.FinitePresentation K A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨Algebra.FormallyUnramified.finite_of_free K A,
    Algebra.Etale.of_formallyUnramified_of_flat⟩

end Algebra

namespace AlgebraicGeometry

open CategoryTheory

variable {K A L : Type u} [Field K] [CommRing A] [Field L]
variable [Algebra K A] [Algebra K L]

private theorem spec_map_algHom_over {B : Type u} [CommRing B] [Algebra K B]
    (f : A →ₐ[K] B) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.algebraMap K A =
      Spec.algebraMap K B := by
  rw [← Spec.map_comp]
  exact congrArg (fun r : K →+* B => Spec.map (CommRingCat.ofHom r)) f.comp_algebraMap

/-- A finite-type affine scheme over a field is finite étale if its geometric tangent
spaces over an algebraically closed extension are subsingletons. The tangent spaces here
are the lifts in schemes over the base field from a point to its dual numbers. -/
theorem spec_finite_etale_of_subsingleton_geometricPointLifts
    [Algebra.FiniteType K A] [IsAlgClosed L]
    (h : ∀ x : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of A),
      x ≫ Spec.algebraMap K A = Spec.algebraMap K L →
      Subsingleton {f : Spec (CommRingCat.of (DualNumber L)) ⟶ Spec (CommRingCat.of A) //
        f ≫ Spec.algebraMap K A = Spec.algebraMap K (DualNumber L) ∧
        Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K L L).toRingHom) ≫ f = x}) :
    IsFinite (Spec.algebraMap K A) ∧ Etale (Spec.algebraMap K A) := by
  have ht (x : A →ₐ[K] L) : Subsingleton {f : A →ₐ[K] DualNumber L //
      (TrivSqZeroExt.fstHom K L L).comp f = x} := by
    let y := Spec.map (CommRingCat.ofHom x.toRingHom)
    let d := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K L L).toRingHom)
    have hy := h y (spec_map_algHom_over x)
    let lift (f : {f : A →ₐ[K] DualNumber L // (TrivSqZeroExt.fstHom K L L).comp f = x}) :
        {f : Spec (CommRingCat.of (DualNumber L)) ⟶ Spec (CommRingCat.of A) //
          f ≫ Spec.algebraMap K A = Spec.algebraMap K (DualNumber L) ∧ d ≫ f = y} :=
      ⟨Spec.map (CommRingCat.ofHom f.val.toRingHom), spec_map_algHom_over f.val, by
        dsimp only [d, y]
        rw [← Spec.map_comp]
        exact congrArg (fun r : A →ₐ[K] L => Spec.map (CommRingCat.ofHom r.toRingHom))
          f.property⟩
    refine ⟨fun f g => Subtype.ext (AlgHom.toRingHom_injective ?_)⟩
    exact congrArg CommRingCat.Hom.hom
      (Spec.map_injective (congrArg Subtype.val (hy.elim (lift f) (lift g))))
  obtain ⟨hf, he⟩ := Algebra.finite_etale_of_subsingleton_geometricPointLifts ht
  exact ⟨(IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hf),
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr he)⟩

end AlgebraicGeometry
