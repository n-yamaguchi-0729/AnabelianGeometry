/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions

/-!
# Finiteness and coordinates along a field embedding
-/

@[expose] public section

namespace AlgebraicCurve

open IntermediateField

private theorem finiteAlong_of_algebraic_range {k A B : Type*}
    [Field k] [Field A] [Field B] [Algebra k A] [Algebra k B]
    [Algebra.EssFiniteType k B] (f : A →ₐ[k] B)
    (h : Algebra.IsAlgebraic f.fieldRange B) : FiniteAlong k f := by
  have : Algebra.EssFiniteType f.fieldRange B := Algebra.EssFiniteType.of_comp k f.fieldRange B
  have inc : (algebraMap f.fieldRange B).Finite :=
    RingHom.finite_algebraMap.mpr Algebra.finite_of_essFiniteType_of_isAlgebraic
  change f.toRingHom.Finite
  exact inc.comp f.equivFieldRange.toRingEquiv.finite

theorem finiteAlong_of_isIntegral
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [Algebra.EssFiniteType K F']
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) :
    FiniteAlong K φ := by
  apply finiteAlong_of_algebraic_range
  constructor
  intro z
  let : Algebra F F' := algebraAlong φ
  have integral : IsIntegral F z := hφ z
  have hrange : IsIntegral φ.fieldRange z :=
    IsIntegral.map_of_comp_eq φ.equivFieldRange.toRingEquiv.toRingHom (RingHom.id F')
      (by ext x; rfl) integral
  exact hrange.isAlgebraic

/-- A single transcendental element in the image suffices for finiteness when the target
is a function field. -/
theorem finiteAlong_of_transcendental_coordinate {k A B : Type*}
    [Field k] [Field A] [Field B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) {a : A} (ha : Transcendental k (f a))
    (h : FiniteDimensional k⟮f a⟯ B) : FiniteAlong k f := by
  have : Algebra.EssFiniteType k B := essFiniteType_of_transcendental_of_finiteDimensional ha h
  have le : k⟮f a⟯ ≤ f.fieldRange := adjoin_simple_le_iff.mpr ⟨a, rfl⟩
  exact finiteAlong_of_algebraic_range f
    ⟨fun z => (IsIntegral.of_finite k⟮f a⟯ z).isAlgebraic.tower_top_of_subalgebra_le le⟩

/-- Every map from a field with a transcendental element to a function field is finite. -/
theorem finiteAlong_of_functionField {k A B : Type*}
    [Field k] [Field A] [Field B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) {a : A} (ha : Transcendental k a)
    (hB : ∃ t : B, Transcendental k t ∧ FiniteDimensional k⟮t⟯ B) : FiniteAlong k f := by
  have ht : Transcendental k (f a) := fun h => ha ((isAlgebraic_algHom_iff f f.injective).mp h)
  exact finiteAlong_of_transcendental_coordinate f ht
    (finiteDimensional_adjoin_of_transcendental_of_exists hB ht)

/-- Finiteness survives changing the base from the original coordinate field to its image. -/
theorem fg_of_finiteAlong {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] (φ : F →ₐ[K] F') (hfin : FiniteAlong K φ) {x : F}
    (hx : Transcendental K x)
    (hfinx : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F) :
    Transcendental K (φ x) ∧
      FiniteDimensional (IntermediateField.adjoin K ({φ x} : Set F')) F' := by
  refine ⟨fun h => hx ((isAlgebraic_algHom_iff φ φ.injective).mp h), ?_⟩
  let A := K⟮x⟯
  let B := K⟮φ x⟯
  have lands : A ≤ B.comap φ := adjoin_simple_le_iff.mpr (mem_adjoin_simple_self K (φ x))
  let u := (φ.comp A.val).codRestrict B.toSubalgebra (fun z => lands z.property)
  have comp : ((algebraMap B F').comp u.toRingHom).Finite :=
    (show φ.toRingHom.Finite from hfin).comp (RingHom.finite_algebraMap.mpr hfinx)
  exact RingHom.finite_algebraMap.mp (RingHom.Finite.of_comp_finite comp)

end AlgebraicCurve
