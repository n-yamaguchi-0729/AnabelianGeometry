/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Sheaves.IdealSheafComap
public import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.IsTensorProduct
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier

public import Nyll.AlgebraicCurves.Geometry.Projective.ModulesProjectiveSections
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
import StacksFrontier.AlgebraicGeometry.InvertibleFaithfullyFlatDescent.Basic
import StacksFrontier.RingTheory.Ideal.LocallyPrincipalInvertible

/-! # Descent of Cartier equations by invertibility of the ideal on affine charts -/

@[expose] public section

universe u

open CategoryTheory TensorProduct

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

/-- The image of the extended submodule under the right unitor is the extended ideal. -/
private theorem invertible_of_flat_image {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] (J : Ideal R)
    (line : Module.Invertible S (J.map (algebraMap R S))) : Module.Invertible R J := by
  let e := AlgebraTensorModule.rid R S S
  have image : Submodule.map e.toLinearMap (Submodule.baseChange S J) =
      J.map (algebraMap R S) := by
    rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.map_coe,
      Set.image_image]
    change Submodule.span S ((fun x : R => e (1 ⊗ₜ[R] x)) '' (J : Set R)) =
      Submodule.span S ((algebraMap R S) '' (J : Set R))
    simp only [e, AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one]
  let E := (Submodule.toBaseChange.toLinearEquiv S J).trans
    ((Submodule.equivMapOfInjective e.toLinearMap e.injective (Submodule.baseChange S J)).trans
      (LinearEquiv.ofEq _ _ image))
  have : Module.Invertible S (S ⊗[R] J) := Module.Invertible.congr E.symm
  exact Module.Invertible.of_invertible_tensorProduct S

theorem invertible_ideal_sections {J : X.IdealSheafData} (h : J.IsInvertible)
    (U : X.affineOpens) : Module.Invertible Γ(X, U) (J.ideal U) := by
  let f : Γ(J.module, U) →ₗ[Γ(X, U)] Γ(X, U) :=
    { toFun := J.moduleι.app U
      map_add' := map_add _
      map_smul' := fun r m => Modules.Hom.app_smul J.moduleι (U := U.val) r m }
  have : Module.Invertible Γ(X, U) Γ(J.module, U) :=
    Modules.invertible_affine_sections h.isInvertible_module U
  obtain ⟨image, inj⟩ := J.range_moduleIota_app_and_injective U
  have eq : LinearMap.range f = J.ideal U := SetLike.coe_injective image
  exact Module.Invertible.congr ((LinearEquiv.ofInjective f inj).trans (LinearEquiv.ofEq _ _ eq))

theorem IsInvertible.generator_regular {I : X.IdealSheafData} (h : I.IsInvertible)
    (U : X.affineOpens) (a : Γ(X, U)) (eq : I.ideal U = Ideal.span {a}) :
    a ∈ nonZeroDivisors Γ(X, U) := by
  have : Module.Invertible Γ(X, U) (I.ideal U) :=
    Scheme.IdealSheafData.invertible_ideal_sections h U
  apply mem_nonZeroDivisors_iff_right.mpr
  intro b zero
  apply FaithfulSMul.eq_of_smul_eq_smul (α := ↥(I.ideal U))
  rintro ⟨c, hc⟩
  rw [eq, Ideal.mem_span_singleton] at hc
  obtain ⟨d, rfl⟩ := hc
  apply Subtype.ext
  change b * (a * d) = 0 * (a * d)
  rw [← mul_assoc, zero,
    zero_mul, zero_mul]

private theorem equation_at {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) (s : R) [IsLocalization.Away s S]
    (h : ∃ t ∈ nonZeroDivisors (Localization.Away s),
      I.map (algebraMap R (Localization.Away s)) = Ideal.span {t}) :
    ∃ t ∈ nonZeroDivisors S, I.map (algebraMap R S) = Ideal.span {t} := by
  let e := IsLocalization.algEquiv (.powers s) (Localization.Away s) S
  obtain ⟨t, ht, eq⟩ := h
  refine ⟨e t, MulEquivClass.map_nonZeroDivisors e ▸ Submonoid.mem_map_of_mem _ ht, ?_⟩
  have comp : (e : Localization.Away s →+* S).comp
      (algebraMap R (Localization.Away s)) = algebraMap R S := RingHom.ext (e.commutes)
  rw [← comp, ← Ideal.map_map, eq, Ideal.map_span, Set.image_singleton]
  rfl

private theorem chart_line (π : Y ⟶ X) [IsAffineHom π] [Flat π] [Surjective π]
    (I : X.IdealSheafData) (h : (I.comap π).IsInvertible) (U : X.affineOpens) :
    Module.Invertible Γ(X, U) (I.ideal U) := by
  let V : Y.affineOpens := ⟨π ⁻¹ᵁ U, U.property.preimage π⟩
  let : Algebra Γ(X, U) Γ(Y, V) := (π.appLE U V le_rfl).hom.toAlgebra
  have : Module.Flat Γ(X, U) Γ(Y, V) := Flat.flat_appLE π U.property V.property le_rfl
  have : Module.FaithfullyFlat Γ(X, U) Γ(Y, V) := by
    apply Module.FaithfullyFlat.of_comap_surjective
    intro p
    obtain ⟨y, eq⟩ := π.surjective (U.property.fromSpec p)
    have mem : y ∈ V.val := by
      change π y ∈ U.val
      rw [eq, ← SetLike.mem_coe, ← U.property.range_fromSpec]
      exact Set.mem_range_self p
    have := IsAffineOpen.isOpenImmersion_fromSpec U.property
    refine ⟨V.property.primeIdealOf ⟨y, mem⟩, U.property.fromSpec.isOpenEmbedding.injective ?_⟩
    have coeff : algebraMap Γ(X, U) Γ(Y, V) = (π.appLE U V le_rfl).hom := rfl
    erw [coeff, IsAffineOpen.comap_primeIdealOf_appLE U.val U.property V.val V.property le_rfl mem,
      IsAffineOpen.fromSpec_primeIdealOf]
    exact eq
  apply invertible_of_flat_image (S := Γ(Y, V))
  have im := invertible_ideal_sections h V
  have eq : (I.comap π).ideal V = (I.ideal U).map (algebraMap Γ(X, U) Γ(Y, V)) := by
    rw [Stacks.IdealSheaf.ideal_comap_of_isAffineHom I π U, Scheme.Hom.app_eq_appLE]
    rfl
  rwa [eq] at im

theorem isInvertible_of_isInvertible_comap (π : Y ⟶ X) [IsFinite π] [Flat π] [Surjective π]
    (I : X.IdealSheafData) (h : (I.comap π).IsInvertible) : I.IsInvertible := by
  intro x
  obtain ⟨W, aff, hx, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  let U : X.affineOpens := ⟨W, aff⟩
  let p := aff.primeIdealOf ⟨x, hx⟩
  obtain ⟨m, hm, sub⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  obtain ⟨s, outside, localEq⟩ := (Ideal.invertible_iff_forall_isMaximal_map_eq_span_singleton
    (I.ideal U)).mp (chart_line π I h U) m hm
  have inside : aff.fromSpec p ∈ X.basicOpen s := by
    change p ∈ aff.fromSpec ⁻¹ᵁ X.basicOpen s
    rw [aff.fromSpec_preimage_basicOpen]
    exact (PrimeSpectrum.mem_basicOpen s p).mpr fun hs => outside (sub hs)
  have eq : aff.fromSpec p = x := aff.fromSpec_primeIdealOf ⟨x, hx⟩
  refine ⟨U, s, eq ▸ inside, ?_⟩
  have := aff.isLocalization_basicOpen s
  obtain ⟨t, ht, gen⟩ := equation_at (S := Γ(X, X.basicOpen s)) (I.ideal U) s localEq
  exact ⟨t, ht, (I.map_ideal_basicOpen U s).symm.trans gen⟩

end AlgebraicGeometry.Scheme.IdealSheafData
