/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap

public import Mathlib.Util.WithWeakNamespace
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FaithfullyFlatSections
import StacksFrontier.AlgebraicGeometry.Perfect.SupportClosedSubset.EquationsBaseChange

public import StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafComapMul

/-! # Pullback and reflection of inclusions of ideal sheaves

For a flat surjection, inclusion after pullback implies inclusion before
pullback. Test sections on the closed subscheme defined by the larger
ideal, using injectivity after changing the base to this subscheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

theorem comap_le_comap_iff_of_flat_surjective {X Y : Scheme.{u}} (π : Y ⟶ X)
    [Flat π] [Surjective π] (I J : X.IdealSheafData) :
    I.comap π ≤ J.comap π ↔ I ≤ J := by
  refine ⟨fun h => ?_, fun h => comap_mono π h⟩
  have inc : I ≤ (pullback.snd π J.subschemeι ≫ J.subschemeι).ker := by
    rw [← pullback.condition, Hom.ker_comp]
    exact le_map_iff_comap_le.mpr h
  refine le_def.mpr fun U x hx => ?_
  have zero := RingHom.mem_ker.mp
    ((pullback.snd π J.subschemeι ≫ J.subschemeι).ideal_ker_le U (le_def.mp inc U hx))
  erw [Hom.comp_app, CommRingCat.hom_comp, RingHom.comp_apply] at zero
  have inj := (pullback.snd π J.subschemeι).app_injective_of_flat_of_surjective
    (J.subschemeι ⁻¹ᵁ U.val)
  have mem : x ∈ J.subschemeι.ker.ideal U := by
    rw [Hom.ker_apply, RingHom.mem_ker]
    exact inj (zero.trans (map_zero _).symm)
  rwa [ker_subschemeι] at mem

/-- Pullback along a flat surjection is injective on ideal sheaves. -/
theorem comap_injective_of_flat_surjective
    {X Y : Scheme.{u}} (π : Y ⟶ X) [Flat π] [Surjective π] :
    Function.Injective fun I : X.IdealSheafData => I.comap π := by
  intro I J eq
  exact le_antisymm ((comap_le_comap_iff_of_flat_surjective π I J).mp eq.le)
    ((comap_le_comap_iff_of_flat_surjective π J I).mp eq.ge)

/-- An open immersion containing the support admits a section after
base change to the subscheme. Monicity makes the section an inverse. -/
theorem exists_iso_subscheme_comap_of_support_subset_range
    {X Y : Scheme.{u}} (I : X.IdealSheafData) (ψ : Y ⟶ X) [IsOpenImmersion ψ]
    (h : (I.support : Set X) ⊆ Set.range ψ) :
    ∃ e : (I.comap ψ).subscheme ≅ I.subscheme,
      e.hom ≫ I.subschemeι = (I.comap ψ).subschemeι ≫ ψ := by
  have range : Set.range I.subschemeι ⊆ Set.range ψ := I.range_subschemeι.le.trans h
  let a := IsOpenImmersion.lift ψ I.subschemeι range
  have fac : a ≫ ψ = 𝟙 I.subscheme ≫ I.subschemeι :=
    (IsOpenImmersion.lift_fac _ _ _).trans (Category.id_comp _).symm
  have : IsSplitEpi (pullback.snd ψ I.subschemeι) :=
    IsSplitEpi.mk' ⟨pullback.lift a (𝟙 _) fac, pullback.lift_snd _ _ _⟩
  have : IsIso (pullback.snd ψ I.subschemeι) := isIso_of_mono_of_isSplitEpi _
  let e := I.comapIso ψ
  refine ⟨e ≪≫ asIso (pullback.snd ψ I.subschemeι), ?_⟩
  exact (Category.assoc e.hom _ _).trans
    ((congrArg (e.hom ≫ ·) pullback.condition.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ψ) (I.comapIso_hom_fst ψ))))

end AlgebraicGeometry.Scheme.IdealSheafData
