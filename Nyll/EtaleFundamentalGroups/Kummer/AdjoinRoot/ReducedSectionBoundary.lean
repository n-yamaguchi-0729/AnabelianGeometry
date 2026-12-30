/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.OpenImmersionQuotient
public import Nyll.SchemeTheory.FiniteEtale.Geometry
public import StacksFrontier.RingTheory.Smooth.Reduced
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! # The reduced boundary on a finite étale cover of a root chart -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace EtaleFundamentalGroups.Kummer

universe u

/-- The literal preimage of a closed section under a finite étale map is
finite étale over the original base, through the inherited coefficient map. -/
theorem finiteEtale_quotient_over_section
    {B D E : Type u} [CommRing B] [CommRing D] [CommRing E]
    [Algebra B D] [Algebra D E] [Algebra B E] [IsScalarTower B D E]
    [Algebra.Etale D E] [Module.Finite D E] (I : Ideal D) (e : (D ⧸ I) ≃ₐ[B] B) :
    Algebra.Etale B (E ⧸ I.map (algebraMap D E)) ∧
      Module.Finite B (E ⧸ I.map (algebraMap D E)) := by
  let f := algebraMap D E
  let J := I.map f
  let q : (D ⧸ I) →+* (E ⧸ J) := Ideal.quotientMap J f Ideal.le_comap_map
  have hf : IsFiniteEtale (Spec.map (CommRingCat.ofHom f)) :=
    IsFiniteEtale.SpecMap_iff.mpr (RingHom.finiteEtale_algebraMap_iff.mpr ⟨inferInstance,
      inferInstance⟩)
  have hq : q.FiniteEtale := (IsFiniteEtale.SpecMap_iff (f := CommRingCat.ofHom q)).mp
    (MorphismProperty.of_isPullback (P := @IsFiniteEtale)
      (Stacks.Flatness.isPullback_SpecMap_quotient (CommRingCat.ofHom f) I) hf)
  have hcomp : q.comp e.symm.toRingHom = algebraMap B (E ⧸ J) := by
    ext b
    change q (e.symm b) = _
    have hb : e.symm b = algebraMap B (D ⧸ I) b := e.symm.commutes b
    rw [hb, Ideal.quotientMap_algebraMap, ← IsScalarTower.algebraMap_apply B D E]
    rfl
  apply RingHom.finiteEtale_algebraMap_iff.mp
  change (algebraMap B (E ⧸ J)).FiniteEtale
  rw [← hcomp]
  exact RingHom.FiniteEtale.respectsIso.2 q e.symm.toRingEquiv hq

/-- When a boundary parameter pulls back to a positive power of the root,
the reduced inverse image is exactly the pulled-back root divisor. In
particular this reduced boundary is finite étale over the original base. -/
theorem finiteEtale_reduced_kummer_boundary
    {B D E : Type u} [CommRing B] [IsDomain B] [CommRing D] [CommRing E]
    [Algebra B D] [Algebra D E] [Algebra B E] [IsScalarTower B D E]
    [Algebra.Etale D E] [Module.Finite D E] (z : D) (e : (D ⧸ Ideal.span {z}) ≃ₐ[B] B)
    (n : ℕ) (hn : 0 < n) :
    Algebra.Etale B (E ⧸ (Ideal.span {(algebraMap D E z) ^ n}).radical) ∧
      Module.Finite B (E ⧸ (Ideal.span {(algebraMap D E z) ^ n}).radical) := by
  let J : Ideal E := Ideal.span {algebraMap D E z}
  have hmap : (Ideal.span {z}).map (algebraMap D E) = J := by
    rw [Ideal.map_span, Set.image_singleton]
  have hfinite : Algebra.Etale B (E ⧸ J) ∧ Module.Finite B (E ⧸ J) :=
    hmap ▸ finiteEtale_quotient_over_section (Ideal.span {z}) e
  let : Algebra.Etale B (E ⧸ J) := hfinite.1
  have hred : IsReduced (E ⧸ J) := Algebra.isReduced_of_smooth B _
  have hrad : J.IsRadical := (Ideal.isRadical_iff_quotient_reduced J).mpr hred
  have hJrad : (Ideal.span {(algebraMap D E z) ^ n}).radical = J := by
    rw [← Ideal.span_singleton_pow]
    change (J ^ n).radical = J
    exact (Ideal.radical_pow J hn.ne').trans hrad.radical
  exact hJrad.symm ▸ hfinite

end EtaleFundamentalGroups.Kummer
