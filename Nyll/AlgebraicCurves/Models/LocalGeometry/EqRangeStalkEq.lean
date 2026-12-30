/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Models.Construction.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Eq of range stalk eq

Points of an integral curve are identified by the images of their local rings in the function
field.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Models.Proofs.Eq_of_range_stalk_eq

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve

universe u

theorem _root_.AlgebraicCurve.eq_of_range_stalk_eq
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (x y : C)
    (h : (algebraMap (C.presheaf.stalk x) C.functionField).range =
      (algebraMap (C.presheaf.stalk y) C.functionField).range) :
    x = y := by
  have : C.IsSeparated := by
    constructor
    rw [show terminal.from C = c ≫ terminal.from _ from terminal.hom_ext _ _]
    infer_instance
  let ix := algebraMap (C.presheaf.stalk x) C.functionField
  let iy := algebraMap (C.presheaf.stalk y) C.functionField
  let R := ix.range
  let xMap : C.presheaf.stalk x →+* R := ix.rangeRestrict
  let yMap : C.presheaf.stalk y →+* R := iy.codRestrict R (fun a => by
    change iy a ∈ ix.range
    change ix.range = iy.range at h
    rw [h]
    exact iy.mem_range_self a)
  have hx : Function.Surjective xMap := ix.rangeRestrict_surjective
  have hy : Function.Surjective yMap := by
    intro a
    obtain ⟨b, hb⟩ : (a : C.functionField) ∈ iy.range := h ▸ a.property
    exact ⟨b, Subtype.ext hb⟩
  have : IsLocalRing R := IsLocalRing.of_surjective' xMap hx
  have : IsLocalHom xMap := IsLocalHom.of_surjective xMap hx
  have : IsLocalHom yMap := IsLocalHom.of_surjective yMap hy
  let ι := Spec.map (CommRingCat.ofHom R.subtype)
  let α := Spec.map (CommRingCat.ofHom xMap) ≫ C.fromSpecStalk x
  let β := Spec.map (CommRingCat.ofHom yMap) ≫ C.fromSpecStalk y
  have : IsDominant ι := by
    rw [isDominant_iff]
    change DenseRange (PrimeSpectrum.comap R.subtype)
    exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical R.subtype).mpr
      (le_trans ((RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective).le bot_le)
  have hxmap : CommRingCat.ofHom xMap ≫ CommRingCat.ofHom R.subtype =
      C.presheaf.stalkSpecializes (genericPoint_specializes x) := rfl
  have hymap : CommRingCat.ofHom yMap ≫ CommRingCat.ofHom R.subtype =
      C.presheaf.stalkSpecializes (genericPoint_specializes y) := rfl
  have hxcomp : ι ≫ α = C.fromSpecStalk (genericPoint C) := by
    change Spec.map (CommRingCat.ofHom R.subtype) ≫
      Spec.map (CommRingCat.ofHom xMap) ≫ C.fromSpecStalk x = _
    rw [← Spec.map_comp_assoc, hxmap, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have hycomp : ι ≫ β = C.fromSpecStalk (genericPoint C) := by
    change Spec.map (CommRingCat.ofHom R.subtype) ≫
      Spec.map (CommRingCat.ofHom yMap) ≫ C.fromSpecStalk y = _
    rw [← Spec.map_comp_assoc, hymap, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have heq : α = β := ext_of_isDominant ι (hxcomp.trans hycomp.symm)
  have hp := congrArg (fun g : Spec (.of R) ⟶ C => g (IsLocalRing.closedPoint R)) heq
  have hxclosed : Spec.map (CommRingCat.ofHom xMap) (IsLocalRing.closedPoint R) =
      IsLocalRing.closedPoint (C.presheaf.stalk x) :=
    IsLocalRing.comap_closedPoint xMap
  have hyclosed : Spec.map (CommRingCat.ofHom yMap) (IsLocalRing.closedPoint R) =
      IsLocalRing.closedPoint (C.presheaf.stalk y) :=
    IsLocalRing.comap_closedPoint yMap
  change C.fromSpecStalk x (Spec.map (CommRingCat.ofHom xMap) (IsLocalRing.closedPoint R)) =
    C.fromSpecStalk y (Spec.map (CommRingCat.ofHom yMap) (IsLocalRing.closedPoint R)) at hp
  rw [hxclosed, hyclosed, Scheme.fromSpecStalk_closedPoint, Scheme.fromSpecStalk_closedPoint] at hp
  exact hp
end AlgebraicCurves.Models.Proofs.Eq_of_range_stalk_eq
end ProofImplementation
