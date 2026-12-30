/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomFiniteFinrankSubschemeIotaKerPow
import Mathlib.RingTheory.LocalRing.Module

/-! # The affine equation of an infinitesimal section -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

universe u

namespace AlgebraicGeometry.SmoothProperCurve

private theorem free_from_chart {R A : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing A] [Algebra R A]
    {Z : Scheme.{u}} (q : Z ⟶ Spec (.of R)) [IsFinite q] [Flat q]
    (j : Spec (.of A) ⟶ Z) [IsIso j]
    (hj : j ≫ q = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    Module.Free R A ∧ Module.finrank R A = q.finrank (IsLocalRing.closedPoint R) := by
  have hf : IsFinite (j ≫ q) := inferInstance
  have ht : Flat (j ≫ q) := inferInstance
  rw [hj, IsFinite.SpecMap_iff] at hf
  rw [hj, Flat.SpecMap_iff] at ht
  have : Module.Finite R A := RingHom.finite_algebraMap.mp hf
  have : Module.Flat R A := RingHom.flat_algebraMap_iff.mp ht
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R A))) := (IsFinite.SpecMap_iff _).mpr hf
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R A))) := Flat.SpecMap_iff.mpr ht
  have : Module.Free R A := Module.free_of_flat_of_isLocalRing
  refine ⟨inferInstance, ?_⟩
  rw [← Scheme.Hom.finrank_comp_left_of_isIso j q, hj, Scheme.Hom.finrank_SpecMap_algebraMap,
    Module.rankAtStalk_eq_finrank_of_free]
  rfl

theorem free_and_finrank_quotient_span_of_generates_ker_pow
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (m : ℕ) (hm : 1 ≤ m)
    (V : C.Opens) (hV : IsAffineOpen V) (hεV : ∀ x ∈ Set.range ε.val.base, x ∈ V) (g : Γ(C, V))
    (hg : ∀ W : C.affineOpens, ∀ hW : (W : C.Opens) ≤ V,
      (ε.val.ker ^ m).ideal W = Ideal.span {(C.presheaf.map (homOfLE hW).op).hom g}) :
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom c V
    Module.Free R (Γ(C, V) ⧸ Ideal.span {g}) ∧ Module.finrank R (Γ(C, V) ⧸ Ideal.span {g}) = m := by
  intro A
  let W : C.affineOpens := ⟨V, hV⟩
  let I := ε.val.ker ^ m
  have equation : I.ideal W = Ideal.span {g} := by
    have h := hg W le_rfl
    change I.ideal W = Ideal.span {(C.presheaf.map (𝟙 (Opposite.op V))).hom g} at h
    rw [CategoryTheory.Functor.map_id] at h
    exact h
  have cover : (I.support : Set C) ⊆ V := by
    have : IsClosedImmersion (ε.val ≫ c) := by rw [ε.property]; infer_instance
    have : IsClosedImmersion ε.val := IsClosedImmersion.of_comp ε.val c
    unfold I
    rw [Scheme.IdealSheafData.support_pow _ m (by omega), Scheme.Hom.support_ker,
      ε.val.isClosedEmbedding.isClosed_range.closure_eq]
    exact fun x hx => hεV x hx
  let j := I.subschemeCover.f W
  have opj : IsOpenImmersion j := I.subschemeCover.map_prop W
  have isoJ : IsIso j := by
    refine (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, ⟨fun z => ?_⟩⟩
    change z ∈ j.opensRange
    unfold j
    rw [I.opensRange_subschemeCover_map]
    exact cover z.property
  obtain ⟨fin, rank, flat, _⟩ :=
    Scheme.Hom.isFinite_and_finrank_subschemeIota_ker_pow_of_comp_eq_id ε.val ε.property m
  let B := Γ(C, V) ⧸ I.ideal W
  have hj : j ≫ I.subschemeι ≫ c = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    unfold j
    erw [← Category.assoc, I.subschemeCover_map_subschemeι, I.glueDataObjι_ι, Category.assoc,
      ← Scheme.TwoAffineOpenCover.specMap_algebraMap_eq_fromSpec_comp c hV, ← Spec.map_comp]
    rfl
  rw [← equation]
  exact (@free_from_chart R B _ _ _ _ _ _ (I.subschemeι ≫ c) fin flat j isoJ hj).imp_right
    (fun h => h.trans (rank _))

end AlgebraicGeometry.SmoothProperCurve
