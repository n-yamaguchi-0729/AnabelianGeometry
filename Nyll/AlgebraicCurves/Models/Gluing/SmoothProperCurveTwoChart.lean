/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealZeroSchemeIdealInvModuleSection
import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealZeroSchemeIdealEqSpan
import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
import Nyll.AlgebraicCurves.Geometry.Sheaves.Frames.InvertibleIsFrameOnApp

/-! # Reciprocal charts defined by two frames -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory NeronModelInfra TopologicalSpace

namespace AlgebraicGeometry.SmoothProperCurve

open Scheme.Modules

section Frames

variable {X : Scheme.{u}} {L : X.Modules}

private theorem valueRes (s : 𝟙_ X.Modules ⟶ L) {V W : X.Opens} (h : W ≤ V) :
    L.presheaf.map (homOfLE h).op (s.app V (unitSection V)) = s.app W (unitSection W) := by
  have e := NatTrans.naturality_apply s.mapPresheaf (homOfLE h).op (unitSection V)
  rw [map_unitSection] at e
  exact e.symm

private theorem frame (line : IsInvertible L) (s : 𝟙_ X.Modules ⟶ L) :
    IsFrameOn (s.app ⊤ (unitSection ⊤)) (zeroSchemeIdeal s).support.compl :=
  line.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal s _
    (Set.disjoint_left.mpr fun _ h k => h k)

private theorem coordinate (line : IsInvertible L) (s t : 𝟙_ X.Modules ⟶ L) :
    let U := (zeroSchemeIdeal s).support.compl
    ∃ f : Γ(X, U), U ⊓ (zeroSchemeIdeal t).support.compl = X.basicOpen f ∧
      (∀ (W : X.Opens) (h : W ≤ U),
        (X.presheaf.map (homOfLE h).op).hom f • s.app W (unitSection W) = t.app W (unitSection W)) ∧
      ∀ (A : X.affineOpens) (h : A.val ≤ U),
        (zeroSchemeIdeal t).ideal A = Ideal.span {(X.presheaf.map (homOfLE h).op).hom f} := by
  intro U
  have gen := frame line s
  obtain ⟨f, eq⟩ := (gen.existsUnique (W := U) le_top le_rfl (t.app U (unitSection U))).exists
  have basis := gen.map (homOfLE (le_top : U ≤ ⊤))
  have ideal := line.ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul _ basis t f eq.symm
  have localTest := line.nonvanishing_in_frame t basis eq.symm
  refine ⟨f, ?_, ?_, ideal⟩
  · ext x
    exact ⟨fun h => (localTest x h.1).mp h.2, fun h =>
      ⟨X.basicOpen_le f h, (localTest x (X.basicOpen_le f h)).mpr h⟩⟩
  · intro W h
    rw [valueRes] at eq
    have restrict := congrArg (L.presheaf.map (homOfLE h).op) eq
    rw [L.map_smul, valueRes, valueRes] at restrict
    exact restrict

end Frames

theorem exists_twoChart_of_section_invModule
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (m : ℕ) (hm : 1 ≤ m)
    (s : 𝟙_ C.Modules ⟶ (ε.val.ker ^ m).invModule)
    (hs : ∀ x ∈ Set.range ε.val.base, x ∉ (Scheme.Modules.zeroSchemeIdeal s).support) :
    ∃ (U V : C.Opens) (_ : U ⊔ V = ⊤)
      (_ : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.val.base)
      (_ : ∀ x : C, x ∈ V ↔ x ∉ (Scheme.Modules.zeroSchemeIdeal s).support)
      (f : Γ(C, U)) (g : Γ(C, V))
      (_ : U ⊓ V = C.basicOpen f) (_ : U ⊓ V = C.basicOpen g)
      (_ : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
        (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1),
      ∀ W : C.affineOpens, ∀ hW : (W : C.Opens) ≤ V,
        (ε.val.ker ^ m).ideal W = Ideal.span {(C.presheaf.map (homOfLE hW).op).hom g} := by
  have : IsClosedImmersion (ε.val ≫ c) := by rw [ε.property]; infer_instance
  have : IsClosedImmersion ε.val := .of_comp ε.val c
  have line := (Scheme.Hom.isInvertible_ker_of_comp_eq_id ε.val ε.property).pow m
  let t := (ε.val.ker ^ m).invModuleSection
  let U := (zeroSchemeIdeal t).support.compl
  let V := (zeroSchemeIdeal s).support.compl
  have divisor : zeroSchemeIdeal t = ε.val.ker ^ m := line.zeroSchemeIdeal_invModuleSection
  have poles : ((zeroSchemeIdeal t).support : Set C) = Set.range ε.val.base := by
    rw [divisor, Scheme.IdealSheafData.support_pow _ _ (Nat.ne_of_gt hm), Scheme.Hom.support_ker]
    exact ε.val.isClosedEmbedding.isClosed_range.closure_eq
  have test (x : C) : x ∈ U ↔ x ∉ Set.range ε.val.base := by rw [← poles]; rfl
  obtain ⟨f, left, hf, _⟩ := coordinate line.isInvertible_invModule t s
  obtain ⟨g, right, hg, chart⟩ := coordinate line.isInvertible_invModule s t
  refine ⟨U, V, ?_, test, fun _ => Iff.rfl, f, g, left, (inf_comm U V).trans right, ?_, ?_⟩
  · apply top_unique
    intro x _
    exact (Classical.em (x ∈ Set.range ε.val.base)).elim
      (fun h => Or.inr (hs x h)) (fun h => Or.inl ((test x).mpr h))
  · let W := U ⊓ V
    have inj := ((frame line.isInvertible_invModule s).bijective
      (W := W) le_top inf_le_right).injective
    simp only [valueRes] at inj
    apply inj
    simp only [mul_smul, hg W inf_le_right, hf W inf_le_left, one_smul]
  · rw [← divisor]
    exact chart

end AlgebraicGeometry.SmoothProperCurve
