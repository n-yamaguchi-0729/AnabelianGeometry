/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Models.Gluing.SmoothProperCurveTwoChart
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFreeFinrankQuotientSpan
public import Nyll.AlgebraicCurves.Models.Gluing.SmoothProperCurveTranscendentalApp
public import Nyll.AlgebraicCurves.Models.Gluing.OpensIsAffineOpenFiniteAevalTwoChartRight
public import Nyll.AlgebraicCurves.Models.Gluing.SmoothProperCurveLevelSetFree

/-! # A finite map with prescribed pole multiplicity -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

universe u

namespace AlgebraicGeometry.SmoothProperCurve

/-- The zero fibre in the reciprocal chart is free of the degree of the map. -/
def FiniteMapData.HasPoleRank {R : Type u} [CommRing R] {C : Scheme.{u}}
    {c : C ⟶ Spec (.of R)} {ε : SchemeHomOver (𝟙 _) c} (F : FiniteMapData c ε) : Prop :=
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom c F.V
  Module.Free R (Γ(C, F.V) ⧸ Ideal.span {F.g}) ∧
    Module.finrank R (Γ(C, F.V) ⧸ Ideal.span {F.g}) = F.m

theorem exists_finite_map_of_pole_section
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (m : ℕ) (hm : 1 ≤ m)
    (s : 𝟙_ C.Modules ⟶ (ε.val.ker ^ m).invModule)
    (hs : ∀ x ∈ Set.range ε.val.base, x ∉ (Scheme.Modules.zeroSchemeIdeal s).support) :
    ∃ F : FiniteMapData c ε, F.m = m ∧ F.HasPoleRank := by
  obtain ⟨U, V, cover, complement, regular, f, g, left, right, inverse, generator⟩ :=
    exists_twoChart_of_section_invModule R c ε m hm s hs
  have mem : ∀ x ∈ Set.range ε.val.base, x ∈ V := fun x h => (regular x).mpr (hs x h)
  obtain ⟨tf, tg⟩ := transcendental_app_of_twoChart_of_section_mem R c ε U V cover complement
    mem f g left right inverse
  obtain ⟨affV, fg⟩ := Scheme.Opens.isAffineOpen_and_finite_aeval_of_twoChart_right
    c U V f g cover left inverse tg
  obtain ⟨affU, ff⟩ := Scheme.Opens.isAffineOpen_and_finite_aeval_of_twoChart
    c U V f g cover right inverse tf
  have rank := free_and_finrank_quotient_span_of_generates_ker_pow R c ε m hm V affV mem g generator
  have levels := levelSet_free_of_twoChartPoleDatum R c ε U V affU affV cover complement f g
    left right inverse m rank.1 rank.2 ff fg
  let charts : C.TwoAffineOpenCover :=
    ⟨V, U, affV, affU, (sup_comm _ _).trans cover, by
      rw [inf_comm, left]
      exact affU.basicOpen f⟩
  exact ⟨⟨charts, Set.ext complement, f, g, ⟨left, left.symm.trans right⟩, inverse, ⟨ff, fg⟩, m,
    levels⟩,
    rfl, rank⟩

theorem exists_twoChartPoleDatum_of_section_invModule
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (m : ℕ) (hm : 1 ≤ m)
    (s : 𝟙_ C.Modules ⟶ (ε.val.ker ^ m).invModule)
    (hs : ∀ x ∈ Set.range ε.val.base, x ∉ (Scheme.Modules.zeroSchemeIdeal s).support) :
    ∃ (U V : C.Opens) (_ : U ⊔ V = ⊤)
      (_ : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.val.base)
      (f : Γ(C, U)) (g : Γ(C, V))
      (_ : U ⊓ V = C.basicOpen f) (_ : U ⊓ V = C.basicOpen g)
      (_ : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
        (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1),
      (let _ := Scheme.TwoAffineOpenCover.algebraOfHom c V;
        Module.Free R (Γ(C, V) ⧸ Ideal.span {g}) ∧ Module.finrank R (Γ(C, V) ⧸ Ideal.span {g}) =
          m) ∧
      (∀ (K : Type u) [Field K] [Algebra R K],
        let _ := Scheme.TwoAffineOpenCover.algebraOfHom
          (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R K))
          ((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K)) ⁻¹ᵁ U);
        Transcendental K (((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K)).app U).hom f)) ∧
      (∀ (K : Type u) [Field K] [Algebra R K],
        let _ := Scheme.TwoAffineOpenCover.algebraOfHom
          (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R K))
          ((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K)) ⁻¹ᵁ V);
        Transcendental K (((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K)).app V).hom
          g)) := by
  obtain ⟨F, rfl, rank⟩ := exists_finite_map_of_pole_section R c ε m hm s hs
  exact ⟨F.U, F.V, F.sup_eq_top, F.mem_U_iff, F.f, F.g, F.inf_eq_basicOpen,
    F.inf_eq_basicOpen_g, F.res_f_mul_res_g, rank,
    transcendental_app_of_twoChart_of_section_mem R c ε F.U F.V F.sup_eq_top F.mem_U_iff
      (fun _ h => F.range_subset_V h) F.f F.g F.inf_eq_basicOpen F.inf_eq_basicOpen_g
      F.res_f_mul_res_g⟩

end AlgebraicGeometry.SmoothProperCurve
