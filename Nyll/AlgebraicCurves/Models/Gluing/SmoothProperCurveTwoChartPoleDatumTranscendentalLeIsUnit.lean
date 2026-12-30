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
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveLeSectionInvModuleDisjoint
public import Nyll.AlgebraicCurves.Models.Gluing.SmoothProperCurveTwoChartPoleDatum

/-! # Choosing an invertible degree from consecutive integers -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

universe u

namespace AlgebraicGeometry.SmoothProperCurve

private theorem unit_degree (R : Type u) [CommRing R] [IsLocalRing R] (n : ℕ) :
    ∃ m : ℕ, n ≤ m ∧ IsUnit (m : R) := by
  have eq : -(n : R) + ((n + 1 : ℕ) : R) = 1 := by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, neg_add_cancel, zero_add]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one eq with h | h
  · exact ⟨n, le_rfl, by simpa only [neg_neg] using h.neg⟩
  · exact ⟨n + 1, Nat.le_succ _, h⟩

theorem exists_finite_map_of_cover_bound
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (𝒱 : C.TwoAffineOpenCover) (m₀ : ℕ) :
    ∃ F : FiniteMapData c ε, m₀ ≤ F.m ∧ IsUnit (F.m : R) ∧ 1 ≤ F.m ∧ F.HasPoleRank := by
  obtain ⟨d, large⟩ := exists_forall_le_exists_section_invModule_disjoint_of_twoAffineOpenCover
    R c ε 𝒱
  obtain ⟨m, bound, unit⟩ := unit_degree R (max d (max m₀ 1))
  obtain ⟨hd, lower⟩ := max_le_iff.mp bound
  obtain ⟨hm₀, positive⟩ := max_le_iff.mp lower
  obtain ⟨s, hs⟩ := large m hd
  obtain ⟨F, eq, rank⟩ := exists_finite_map_of_pole_section R c ε m positive s hs
  exact ⟨F, eq.symm ▸ hm₀, eq.symm ▸ unit, eq.symm ▸ positive, rank⟩

theorem exists_twoChartPoleDatum_transcendental_le_isUnit_of_twoAffineOpenCover
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (𝒱 : C.TwoAffineOpenCover) (m₀ : ℕ) :
    ∃ (U V : C.Opens) (_ : U ⊔ V = ⊤)
      (_ : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.val.base)
      (f : Γ(C, U)) (g : Γ(C, V))
      (_ : U ⊓ V = C.basicOpen f) (_ : U ⊓ V = C.basicOpen g)
      (_ : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
        (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1)
      (m : ℕ),
      m₀ ≤ m ∧ IsUnit (m : R) ∧
      (let _ := Scheme.TwoAffineOpenCover.algebraOfHom c V;
        Module.Free R (Γ(C, V) ⧸ Ideal.span {g}) ∧
        Module.finrank R (Γ(C, V) ⧸ Ideal.span {g}) = m) ∧
      (∀ (K : Type u) [Field K] [Algebra R K],
        let _ := Scheme.TwoAffineOpenCover.algebraOfHom
          (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R K))
          ((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K)) ⁻¹ᵁ U);
        Transcendental K (((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K)).app U).hom f)) ∧
      (∀ (K : Type u) [Field K] [Algebra R K],
        let _ := Scheme.TwoAffineOpenCover.algebraOfHom
          (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R K))
          ((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K)) ⁻¹ᵁ V);
        Transcendental K (((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K)).app V).hom g))
          := by
  obtain ⟨F, bound, unit, -, rank⟩ := exists_finite_map_of_cover_bound R c ε 𝒱 m₀
  exact ⟨F.U, F.V, F.sup_eq_top, F.mem_U_iff, F.f, F.g, F.inf_eq_basicOpen,
    F.inf_eq_basicOpen_g, F.res_f_mul_res_g, F.m, bound, unit, rank,
    transcendental_app_of_twoChart_of_section_mem R c ε F.U F.V F.sup_eq_top F.mem_U_iff
      (fun _ h => F.range_subset_V h) F.f F.g F.inf_eq_basicOpen F.inf_eq_basicOpen_g
      F.res_f_mul_res_g⟩

end AlgebraicGeometry.SmoothProperCurve
