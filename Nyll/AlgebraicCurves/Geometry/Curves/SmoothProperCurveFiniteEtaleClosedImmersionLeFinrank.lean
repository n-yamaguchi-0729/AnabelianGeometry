/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveClosedImmersionLevelSet
public import Nyll.SchemeTheory.RingTheory.Etale.EtaleLocalResidueSeparation
public import Nyll.SchemeTheory.RingTheory.Polynomial.Units

/-! # An étale level with the prescribed degree -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

universe u

namespace AlgebraicGeometry.SmoothProperCurve


theorem FiniteMapData.exists_etale_fibre {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)} [IsSeparated c]
    {ε : SchemeHomOver (𝟙 _) c} (F : FiniteMapData c ε) (good : F.LevelSetsGenericallyEtale) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Module.Finite R S)
      (_ : Algebra.Etale R S) (_ : Module.FaithfullyFlat R S) (_ : IsLocalRing S)
      (_ : IsNoetherianRing S) (_ : IsLocalHom (algebraMap R S))
      (B : Type u) (_ : CommRing B) (_ : Algebra S B) (_ : Module.Finite S B)
      (_ : Algebra.Etale S B) (i : Spec (.of B) ⟶ pullback c (specMap R S)),
      IsClosedImmersion i ∧ i ≫ baseChange R c S = specMap S B ∧ Module.finrank S B = F.m := by
  obtain ⟨d, unit, criterion⟩ := good
  obtain ⟨S, ring, coeff, fin, et, flat, loc, noeth, localMap, test, distinct⟩ :=
    IsLocalRing.exists_finite_etale_faithfullyFlat_isLocalRing_sub_mem_maximalIdeal_imp_eq
      R d.natDegree
  refine ⟨S, ring, coeff, fin, et, flat, loc, noeth, localMap, ?_⟩
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom c F.U
  obtain ⟨j, avoids⟩ :=
    Polynomial.exists_isUnit_aeval_of_sub_mem_maximalIdeal_imp_eq d unit test distinct
  let s := test j
  refine ⟨coordinateLevel c F.f s, inferInstance, inferInstance, F.levelSet_finite S s,
    criterion S s avoids, ?_⟩
  obtain ⟨i, closed, square⟩ := exists_isClosedImmersion_levelSet R c F.U F.isAffineOpen_U F.f S s
    (F.levelSet_finite S s)
  exact ⟨i, closed, square, F.levelSet_finrank_eq S s⟩

theorem exists_finite_etale_isClosedImmersion_le_finrank_of_finiteMapData
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m ∧
      𝔉.LevelSetsGenericallyEtale) (N : ℕ) :
    ∃ (R₀ : Type u) (_ : CommRing R₀) (_ : Algebra R R₀) (_ : Module.Finite R R₀)
      (_ : Algebra.Etale R R₀) (_ : Module.FaithfullyFlat R R₀) (_ : IsLocalRing R₀) (_ :
        IsNoetherianRing R₀)
      (B : Type u) (_ : CommRing B) (_ : Algebra R₀ B) (_ : Module.Finite R₀ B) (_ : Algebra.Etale
        R₀ B)
      (ι : Spec (CommRingCat.of B) ⟶ pullback c (specMap R R₀)),
      IsClosedImmersion ι ∧ ι ≫ baseChange R c R₀ = specMap R₀ B ∧ N ≤ Module.finrank R₀ B := by
  obtain ⟨F, bound, good⟩ := h𝔉 N
  obtain ⟨S, ring, coeff, fin, et, flat, loc, noeth, _, B, ringB, algB, finB, etB, i, closed,
    square, degree⟩ := F.exists_etale_fibre good
  exact ⟨S, ring, coeff, fin, et, flat, loc, noeth, B, ringB, algB, finB, etB, i, closed, square,
    bound.trans degree.ge⟩

end AlgebraicGeometry.SmoothProperCurve
