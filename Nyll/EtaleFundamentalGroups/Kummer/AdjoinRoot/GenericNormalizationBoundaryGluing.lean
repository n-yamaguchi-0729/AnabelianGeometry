/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.GenericNormalizationReducedSection
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.NormalizationAwayChart
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.NormalizationSectionChartGluing

/-! # Smoothness of the actual normalization with section coordinates -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

namespace EtaleFundamentalGroups.Kummer

universe u

/-- Near the given point, the affine étale coordinate cuts out the actual
boundary and its zero section is the specified base. -/
def hasBoundarySectionCoordinate {B : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec B) (I : X.IdealSheafData) (x : X) : Prop :=
  ∃ (U : X.Opens) (hU : IsAffineOpen U), x ∈ U ∧
    ∃ g : B[X] →+* Γ(X, U), g.Etale ∧
      hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (g.comp C)) ∧
      I.ideal ⟨U, hU⟩ = Ideal.span {g Polynomial.X} ∧
      let : Algebra B Γ(X, U) := (g.comp C).toAlgebra
      ∃ s : Γ(X, U) →ₐ[B] B, RingHom.ker s.toRingHom = Ideal.span {g Polynomial.X}

/-- The finite normalization of the original proper curve in the given
Galois extension is smooth with finite étale reduced boundary, using
section coordinates and the actual étale restriction to their complement. -/
theorem smooth_proper_and_finiteEtale_genericNormalization
    (B : CommRingCat.{u}) [IsDomain B] [CharZero B] [IsRegularRing B]
    [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    (X : Scheme.{u}) [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (L : Type u) [Field L] [Algebra X.functionField L] [FiniteDimensional X.functionField L]
    [IsGalois X.functionField L]
    (f : X ⟶ Spec B) [Smooth f] [IsProper f]
    (I : X.IdealSheafData) [IsFinite (I.subschemeι ≫ f)] (O : X.Opens)
    (hO : (O : Set X) = (I.support : Set X)ᶜ)
    (hCharts : ∀ x ∈ I.support, hasBoundarySectionCoordinate f I x)
    (hUnit : IsUnit ((Module.finrank X.functionField L : ℕ) : B)) :
    let n := (X.genericExtensionMorphism L).fromNormalization
    Etale (pullback.fst O.ι n) →
      Smooth (n ≫ f) ∧ IsProper (n ≫ f) ∧
        IsFiniteEtale ((I.comap n).radical.subschemeι ≫ n ≫ f) := by
  intro n hAway
  let : IsFinite n := Scheme.Hom.isFinite_fromNormalization_genericExtension X L
  apply smooth_proper_and_finiteEtale_of_normalization_charts n f I O hO hAway
  intro y hy
  obtain ⟨U, hU, hu, g, hg, hbase, hI, s, hs⟩ := hCharts (n y) hy
  let : Nonempty U := ⟨⟨n y, hu⟩⟩
  let R := Γ(X, U)
  let : Algebra B R := (g.comp C).toAlgebra
  let : Algebra R L := X.affineExtensionAlgebra U L
  let N := integralClosure R L
  let a := g Polynomial.X
  let J : Ideal N := Ideal.span {algebraMap R N a}
  let j := genericNormalizationChart X L U hU
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J.radical))
  have hEt := etale_awayMap_of_genericNormalization_complement X L I O hO hAway U hU a hI
  obtain ⟨hSmooth, v, hv, _, hFin⟩ :=
    exists_finiteEtale_reducedNormalizationSectionChart B X L f U hU g hg hbase I hI s hs hEt hUnit
  have hy' : n y ∈ Set.range hU.fromSpec := by
    rw [← Scheme.Hom.coe_opensRange, hU.opensRange_fromSpec]
    exact hu
  have hchart : y ∈ Set.range j :=
    mem_range_snd_of_isPullback (isPullback_genericNormalizationChart X L U hU) hy'
  exact ⟨Spec (.of N), Spec (.of (N ⧸ J.radical)), j, q, v,
    genericNormalizationChart_isOpenImmersion X L U hU, hchart, hv, hSmooth, hFin⟩

end EtaleFundamentalGroups.Kummer
