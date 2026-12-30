/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.GenericNormalizationSectionChart
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.ReducedBoundaryOpenChart
public import Nyll.SchemeTheory.Normalization.GenericChartPoints

/-! # The actual reduced boundary on a marked normalization chart -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial

namespace EtaleFundamentalGroups.Kummer

universe u

/-- Extending the boundary ideal to the original normalization agrees on
its actual chart with extending the affine ideal to the integral closure. -/
theorem ideal_comap_genericNormalizationChart
    (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] (I : X.IdealSheafData) :
    let R := Γ(X, U)
    let : Algebra R L := X.affineExtensionAlgebra U L
    let N := integralClosure R L
    let n := (X.genericExtensionMorphism L).fromNormalization
    let j := genericNormalizationChart X L U hU
    ((I.comap n).comap j).ideal ⟨⊤, isAffineOpen_top (Spec (.of N))⟩ =
      ((I.ideal ⟨U, hU⟩).map (algebraMap R N)).map (Scheme.ΓSpecIso (.of N)).inv.hom := by
  intro R hRL N n j
  let S := CommRingCat.of N
  let φ : R ⟶ S := CommRingCat.ofHom (algebraMap R N)
  have hChart : j ≫ n = Spec.map φ ≫ hU.fromSpec :=
    genericNormalizationChart_base X L U hU
  rw [← Scheme.IdealSheafData.comap_comp, hChart, Scheme.IdealSheafData.comap_comp,
    Stacks.IdealSheaf.ideal_comap_top_of_isAffine, ideal_comap_fromSpec_top,
    Ideal.map_map, Ideal.map_map]
  change (I.ideal ⟨U, hU⟩).map (((Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop).hom) =
    (I.ideal ⟨U, hU⟩).map ((φ ≫ (Scheme.ΓSpecIso S).inv).hom)
  rw [Scheme.ΓSpecIso_inv_naturality]

/-- On the normalized neighborhood of a marked section, the radical
quotient is an actual open chart of the reduced inverse image.
Its structure morphism over the original base is finite étale. -/
theorem exists_finiteEtale_reducedNormalizationSectionChart
    (B : CommRingCat.{u}) [IsDomain B] [CharZero B] [IsRegularRing B]
    [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]
    [FiniteDimensional X.functionField L] [IsGalois X.functionField L]
    (f : X ⟶ Spec B) (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (g : B[X] →+* Γ(X, U)) (hg : g.Etale)
    (hbase : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (g.comp C)))
    (I : X.IdealSheafData) (hI : I.ideal ⟨U, hU⟩ = Ideal.span {g Polynomial.X}) :
    let R := Γ(X, U)
    let : Algebra B R := (g.comp C).toAlgebra
    let : Algebra R L := X.affineExtensionAlgebra U L
    let N := integralClosure R L
    let a := g Polynomial.X
    ∀ (s : R →ₐ[B] B), RingHom.ker s.toRingHom = Ideal.span {a} →
      (Localization.awayMap (algebraMap R N) a).Etale →
      IsUnit ((Module.finrank X.functionField L : ℕ) : B) →
      let n := (X.genericExtensionMorphism L).fromNormalization
      let j := genericNormalizationChart X L U hU
      let D := (I.comap n).radical
      let J : Ideal N := Ideal.span {algebraMap R N a}
      let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J.radical))
      Smooth (j ≫ n ≫ f) ∧
        ∃ v : Spec (.of (N ⧸ J.radical)) ⟶ D.subscheme,
          IsPullback q v j D.subschemeι ∧ IsOpenImmersion v ∧
          IsFiniteEtale (v ≫ D.subschemeι ≫ n ≫ f) := by
  intro R hBR hRL N a s hs hAway hUnit n j D J q
  have hCoeffs : ((I.comap n).comap j).ideal ⟨⊤, isAffineOpen_top (Spec (.of N))⟩ =
      J.map (Scheme.ΓSpecIso (.of N)).inv.hom := by
    rw [ideal_comap_genericNormalizationChart X L U hU I, hI, Ideal.map_span, Set.image_singleton]
  let : IsOpenImmersion j := genericNormalizationChart_isOpenImmersion X L U hU
  obtain ⟨v, hv⟩ := exists_isPullback_radicalSubscheme_quotientChart j (I.comap n) J hCoeffs
  obtain ⟨hSmooth, hEtale⟩ := smooth_and_finiteEtale_genericNormalizationChart_of_section
    B X L f U hU g hg hbase s hs hAway hUnit
  let : Algebra B N := ((algebraMap R N).comp (algebraMap B R)).toAlgebra
  have hj : j ≫ n ≫ f = Spec.map (CommRingCat.ofHom (algebraMap B N)) :=
    genericNormalizationChart_comp_structure L f U hU (g.comp C) hbase
  have hOpen : IsOpenImmersion v := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    hv (inferInstanceAs (IsOpenImmersion j))
  refine ⟨hSmooth, v, hv, hOpen, ?_⟩
  have heq : v ≫ D.subschemeι ≫ n ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap B (N ⧸ J.radical))) := by
    rw [← Category.assoc v D.subschemeι, ← hv.w, Category.assoc, hj, ← Spec.map_comp]
    rfl
  rw [heq]
  exact hEtale

end EtaleFundamentalGroups.Kummer
