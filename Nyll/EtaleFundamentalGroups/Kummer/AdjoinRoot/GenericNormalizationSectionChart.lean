/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SectionGaloisChosenFractionField
public import Nyll.SchemeTheory.Normalization.GenericFiber.GenericExtension
public import Nyll.SchemeTheory.Normalization.FiniteSeparable

/-! # Smoothness and finite étale boundary on a chart of the actual normalization -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial

namespace EtaleFundamentalGroups.Kummer

universe u

/-- The original structure morphism of the actual normalization chart
is induced by the composite coefficient map on the integral closure. -/
theorem genericNormalizationChart_comp_structure
    {X : Scheme.{u}} [IsIntegral X] {B : CommRingCat.{u}}
    (L : Type u) [Field L] [Algebra X.functionField L]
    (f : X ⟶ Spec B) (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (b : B →+* Γ(X, U)) (hb : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom b)) :
    let : Algebra Γ(X, U) L := X.affineExtensionAlgebra U L
    genericNormalizationChart X L U hU ≫ (X.genericExtensionMorphism L).fromNormalization ≫ f =
      Spec.map (CommRingCat.ofHom ((algebraMap Γ(X, U) (integralClosure Γ(X, U) L)).comp b)) := by
  intro _
  rw [← Category.assoc, genericNormalizationChart_base, Category.assoc, hb, ← Spec.map_comp]
  rfl

/-- The section calculation applies to the actual integral closure chart of
the global normalization in the specified extension of the function field. -/
theorem smooth_and_finiteEtale_genericNormalizationChart_of_section
    (B : CommRingCat.{u}) [IsDomain B] [CharZero B] [IsRegularRing B]
    [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]
    [FiniteDimensional X.functionField L] [IsGalois X.functionField L]
    (f : X ⟶ Spec B) (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (g : B[X] →+* Γ(X, U)) (hg : g.Etale)
    (hbase : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (g.comp C))) :
    let R := Γ(X, U)
    let : Algebra B R := (g.comp C).toAlgebra
    let : Algebra R L := X.affineExtensionAlgebra U L
    let N := integralClosure R L
    let a := g Polynomial.X
    ∀ (s : R →ₐ[B] B), RingHom.ker s.toRingHom = Ideal.span {a} →
      (Localization.awayMap (algebraMap R N) a).Etale →
      IsUnit ((Module.finrank X.functionField L : ℕ) : B) →
      let : Algebra B N := ((algebraMap R N).comp (algebraMap B R)).toAlgebra
      let j := genericNormalizationChart X L U hU
      Smooth (j ≫ (X.genericExtensionMorphism L).fromNormalization ≫ f) ∧
        IsFiniteEtale (Spec.map (CommRingCat.ofHom
          (algebraMap B (N ⧸ (Ideal.span {algebraMap R N a}).radical)))) := by
  intro R hBR hRL N a s hs hAway hUnit hBN j
  let : IsDomain R := inferInstanceAs (IsDomain Γ(X, U))
  let : Algebra B[X] R := g.toAlgebra
  let : IsScalarTower B B[X] R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.Etale B[X] R := hg
  let : IsFractionRing R X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  let : IsScalarTower R X.functionField L := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨hSmooth, hEtale⟩ :=
    smooth_and_finiteEtale_sectionGaloisNormalization_of_isFractionRing
      B R X.functionField L s hs hAway hUnit
  refine ⟨?_, IsFiniteEtale.SpecMap_iff.mpr (RingHom.finiteEtale_algebraMap_iff.mpr hEtale)⟩
  have h : j ≫ (X.genericExtensionMorphism L).fromNormalization ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap B N)) :=
    genericNormalizationChart_comp_structure L f U hU (g.comp C) hbase
  rw [h, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr hSmooth

end EtaleFundamentalGroups.Kummer
