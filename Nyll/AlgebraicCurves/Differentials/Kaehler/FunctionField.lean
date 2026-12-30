/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Points.Places
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverKaehler
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech

/-! # Generic differentials and intermediate rings of sections -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry KaehlerDifferential

universe u

namespace AlgebraicCurve

variable {k : Type u} [Field k] {X : Scheme.{u}} (c : X ⟶ Spec (.of k)) [IsIntegral X]

omit [IsIntegral X] in
theorem germToFunctionField_map [IrreducibleSpace X] {U V : X.Opens} [Nonempty U] [Nonempty V]
    (h : V ≤ U) (s : Γ(X, U)) :
    (X.germToFunctionField V).hom ((X.presheaf.map (homOfLE h).op).hom s)
      = (X.germToFunctionField U).hom s :=
  X.presheaf.germ_res_apply (homOfLE h) (genericPoint X) _ s

theorem germToFunctionField_algebraMap (U : X.Opens) [Nonempty U] (r : k) :
    (X.germToFunctionField U).hom ((Scheme.TwoAffineOpenCover.algebraOfHom c U).algebraMap r)
      = baseToFunctionField c r := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  exact germToFunctionField_map (X := X) (show U ≤ ⊤ from le_top) (c.affineCoefficients.hom r)

theorem germToFunctionField_comp_algebraMap (U : X.Opens) [Nonempty U] :
    let := Scheme.TwoAffineOpenCover.algebraOfHom c U
    let := (baseToFunctionField c).toAlgebra
    (X.germToFunctionField U).hom.comp (algebraMap k Γ(X, U))
      = (algebraMap k X.functionField).comp (RingHom.id k) := by
  intro sections genericAlgebra
  exact RingHom.ext (germToFunctionField_algebraMap c U)

theorem sectionTower (U : X.Opens) [Nonempty U] :
    let := Scheme.TwoAffineOpenCover.algebraOfHom c U
    let := (baseToFunctionField c).toAlgebra
    IsScalarTower k Γ(X, U) X.functionField := by
  intro sections genericAlgebra
  exact IsScalarTower.of_algebraMap_eq fun r => (germToFunctionField_algebraMap c U r).symm

/-- Restrict scalars on the ordinary map from the chart to its generic point. -/
def kaehlerToFunctionField (U : X.Opens) [Nonempty U] :
    let := Scheme.TwoAffineOpenCover.algebraOfHom c U
    let := (baseToFunctionField c).toAlgebra
    Ω[Γ(X, U)⁄k] →ₗ[k] Ω[X.functionField⁄k] :=
  let := Scheme.TwoAffineOpenCover.algebraOfHom c U
  let := (baseToFunctionField c).toAlgebra
  have := sectionTower c U
  have : SMulCommClass k Γ(X, U) X.functionField := IsScalarTower.to_smulCommClass
  (KaehlerDifferential.map k k Γ(X, U) X.functionField).restrictScalars k

variable (U : X.Opens) [Nonempty U]

theorem kaehlerToFunctionField_D (s : Γ(X, U)) :
    let := Scheme.TwoAffineOpenCover.algebraOfHom c U
    let := (baseToFunctionField c).toAlgebra
    kaehlerToFunctionField c U (KaehlerDifferential.D k Γ(X, U) s)
      = KaehlerDifferential.D k X.functionField ((X.germToFunctionField U).hom s) := by
  intro sections genericAlgebra
  have := sectionTower c U
  have : SMulCommClass k Γ(X, U) X.functionField := IsScalarTower.to_smulCommClass
  exact KaehlerDifferential.map_D k k Γ(X, U) X.functionField s

theorem kaehlerToFunctionField_smul (a : Γ(X, U))
    (η : let := Scheme.TwoAffineOpenCover.algebraOfHom c U; Ω[Γ(X, U)⁄k]) :
    let := Scheme.TwoAffineOpenCover.algebraOfHom c U
    let := (baseToFunctionField c).toAlgebra
    kaehlerToFunctionField c U (a • η) = (X.germToFunctionField U).hom a • kaehlerToFunctionField c
      U η := by
  intro sections genericAlgebra
  have := sectionTower c U
  have : SMulCommClass k Γ(X, U) X.functionField := IsScalarTower.to_smulCommClass
  exact (LinearMap.map_smul (KaehlerDifferential.map k k Γ(X, U) X.functionField) a η).trans
    (algebraMap_smul X.functionField a _).symm

theorem kaehlerToFunctionField_smul_D (a s : Γ(X, U)) :
    let := Scheme.TwoAffineOpenCover.algebraOfHom c U
    let := (baseToFunctionField c).toAlgebra
    kaehlerToFunctionField c U (a • KaehlerDifferential.D k Γ(X, U) s)
      = (X.germToFunctionField U).hom a • KaehlerDifferential.D k X.functionField
        ((X.germToFunctionField U).hom s) := by
  intro sections genericAlgebra
  rw [kaehlerToFunctionField_smul, kaehlerToFunctionField_D]

/-- Computing via any intermediate algebra gives the same generic form.
This applies both to restriction to a smaller open and to evaluation in
a valuation ring containing the chart. -/
theorem kaehlerToFunctionField_factor
    {A : Type u} [CommRing A] [Algebra k A] [Algebra A X.functionField]
    (f : let := Scheme.TwoAffineOpenCover.algebraOfHom c U; Γ(X, U) →ₐ[k] A)
    (comp : ∀ s, algebraMap A X.functionField (f s) = (X.germToFunctionField U).hom s)
    (η : let := Scheme.TwoAffineOpenCover.algebraOfHom c U; Ω[Γ(X, U)⁄k]) :
    let := Scheme.TwoAffineOpenCover.algebraOfHom c U
    let := (baseToFunctionField c).toAlgebra
    ∀ [IsScalarTower k A X.functionField] [SMulCommClass k A X.functionField],
      KaehlerDifferential.map k k A X.functionField
        (mapOfRingHom (RingHom.id k) f.toRingHom (RingHom.ext f.commutes) η) =
        kaehlerToFunctionField c U η := by
  intro sections genericAlgebra tower comm
  let toChart := mapOfRingHom (RingHom.id k) f.toRingHom (RingHom.ext f.commutes)
  let toGeneric := KaehlerDifferential.map k k A X.functionField
  have eq : toGeneric.toAddMonoidHom.comp toChart.toAddMonoidHom =
      (kaehlerToFunctionField c U).toAddMonoidHom := by
    apply addMonoidHom_ext_smul_D
    intro a b
    change toGeneric (toChart (a • D k Γ(X, U) b)) = kaehlerToFunctionField c U (a • D k Γ(X, U) b)
    unfold toChart toGeneric
    rw [mapOfRingHom_smul_D, LinearMap.map_smul, KaehlerDifferential.map_D,
      ← IsScalarTower.algebraMap_smul X.functionField, kaehlerToFunctionField_smul_D]
    change algebraMap A X.functionField (f a) • D k X.functionField
      (algebraMap A X.functionField (f b)) = _
    rw [comp, comp]
  exact DFunLike.congr_fun eq η

theorem kaehlerToFunctionField_map {U V : X.Opens} [Nonempty U] [Nonempty V] (h : V ≤ U)
    (η : let := Scheme.TwoAffineOpenCover.algebraOfHom c U; Ω[Γ(X, U)⁄k]) :
    let := Scheme.TwoAffineOpenCover.algebraOfHom c U
    let := Scheme.TwoAffineOpenCover.algebraOfHom c V
    kaehlerToFunctionField c V
        (KaehlerDifferential.mapOfRingHom (RingHom.id k) (Scheme.TwoAffineOpenCover.restrictAlgHom
          c h).toRingHom
          (RingHom.ext fun r => (Scheme.TwoAffineOpenCover.restrictAlgHom c h).commutes r) η)
      = kaehlerToFunctionField c U η := by
  intro source target
  let := (baseToFunctionField c).toAlgebra
  have := sectionTower c V
  have : SMulCommClass k Γ(X, V) X.functionField := IsScalarTower.to_smulCommClass
  exact kaehlerToFunctionField_factor c U (Scheme.TwoAffineOpenCover.restrictAlgHom c h)
    (germToFunctionField_map (X := X) h) η

end AlgebraicCurve

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

open AlgebraicCurve

variable {k : Type u} [Field k] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of k))
  [IsIntegral X] [Nonempty 𝒱.U0] [Nonempty 𝒱.U1] [Nonempty (𝒱.U0 ⊓ 𝒱.U1 : X.Opens)]

omit [Nonempty 𝒱.U1] in
theorem kaehlerToFunctionField_r0 (ω : Ω[(𝒱.cover c).A0⁄k]) :
    kaehlerToFunctionField c (𝒱.U0 ⊓ 𝒱.U1) ((𝒱.kaehlerSections c).r0 ω) = kaehlerToFunctionField c
      𝒱.U0 ω :=
  kaehlerToFunctionField_map c (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0) ω

omit [Nonempty 𝒱.U0] in
theorem kaehlerToFunctionField_r1 (ω : Ω[(𝒱.cover c).A1⁄k]) :
    kaehlerToFunctionField c (𝒱.U0 ⊓ 𝒱.U1) ((𝒱.kaehlerSections c).r1 ω) = kaehlerToFunctionField c
      𝒱.U1 ω :=
  kaehlerToFunctionField_map c (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1) ω

theorem kaehlerToFunctionField_fst_eq_snd_of_mem_H0 (ω : (𝒱.kaehlerSections c).H0) :
    kaehlerToFunctionField c 𝒱.U0 ω.val.1 = kaehlerToFunctionField c 𝒱.U1 ω.val.2 := by
  have matchOnOverlap := (TwoChartCech.Sections.mem_H0_iff _ _).mp ω.property
  exact (𝒱.kaehlerToFunctionField_r0 c ω.val.1).symm.trans
    ((congrArg (kaehlerToFunctionField c (𝒱.U0 ⊓ 𝒱.U1)) matchOnOverlap).trans
      (𝒱.kaehlerToFunctionField_r1 c ω.val.2))

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

end
