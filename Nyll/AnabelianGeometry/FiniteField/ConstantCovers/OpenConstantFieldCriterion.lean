/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantFieldGeometricCriterion
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ConstantBaseChangeCompactification
public import Nyll.GaloisCohomology.Topology.OpenConstantField

/-!
# The actual finite-base criterion for an open arithmetic section

The open arithmetic subgroup supplies its finite fixed field. The original
compactification supplies its literal base change. The resulting full section
has the original section image and the quotient map retains the original
pointed-cover inclusion. The geometric criterion uses actual rational points
over this finite fixed field.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups NeronModelInfra

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe v

variable (k κ Ω : Type uGeom) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X U : Scheme.{uGeom}} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [IsProper c] [GeometricallyConnected c]
  (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
  [GeometricallyConnected (j ≫ c)]
  {P : Type v} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
  {π : P →ₜ* Gal(κ/k)} {G : OpenSubgroup Gal(κ/k)}
  (s : ArithmeticSection π G)
  (ρ : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* P)
  (hπ : ∀ γ, π (ρ γ) = arithmeticFundamentalGroupHom k κ (j ≫ c)
    (U.genericExtensionMorphism Ω) γ)

include hπ in
/-- An open arithmetic section has the geometric rational-neighborhood
criterion on its actual finite constant cover and actual base-changed model.
The fixed field, arithmetic relabeling, quotient map and compactification are
all constructed; their original group inclusions and section image are retained. -/
theorem exists_openConstantField_geometricCriterion :
    ∃ (E : IntermediateField k κ) (hfin : FiniteDimensional k E),
      let : FiniteDimensional k E := hfin
      let : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
        constantField_specMap_isFiniteEtale k E
      let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
      let := constantCover_isSepClosure k κ Ω (j ≫ c) E
      E.fixingSubgroup = G.toSubgroup ∧
      ∃ e' : G ≃ₜ* Gal(κ/E),
        ∃ ρE : π₁ᵉᵗ(((pullback (j ≫ c)).obj
            (originalConstantFieldCover k E)).left.genericExtensionMorphism Ω)
            →ₜ* arithmeticPreimage π G,
          (∀ γ, (ρE γ : P) = ρ (pointedFundamentalGroupHom
            ((pullback (j ≫ c)).obj (originalConstantFieldCover k E)).hom
            (((pullback (j ≫ c)).obj
              (originalConstantFieldCover k E)).left.genericExtensionMorphism Ω)
            (U.genericExtensionMorphism Ω)
            (constantCover_genericPoint_comp k κ Ω (j ≫ c) E) γ)) ∧
          ((s.reparametrizedSection e').hom.toMonoidHom.range).map
            (arithmeticPreimage π G).toSubgroup.subtype = s.hom.toMonoidHom.range ∧
          ((s.reparametrizedSection e').IsGeometric (constantBaseChangeOpen k E c j) Ω ρE ↔
            ∀ H : (s.reparametrizedSection e').Neighborhood,
              Nonempty (SchemeHomOver (𝟙 (Spec (.of E)))
                (((s.reparametrizedSection e').compactificationDiagram
                  (constantBaseChangeCompactificationStructure k E c)
                  (constantBaseChangeOpen k E c j)
                  (((pullback (j ≫ c)).obj
                    (originalConstantFieldCover k E)).left.genericExtensionMorphism Ω)
                  ρE).obj H).hom)) := by
  obtain ⟨E, hfin, hfix, e, he⟩ :=
    KummerTheory.exists_finiteIntermediateField_openSubgroup_equiv_apply G
  refine ⟨E, hfin, ?_⟩
  intro instFinite instEtale instLΩ instSep
  have : IsSepClosure E κ :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  refine ⟨hfix, ?_⟩
  exact s.exists_constantField_geometricCriterion k κ Ω (j ≫ c) E ρ hπ hfix e he
    (constantBaseChangeCompactificationStructure k E c) (constantBaseChangeOpen k E c j)
    (constantBaseChangeOpen_structure k E c j)

end AnabelianGeometry.FiniteField.ArithmeticSection
