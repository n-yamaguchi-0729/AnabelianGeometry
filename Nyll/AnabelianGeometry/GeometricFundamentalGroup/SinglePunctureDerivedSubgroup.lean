/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Nyll.AlgebraicCurves.Models.Ramification.MarkedOpenBoundaryPlaces
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFEqAlgEquiv
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SmallBoundaryAbelianization
public import Nyll.EtaleFundamentalGroups.Cohomology.OpenImmersionPointFilling
public import Nyll.JacobianVarieties.Albanese.GenusOneFundamentalGroupCommutative
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # The geometric commutator at a single puncture -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve SchemeTheory NeronModelInfra
open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups EtaleFundamentalGroups.Cohomology
open EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian ProCGroups.Presentations

namespace AnabelianGeometry.GeometricFundamentalGroup

attribute [local instance] normalizationInertiaImageAction

/-- For a genus-one curve with one point removed, the topological commutator
is the closed normal closure of inertia at that point, computed at the original
local normalization prime and the same geometric point. -/
theorem singlePuncture_closedCommutator_eq_cuspNormalClosure
    {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
    (M : CurveModel k F) (hgenus : genusFF k F = 1)
    (P : Spec (.of k) ⟶ M.C) (hP : P ≫ M.toBase = 𝟙 _)
    {U : Scheme} [IsIntegral U] [CompactSpace U]
    (j : U ⟶ M.C) [IsOpenImmersion j]
    (hRange : Set.range j = ({P (IsLocalRing.closedPoint k)} : Set M.C)ᶜ)
    (K Ω : Type) [Field K] [Field Ω]
    [Algebra K Ω] [IsSepClosure K Ω] [IsSepClosed Ω]
    (g : Spec (.of K) ⟶ U) [IsDominant g] [IsPreimmersion g] :
    let : IsDominant j := j.isDominant_of_isOpenImmersion
    let A := M.C.presheaf.stalk (P (IsLocalRing.closedPoint k))
    let : Algebra A K := genericFieldSourceStalkAlgebra (g ≫ j) _
    let : IsFractionRing A K := genericFieldSourceStalk_isFractionRing (g ≫ j) _
    let : Algebra A Ω := ((algebraMap K Ω).comp (algebraMap A K)).toAlgebra
    let : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (Q : Ideal (integralClosure A Ω)) [Q.IsMaximal],
      Subgroup.closedCommutator (π₁ᵉᵗ(Spec.algebraMap K Ω ≫ g)) =
        closedNormalClosure
          ((Q.inertia Gal(Ω/K)).map (fieldSourceAbsoluteGaloisHom K Ω g).toMonoidHom :
            Set π₁ᵉᵗ(Spec.algebraMap K Ω ≫ g)) := by
  intro hDom A hAK hFrac hAΩ hTower Q hQ
  let : IsNormalIntegral M.C := Smooth.isNormalIntegral_of_isIntegral M.toBase
  let : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  let u := Spec.algebraMap K Ω ≫ g
  let H := π₁ᵉᵗ(u ≫ j)
  let f := fundamentalGroupHom j u
  let : Algebra k M.C.functionField := M.functionFieldAlgebra
  have hg : genusFF k M.C.functionField = 1 :=
    (genusFF_eq_of_algEquiv M.ffAlgEquiv).symm.trans hgenus
  let : CommGroup H :=
    { (inferInstance : Group H) with
      mul_comm a b :=
        JacobianVarieties.Albanese.fundamentalGroup_mul_comm_of_genusFF_eq_one
          M.toBase hg (u ≫ j) a b }
  let ε : SchemeHomOver (𝟙 (Spec (.of k))) M.toBase := ⟨P, hP⟩
  let p := pointEquivClosedPoint M.toBase ⟨P, hP⟩
  have hp : Set.range (fun _ : Unit => p.val) = (Set.range j)ᶜ := by
    rw [hRange, compl_compl]
    simp only [Set.range_const, p, pointEquivClosedPoint_apply_coe]
  obtain ⟨τ, _⟩ := M.exists_openBoundaryPlaces_equiv_of_closedPointFamily j (fun _ : Unit => p)
    (fun a b _ => Subsingleton.elim a b) hp
  have hb : Nat.card (M.openBoundaryPlaces j) ≤ 1 := by
    rw [← Nat.card_congr τ, Nat.card_eq_fintype_card]
    decide
  let : IsCurveOver k F := isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one
    M.toBase M.ffEquiv M.ffEquiv_algebraMap
  let : Algebra.EssFiniteType k F := (Algebra.EssFiniteType.iff_of_algEquiv M.ffAlgEquiv).mpr
    (essFiniteType_functionField M.toBase)
  obtain ⟨e, he⟩ := WeightFiltration.exists_compactificationAbelianEquiv_of_boundaryCard_le_one
    M ε j j.denseRange_of_isOpenImmersion hb u
  have hf : f.toMonoidHom.ker =
      closedNormalClosure
        ((Q.inertia Gal(Ω/K)).map (fieldSourceAbsoluteGaloisHom K Ω g).toMonoidHom :
          Set π₁ᵉᵗ(u)) :=
    singlePointOpenFilling_ker_eq_normalClosure M.toBase P hP j hRange K Ω g Q
  rw [← hf]
  ext a
  change a ∈ Subgroup.closedCommutator (π₁ᵉᵗ(u)) ↔ f a = 1
  rw [← TopologicalAbelianization.mk_eq_one_iff]
  have ha := he (TopologicalAbelianization.mk (π₁ᵉᵗ(u)) a)
  rw [TopologicalAbelianization.map_apply_mk] at ha
  constructor
  · intro hz
    apply TopologicalAbelianization.injective_mk_of_commGroup
    rw [← ha, hz, map_one, map_one]
  · intro hz
    apply e.injective
    rw [ha, hz, map_one, map_one]

end AnabelianGeometry.GeometricFundamentalGroup
