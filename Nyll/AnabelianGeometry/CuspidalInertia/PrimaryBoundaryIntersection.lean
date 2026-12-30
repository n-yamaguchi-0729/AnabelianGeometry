/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertiaClosedAbelian
public import Nyll.AnabelianGeometry.CuspidalInertia.CyclicDetection
public import Nyll.AnabelianGeometry.CuspidalInertia.FiniteQuotientSeparation

/-!
# Relative tests detect an original abelian boundary image

The actual boundary union is compact, as is its conjugacy saturation and its image in any
commutative profinite target. The existing cyclic detection theorem gives a nonidentity
intersection element. Commutativity removes the conjugation, retaining one of the original
geometric inertia images. No centralizer theorem, freeness hypothesis, or lower bound of
three cusps is used.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicCurve SchemeTheory
open AnabelianGeometry.WeightFiltration EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.CuspidalInertia

universe u

variable
    {κ : Type} [Field κ] [CharZero κ] [IsAlgClosed κ]
    {U : Scheme} [IsIntegral U]
    [Algebra κ U.functionField]
    {Ω : Type} [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (M : CurveModel κ U.functionField)
    (jU : U ⟶ M.C) [IsOpenImmersion jU]
    (hjU : DenseRange jU)
    (hbase : algebraMap U.functionField U.functionField =
      (jU.denseFieldMap hjU).comp M.ffEquiv.toRingHom)
    [∀ p : M.openBoundaryPlaces jU, Algebra p.val.toValuationSubring Ω]
    [∀ p : M.openBoundaryPlaces jU, IsScalarTower p.val.toValuationSubring U.functionField Ω]
    (Qfamily : ∀ p : M.openBoundaryPlaces jU,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [∀ p, (Qfamily p).IsMaximal]

local notation "G" => Aut (FiniteEtale.fiber
  (Spec.map (CommRingCat.ofHom (algebraMap U.functionField Ω)) ≫
    U.fromSpecStalk (genericPoint U)))

include hjU hbase in
/-- Every nonidentity element passing the original relative tests has a
nonidentity closed-cyclic intersection with one original abelian inertia image. -/
theorem exists_nontrivial_boundary_image_intersection_of_relative_tests
    {C : Type u} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C]
    [CompactSpace C] [T2Space C] [TotallyDisconnectedSpace C]
    (A : G →ₜ* C) (z : C) (hz : z ≠ 1)
    (htest : ∀ (V : OpenSubgroup C) (hzV : z ∈ V),
      (⟨z, hzV⟩ : V) ∈
        (Subgroup.closure {v : (V : Subgroup C) |
          (v : C) ∈ A '' conjugacySaturation (⋃ p : M.openBoundaryPlaces jU,
            (genericPlaceInertia U p.val (Qfamily p) : Set G))} ⊔
          commutator (V : Subgroup C)).topologicalClosure) :
    ∃ (p : M.openBoundaryPlaces jU) (y : C), y ≠ 1 ∧
      y ∈ (Subgroup.zpowers z).topologicalClosure ∧
      y ∈ (genericPlaceInertia U p.val (Qfamily p)).map A.toMonoidHom := by
  classical
  let : Fintype (M.openBoundaryPlaces jU) := (M.openBoundaryPlaces_finite jU).fintype
  let S : Set G := conjugacySaturation (⋃ p : M.openBoundaryPlaces jU,
    (genericPlaceInertia U p.val (Qfamily p) : Set G))
  have hS : IsCompact S := by
    apply isCompact_conjugacySaturation
    exact isCompact_iUnion fun p =>
      (boundaryInertia_isClosed M jU hjU hbase Qfamily p).isCompact
  obtain ⟨y, hy, hyS, hy1⟩ :=
    exists_nontrivial_cyclic_intersection_of_relative_tests z hz
      (hS.image A.continuous_toFun) htest
  obtain ⟨s, ⟨a, t, ht, hconj⟩, hAy⟩ := hyS
  obtain ⟨p, htI⟩ := Set.mem_iUnion.mp ht
  have hAconj : A (a * t * a⁻¹) = A t := by
    rw [map_mul, map_mul, map_inv, mul_comm (A a) (A t), mul_inv_cancel_right]
  have hAt : A t = y := hAconj.symm.trans ((congrArg A hconj).trans hAy)
  exact ⟨p, y, hy1, hy, t, htI, hAt⟩

end AnabelianGeometry.CuspidalInertia
