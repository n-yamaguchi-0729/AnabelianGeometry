/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.InvertibleTensorPow
public import Nyll.SchemeTheory.Morphisms.IrreducibleFiberSubset
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.ProjPresentationSubsetSupportZeroSchemeIdealOrDisjoint
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.MemIffSubsetUnionPreimageOrDisjoint
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertiblePullbackSectionEqZeroIffMemSupport
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.HomTensorPowThreeSupportZeroSchemeIdealEq

import Mathlib.Topology.JacobsonSpace

/-! # Finite stabilizers and vertical irreducible sets -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

namespace ProjPresentation

open scoped CategoryTheory.MonObj

private theorem finite_of_vertical_closed_points {X Y : Scheme.{u}} [JacobsonSpace X]
    (f : X ⟶ Y) [IsProper f]
    (bound : ∀ (y : Y), IsClosed ({y} : Set Y) → ∀ Z : Set X, IsClosed Z →
      IsIrreducible Z → Z ⊆ f.base ⁻¹' {y} → (Z ∩ closedPoints X).Finite) : IsFinite f := by
  suffices LocallyQuasiFinite f from IsFinite.of_isProper_of_locallyQuasiFinite f
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  apply top_unique
  intro a _
  by_contra ha
  obtain ⟨x, outside, closed⟩ := nonempty_inter_closedPoints
    (show ((f.quasiFiniteLocus : Set X)ᶜ).Nonempty from ⟨a, ha⟩)
    f.quasiFiniteLocus.isOpen.isClosed_compl.isLocallyClosed
  have image := f.isClosedMap _ (mem_closedPoints_iff.mp closed)
  rw [Set.image_singleton] at image
  obtain ⟨Z, c, irr, mem, large, vertical⟩ :=
    Scheme.Hom.exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt f x
      (fun h => outside (Scheme.Hom.mem_quasiFiniteLocus.mpr h))
  rw [image.closure_eq] at vertical
  have finite := bound _ image Z c irr vertical
  have cl : IsClosed (Z ∩ closedPoints X) := by
    rw [← Set.biUnion_of_singleton (Z ∩ closedPoints X)]
    exact finite.isClosed_biUnion fun _ h => mem_closedPoints_iff.mp h.2
  have all : Z ∩ closedPoints X = Z := cl.closure_eq.symm.trans
    ((JacobsonSpace.closure_inter_closedPoints_eq_closure c.isLocallyClosed).trans c.closure_eq)
  have discrete := finite.isDiscrete_of_subset_closedPoints Set.inter_subset_right
  rw [all] at discrete
  exact large ((discrete.subsingleton_of_isPreirreducible irr.isPreirreducible).eq_singleton_of_mem
    mem)

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [IsProper t] [IsIntegral X] [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (hsq : ∀ x y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
      Nonempty (
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫
          x)).left).obj L ⊗
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫
          y)).left).obj L ≅
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫
          (x * y))).left).obj L ⊗
        L))
    (θ : 𝟙_ X.Modules ⟶ L)
    (hK : Set.Finite {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t |
        ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
          Scheme.Modules.pullbackUnitHom z.left θ = 0 ↔ Scheme.Modules.pullbackUnitHom (z * x).left
            θ = 0})
    {N : ℕ} (𝔓 : (L.tensorPow 3).ProjPresentation t N) :
    IsFinite 𝔓.toProj := by
  have : IsProper (𝔓.toProj ≫ ProjSpace.π k N) := by rw [𝔓.toProj_π]; infer_instance
  have : IsProper 𝔓.toProj := IsProper.of_comp _ (ProjSpace.π k N)
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace t
  apply finite_of_vertical_closed_points 𝔓.toProj
  intro y cy Z c irr vertical
  let P := (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t)
  let lift (x : ↥(Z ∩ closedPoints X)) : P :=
    Over.homMk (pointOfClosedPoint t x.val x.property.2) (pointOfClosedPoint_comp t _ _)
  have value (x : ↥(Z ∩ closedPoints X)) :
      (lift x).left.base (IsLocalRing.closedPoint k) = x.val := pointOfClosedPoint_apply t _ _ _
  obtain ⟨a, ha, ca⟩ := nonempty_inter_closedPoints irr.nonempty c.isLocallyClosed
  let z := lift ⟨a, ha, ca⟩
  let diff (x : ↥(Z ∩ closedPoints X)) : P := z⁻¹ * lift x
  have inj : Function.Injective diff := by
    intro x w e
    have same : lift x = lift w := mul_left_cancel e
    apply Subtype.ext
    exact (value x).symm.trans ((congrArg (fun b : P => b.left.base
      (IsLocalRing.closedPoint k)) same).trans (value w))
  apply Set.finite_coe_iff.mp
  apply (Set.finite_range_iff inj).mp
  apply hK.subset
  rintro _ ⟨x, rfl⟩ w
  rw [hL.pullbackSection_eq_zero_iff_mem_support θ w.left,
    hL.pullbackSection_eq_zero_iff_mem_support θ (w * diff x).left]
  let D := ((zeroSchemeIdeal θ).support : Set X)
  have total (b : P) (full : D = Set.univ) : b.left.base (IsLocalRing.closedPoint k) ∈ D := by
    rw [full]
    exact Set.mem_univ _
  by_cases full : D = Set.univ
  · exact iff_of_true (total w full) (total (w * diff x) full)
  have za : z.left.base (IsLocalRing.closedPoint k) ∈ Z := by
    change (lift ⟨a, ha, ca⟩).left.base (IsLocalRing.closedPoint k) ∈ Z
    rw [value]
    exact ha
  have zx : (lift x).left.base (IsLocalRing.closedPoint k) ∈ Z := by
    rw [value]
    exact x.property.1
  refine Scheme.forall_mem_iff_of_subset_union_preimage_or_disjoint k t D
    (zeroSchemeIdeal θ).support.isClosed full Z ?_ z (lift x) za zx w
  intro b d
  obtain ⟨s, eq⟩ := exists_hom_tensorPow_three_support_zeroSchemeIdeal_eq k t L hL hsq θ b d
  have split := subset_support_zeroSchemeIdeal_or_disjoint k t _
    (hL.tensorPow 3) 𝔓 Z c irr y cy vertical s
  rw [eq] at split
  exact split

end ProjPresentation

end AlgebraicGeometry.Scheme.Modules
