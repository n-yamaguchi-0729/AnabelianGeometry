/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.ProjPresentationLinearMapSectionsTensorPowTwistObj
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceSubsingletonHSuccTwist
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.SubsingletonHSuccZeroModules
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.InvertibleTensorPow
public import Nyll.SchemeTheory.HomologicalAlgebra.FiniteDimensionalExactSequences

import Nyll.SchemeTheory.Cohomology.Cech.IntersectionCechVanishing

/-! # Vanishing on a finite pullback of projective space -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem exists_forall_subsingleton_HSucc_tensorPow_of_isFinite_toProj
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) (L : X.Modules)
    (hL : Scheme.Modules.IsInvertible L)
    (N : ℕ) (𝔓 : L.ProjPresentation f N) (hfin : IsFinite 𝔓.toProj) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ 𝒲 : X.OrderedAffineCover,
      Subsingleton ((toOModulePresheaf f (L.tensorPow m)).HSucc 𝒲 0) := by
  have : IsFinite 𝔓.toProj := hfin
  have : IsSeparated f := by
    rw [← 𝔓.toProj_π]
    unfold ProjSpace.π
    infer_instance
  let C := ProjSpace.stdCoverPullback 𝔓.toProj
  obtain ⟨n, vanish⟩ := ProjSpace.exists_forall_subsingleton_HSucc_twist 𝔓.toProj f 𝔓.toProj_π
  refine ⟨n, ?_⟩
  intro m hm W
  let F := toOModulePresheaf f (L.tensorPow m)
  let G := ProjSpace.twist f 𝔓.toProj m
  obtain ⟨compare, _, natural, bij⟩ := 𝔓.exists_linearMap_sections_tensorPow_twistObj m
  let chart (r : ℕ) (s : C.Idx r) : F.obj (C.inter s) ≃+ G.obj (C.inter s) :=
    (LinearEquiv.ofBijective (compare (C.inter s)) (bij _ (s.val 0).down
      (iInf_le (fun i => C.U (s.val i)) 0))).toAddEquiv
  have : Subsingleton (G.HSucc C 0) := vanish m hm 0
  refine OModulePresheaf.subsingleton_HSucc_zero_ofModules_of_subsingleton f _
    (hL.tensorPow m).exists_trivialization C W ?_
  refine OModulePresheaf.subsingleton_HSucc_of_intersectionEquiv C G F
    (fun r s => (chart r s).symm) ?_ 0
  intro r s i z
  apply (chart (r + 1) s).injective
  erw [AddEquiv.apply_symm_apply]
  let y := (chart r (C.face s i)).symm z
  have eq : G.res (CechCochains.inter_le_omit C.U s.val i) (chart r (C.face s i) y) =
      chart (r + 1) s (F.res (CechCochains.inter_le_omit C.U s.val i) y) :=
    (natural _ _ (CechCochains.inter_le_omit C.U s.val i) y).symm
  unfold y at eq
  erw [AddEquiv.apply_symm_apply] at eq
  exact eq

end AlgebraicGeometry.Scheme.Modules
