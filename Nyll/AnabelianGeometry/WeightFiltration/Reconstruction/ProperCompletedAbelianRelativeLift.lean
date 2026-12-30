/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteGeometricSpecialization
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization

/-! # The relative abelian lift of proper specialization -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory IsLocalRing
open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

universe u

/-- The abelianization of proper specialization factors through the original
proper total space and its chosen path. This supplies the relative map for
the empty-boundary case. -/
theorem exists_properCompleted_relativeAbelianLift
    (R k K : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R]
    [IsSepClosed (ResidueField R)] [Field k] [IsSepClosed k] [Field K]
    {C : Scheme.{u}} (d : C ⟶ Spec (.of R)) [IsProper d]
    (s : Spec (.of k) ⟶ Spec (.of R)) (i : ResidueField R →+* k)
    (hs : s = Spec.map (CommRingCat.ofHom i) ≫ Spec.map (CommRingCat.ofHom (residue R)))
    (η : Spec (.of K) ⟶ Spec (.of R))
    {Ω Λ : Type u} [Field Ω] [Field Λ]
    (x : Spec (.of Ω) ⟶ pullback d η) (y : Spec (.of Λ) ⟶ pullback d s)
    (t : fiber (x ≫ pullback.fst d η) ≅ fiber (y ≫ pullback.fst d s)) :
    let sp := properCompleteGeometricSpecializationHom R d s i hs η x y t
    let A := TopologicalAbelianization (π₁ᵉᵗ(y))
    ∃ r : π₁ᵉᵗ(y ≫ pullback.fst d s) →ₜ* A,
      (∀ z, r (fundamentalGroupHom (pullback.fst d s) y z) =
        TopologicalAbelianization.mk (π₁ᵉᵗ(y)) z) ∧
      ∀ z : π₁ᵉᵗ(x), (TopologicalAbelianization.map sp)
        (TopologicalAbelianization.mk (π₁ᵉᵗ(x)) z) =
          r (continuousConjAut t (fundamentalGroupHom (pullback.fst d η) x z)) := by
  intro sp A
  let e := fundamentalGroupEquivProperCompleteGeometricClosedFiber R d s i hs y
  let r := (TopologicalAbelianization.mkₜ (π₁ᵉᵗ(y))).comp
    (ContinuousMonoidHom.ofClass e.symm)
  refine ⟨r, fun z => ?_, fun z => ?_⟩
  · change TopologicalAbelianization.mk (π₁ᵉᵗ(y)) (e.symm (e z)) = _
    rw [e.symm_apply_apply]
  · rfl

end AnabelianGeometry.WeightFiltration
