module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.FiniteField.BoundaryPermutationTrace
public import Nyll.AnabelianGeometry.WeightFiltration.PrimeToCharResidues

/-! # Trace of the action of a deck transformation on the boundary -/

public section

noncomputable section

namespace AnabelianGeometry.FiniteField

open AlgebraicCurve AlgebraicGeometry CategoryTheory
open EtaleCohomology.Classical EtaleFundamentalGroups.Cohomology
open AnabelianGeometry.WeightFiltration
open scoped TensorProduct

universe u v

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

/-- An automorphism defined over the geometric base acts on the actual
boundary quotient by the corresponding permutation, with trace given by
its fixed boundary places. -/
theorem exists_boundaryDeck_trace
    {K : Type u} {F : Type v} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] (M : CurveModel K F) {X : Scheme.{u}}
    [IsIntegral X] [CompactSpace X] (j : X ⟶ M.C) [IsOpenImmersion j]
    (hj : DenseRange j) [Finite (M.openBoundaryPlaces j)] [Nonempty (M.openBoundaryPlaces j)]
    (θ : X ≅ X) (g : SemilinearAut K F) (hg : SemilinearAut.baseAut g = RingEquiv.refl K)
    (hfield : ∀ z : F, θ.hom.functionFieldRingEquivOfIsOpenImmersion
      (j.denseFieldMap hj (M.ffEquiv z)) =
        j.denseFieldMap hj (M.ffEquiv (SemilinearAut.toRingAut g z)))
    (hboundary : ∀ p : Place K F,
      p ∈ M.openBoundaryPlaces j ↔ g • p ∈ M.openBoundaryPlaces j)
    {Ω : Type u} [Field Ω] [Algebra X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) :
    let ξ := X.genericExtensionMorphism Ω
    let e : Equiv.Perm (M.openBoundaryPlaces j) :=
      ((MulAction.toPermHom (SemilinearAut K F) (Place K F)) g).subtypePerm
        (fun p => (hboundary p).symm)
    let B := ℚ_[ℓ] ⊗[ℤ_[ℓ]] ellAdicBoundarySpace M j ℓ
    ∃ T : Module.End ℚ_[ℓ] B,
      (rationalEllAdicBoundaryMap M j hj ξ ℓ hℓ).comp
        (rationalEllAdicCohomologyPullback ℓ θ.inv 1) =
        T.comp (rationalEllAdicBoundaryMap M j hj ξ ℓ hℓ) ∧
      LinearMap.trace ℚ_[ℓ] B T =
        (Nat.card {p : M.openBoundaryPlaces j // e p = p} : ℚ_[ℓ]) - 1 := by
  intro ξ e B
  let P := (ellAdicBoundaryPermutation M j ℓ e).toLinearMap
  have hact (a : ellAdicCohomology X ℓ 1) :
      ellAdicBoundaryMap M j hj ξ ℓ hℓ (ellAdicCohomologyPullback ℓ θ.inv 1 a) =
        P (ellAdicBoundaryMap M j hj ξ ℓ hℓ a) := by
    apply Subtype.ext
    funext v
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    cases n with
    | zero =>
        have : Subsingleton (ZMod (ℓ ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero ℓ)
        exact Subsingleton.elim _ _
    | succ n =>
        change PadicInt.toZModPow (n + 1)
            ((ellAdicBoundaryMap M j hj ξ ℓ hℓ (ellAdicCohomologyPullback ℓ θ.inv 1 a)).val v) =
          PadicInt.toZModPow (n + 1) ((ellAdicBoundaryMap M j hj ξ ℓ hℓ a).val (e v))
        rw [ellAdicBoundaryMap_reduce, ellAdicBoundaryMap_reduce]
        let m : ℕ+ := ⟨ℓ ^ (n + 1), pow_pos (Fact.out : ℓ.Prime).pos _⟩
        have hm : IsUnit ((m : ℕ) : K) := by
          rw [show ((m : ℕ) : K) = (ℓ : K) ^ (n + 1) from Nat.cast_pow ℓ (n + 1)]
          exact hℓ.pow (n + 1)
        let : NeZero (m : ℕ) := ⟨m.ne_zero⟩
        let A := AddCommGrpCat.of (Additive (rootsOfUnity (m : ℕ) K))
        let U := constantFiniteH1PullbackEquiv θ ξ A
        let z :
            Sheaf.H.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) 1 :=
          finiteLevelKummerEquiv K X ℓ hℓ n 1 (ellAdicProjection X ℓ 1 n a)
        have hstep := finiteResidue_semilinearPullback M m j hj hm θ g hfield hboundary
          (Ω := Ω) (U.symm z) v
        have hcoeff : AddCommGrpCat.ofHom
            (restrictRootsOfUnity (SemilinearAut.baseAut g).toRingHom (m : ℕ)).toAdditive =
              𝟙 A := by
          rw [hg]
          ext t
          apply rootsOfUnity.coe_injective
          rfl
        rw [hcoeff] at hstep
        change finiteResidue M m j hj hm ξ
            (Sheaf.H.map ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map (𝟙 A)) 1
              (U (U.symm z))) (e v) =
          finiteResidue M m j hj hm ξ (U.symm z) v at hstep
        rw [CategoryTheory.Functor.map_id, Sheaf.H.map_id_apply, U.apply_symm_apply] at hstep
        change finiteResidue M m j hj hm ξ
            (finiteLevelKummerEquiv K X ℓ hℓ n 1
              (finiteLevelCohomologyPullback ℓ θ.inv n 1 (ellAdicProjection X ℓ 1 n a))) v = _
        have hK : finiteLevelKummerEquiv K X ℓ hℓ n 1
            (finiteLevelCohomologyPullback ℓ θ.inv n 1 (ellAdicProjection X ℓ 1 n a)) = U.symm z :=
          finiteLevelKummerEquiv_pullback K θ.inv ℓ hℓ n 1 (ellAdicProjection X ℓ 1 n a)
        exact (congrArg (fun t => finiteResidue M m j hj hm ξ t v) hK).trans hstep.symm
  refine ⟨P.baseChange ℚ_[ℓ], ?_, ?_⟩
  · have h := congrArg (fun f : ellAdicCohomology X ℓ 1 →ₗ[ℤ_[ℓ]]
        ellAdicBoundarySpace M j ℓ => f.baseChange ℚ_[ℓ])
        (LinearMap.ext hact :
          (ellAdicBoundaryMap M j hj ξ ℓ hℓ).comp (ellAdicCohomologyPullback ℓ θ.inv 1) =
            P.comp (ellAdicBoundaryMap M j hj ξ ℓ hℓ))
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h
    exact h
  · rw [LinearMap.trace_baseChange, trace_ellAdicBoundaryPermutation M j ℓ e,
      map_sub, map_natCast, map_one]

end AnabelianGeometry.FiniteField
