/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelAvoidPlaces
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelUniformizers
public import Nyll.AlgebraicCurves.Divisors.Principal.PrincipalHom

/-! # One two-chart cover and normalized local parameters for an entire finite tuple -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AlgebraicCurve.CurveModel

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] (M : CurveModel K F)
  [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]

/-- All parameters are regular on the same second chart and are units there
away from their indicated points. An auxiliary place allows empty tuples. -/
theorem exists_velocity_cover {I : Type*} [Finite I] (P : I → Place K F) :
    ∃ (V : M.C.TwoAffineOpenCover) (t : I → F),
      Nonempty V.U0 ∧ Nonempty V.U1 ∧ Nonempty (V.U0 ⊓ V.U1 : M.C.Opens) ∧
      ∀ i, (M.placeEquiv.symm (P i)).val ∉ V.U0 ∧
        (M.placeEquiv.symm (P i)).val ∈ V.U1 ∧
        t i ≠ 0 ∧ (P i).ord (t i) = 1 ∧ (P i).HasValue ((P i).uniformizer / t i) 1 ∧
        ∀ R, (M.placeEquiv.symm R).val ∈ V.U1 → R ≠ P i → R.ord (t i) = 0 := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨O⟩ := M.nonempty_place
  have : Infinite (Place K F) := IsCurveOver.infinite_places O
  let S := insert O (Finset.univ.image P)
  have hp (i : I) : P i ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem P (Finset.mem_univ i))
  choose t ht ho hu hs using fun i => exists_normalized_parameter S (P i) (hp i)
  obtain ⟨Q, hq⟩ := Infinite.exists_notMem_finset S
  let T := insert Q ((Finset.univ.biUnion fun i => (Divisor.divOf (K := K) (t i)).support) \ S)
  have hd : Disjoint (S : Set (Place K F)) (T : Set (Place K F)) := by
    refine Set.disjoint_left.mpr fun R hr hb => ?_
    rcases Finset.mem_insert.mp hb with rfl | h
    · exact hq hr
    · exact (Finset.mem_sdiff.mp h).2 hr
  obtain ⟨V, a, b, ab, h0, h1⟩ := M.exists_cover_avoiding S.finite_toSet T.finite_toSet
    ⟨O, Finset.mem_insert_self _ _⟩ ⟨Q, Finset.mem_insert_self _ _⟩ hd
  refine ⟨V, t, a, b, ab, fun i =>
    ⟨fun h => (h0 _).mp h (hp i), (h1 _).mpr (Set.disjoint_left.mp hd (hp i)),
      ht i, ho i, hu i, fun R hr hne => ?_⟩⟩
  by_cases h : R ∈ S
  · exact hs i R h hne
  by_contra hn
  apply (h1 R).mp hr
  apply Finset.mem_insert_of_mem
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.mpr ?_⟩, h⟩
  rw [Divisor.divOf_coeff]
  exact hn

end AlgebraicCurve.CurveModel
