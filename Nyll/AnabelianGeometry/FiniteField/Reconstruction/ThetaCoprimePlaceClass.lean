/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaCoprimePlacePair
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaCoprimeDisplacement
public import Nyll.AnabelianGeometry.FiniteField.PicardNormFixed

/-! # A prime-to-p difference of places outside a finite set -/

public section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits

namespace AlgebraicCurve.CurveModel

open Divisor Divisor.ThetaCycle

universe u

variable {k K F₀ F : Type u} [Field k] [Finite k] [Field K] [IsAlgClosed K]
  [Algebra k K] [Algebra.IsAlgebraic k K]
  [Field F₀] [Algebra k F₀] [Field F] [Algebra K F] [IsCurveOver K F]
  (M₀ : CurveModel k F₀) [GeometricallyIntegral M₀.toBase] (M : CurveModel K F)
  (e : M.C ≅ pullback M₀.toBase (specMap k K))
  (he : e.hom ≫ pullback.snd M₀.toBase (specMap k K) = M.toBase) {p : ℕ}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)
local notation "cl" => (QuotientAddGroup.mk' (principal (K := K) (F := F)))

include he

/-- Picard classes of degree zero over the algebraic closure of a finite field
have finite order, by descent to a finite constant field. -/
theorem positive_addOrderOf_degree_zero (x : Pic K F) (hx : H1Gm.degree K F x = 0) :
    0 < addOrderOf x := by
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨r, hr, hfix⟩ := M.exists_constantFrobenius_picard_period M₀.toBase e he x
  let S := M₀.constantPicardZeroFixedSubgroup M e he r
  have : Finite S := M₀.finite_constantPicardZeroFixedSubgroup M e he r hr
  have hs : x ∈ S := ⟨hx, hfix⟩
  have hs' := congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨x, hs⟩ : S)))
  have hz : Nat.card S • x = 0 := hs'
  exact Nat.pos_of_dvd_of_pos (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz) Nat.card_pos

attribute [local instance]
  SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor

/-- A positive multiple of p acts as the identity on a nontrivial
difference of places selected outside any given finite set. -/
theorem exists_place_multiplier [Algebra.EssFiniteType K F] (hp : p.Prime) (R : Place K F)
    {S : Set (Place K F)} (hs : S.Finite) :
    ∃ (P Q : Place K F) (m : ℕ), P ≠ Q ∧ P ∉ S ∧ Q ∉ S ∧ m ≠ 0 ∧ p ∣ m ∧
      m • cl (pt[P] - pt[Q]) = cl (pt[P] - pt[Q]) := by
  obtain ⟨g, P, n, ht, hn, hfix, hne, hP, hQ⟩ :=
    M.exists_moving_coprime_place M₀.toBase e he hp R hs
  let y : Pic K F := H1Gm.mk pt[P]
  have hy : g ^ n • y = y := by
    unfold y
    rw [SemilinearAut.pic_smul_mk, SemilinearAut.smul_single, hfix]
  have hd := M₀.positive_addOrderOf_degree_zero M e he (g • y - y)
    (by rw [map_sub, H1Gm.degree_smul, sub_self])
  have hc := coprime_addOrderOf_displacement hp g ht y hn hy hd
  obtain ⟨m, hm, hm', h⟩ := exists_multiplier_of_coprime_order hp _ hd hc
  refine ⟨g • P, P, m, hne, hQ, hP, hm, hm', ?_⟩
  rw [map_sub]
  unfold y at h
  rw [SemilinearAut.pic_smul_mk, SemilinearAut.smul_single] at h
  exact h

end AlgebraicCurve.CurveModel
