/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.PointedPicard
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTranslate
public import Nyll.AnabelianGeometry.FunctionField.GraphPersistence

/-! # Finite differences on a correspondence of Abel curves -/

public section

universe u

open AlgebraicCurve Filter

namespace AnabelianGeometry.FunctionField

variable {K F G L : Type u} [Field K] [IsAlgClosed K]
  [Field G] [Algebra K G] [IsCurveOver K G] [Algebra.EssFiniteType K G]
  (hgen : 2 ≤ genusFF K G) (q : Place K G)

local notation "b" => Pic0.placeDifference q (IsCurveOver.deg_eq_one_of_isAlgClosed q)
local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)
local notation "cl" => (QuotientAddGroup.mk' (Divisor.principal (K := K) (F := G)))

include hgen in
/-- A fixed difference only occurs at finitely many distinct pairs of places. -/
theorem finite_left_places_of_abel_difference (t : Pic0 K G) :
    {P : Place K G | ∃ Q, P ≠ Q ∧ b Q - b P = t}.Finite := by
  refine (Divisor.finite_places_multiple_translate hgen 1 one_ne_zero (H1Gm.ofPic0 K G t)).subset ?_
  rintro P ⟨Q, hne, h⟩
  refine ⟨Q, hne, ?_⟩
  rw [one_smul, ← h, map_sub (H1Gm.ofPic0 K G),
    Pic0.ofPic0_placeDifference, Pic0.ofPic0_placeDifference,
    IsCurveOver.deg_eq_one_of_isAlgClosed Q, IsCurveOver.deg_eq_one_of_isAlgClosed P,
    sub_sub_sub_cancel_right]
  exact map_sub cl pt[Q] pt[P]

include hgen in
/-- Once Abel differences belong to a finite set, the exceptional places on
the covering curve are also finite. -/
theorem eventually_eq_of_finite_abel_differences
    [Field F] [Algebra K F] [Field L] [Algebra K L] [HasPrincipalDivisors K L]
    (e : Place K F ≃ Place K G) (f : F →ₐ[K] L) (g : G →ₐ[K] L)
    (hf : f.toRingHom.IsIntegral) (hg : g.toRingHom.IsIntegral)
    (hd : ∃ S : Set (Pic0 K G), S.Finite ∧ ∀ᶠ W : Place K L in cofinite,
      b (W.restrictAlong g hg) - b (e (W.restrictAlong f hf)) ∈ S) :
    ∀ᶠ W : Place K L in cofinite, e (W.restrictAlong f hf) = W.restrictAlong g hg := by
  obtain ⟨S, hS, hd⟩ := hd
  have h := hS.biUnion fun t _ => finite_left_places_of_abel_difference hgen q t
  have ha := e.injective.tendsto_cofinite.comp (tendsto_restrictAlong_cofinite f hf)
  filter_upwards [hd, ha.eventually h.eventually_cofinite_notMem] with W hmem hw
  by_contra hne
  exact hw (Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hmem, _, hne, rfl⟩⟩)

end AnabelianGeometry.FunctionField
