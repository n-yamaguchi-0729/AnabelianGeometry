/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaCoprimeScalars
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaCoprimeOrbit
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTranslate
public import Nyll.AlgebraicCurves.Models.ConstantExtension.FunctionPeriod

/-! # Simultaneous choice of a moving pair and a Frobenius power -/

public section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits

namespace AlgebraicCurve.CurveModel

open Divisor.ThetaCycle

universe u

variable {k K F : Type u} [Field k] [Finite k] [Field K] [IsAlgClosed K]
  [Algebra k K] [Algebra.IsAlgebraic k K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Algebra.EssFiniteType K F]
  (M : CurveModel K F) {C : Scheme.{u}} (c : C ⟶ Spec (.of k))
  [LocallyOfFiniteType c] [IsSeparated c]
  (e : M.C ≅ pullback c (specMap k K))
  (he : e.hom ≫ pullback.snd c (specMap k K) = M.toBase) {p : ℕ}

attribute [local instance] SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup

local notation "σ" => FiniteField.frobeniusAlgEquivOfAlgebraic k K
local notation "φ" => M.constantSemilinearAction c e he σ

include he in
/-- After a finite change of constants, the Frobenius fixes all p-torsion
and moves a point of orbit length prime to p outside a prescribed finite set. -/
theorem exists_moving_coprime_place (hp : p.Prime) (R : Place K F)
    {S : Set (Place K F)} (hs : S.Finite) :
    ∃ (g : SemilinearAut K F) (P : Place K F) (n : ℕ),
      (∀ z : Pic K F, p • z = 0 → g • z = z) ∧ p.Coprime n ∧ g ^ n • P = P ∧
      g • P ≠ P ∧ P ∉ S ∧ g • P ∉ S := by
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨d, f, hd, hf⟩ := exists_coprime_pencil hp R
  have hplace (P) := M.exists_constantFrobenius_place_period c e he P
  obtain ⟨r₁, hr₁, ht⟩ := exists_common_period φ
    (M.exists_constantFrobenius_picard_period c e he)
    (Divisor.finite_pic_multiplication_fiber (K := K) (F := F) p hp.ne_zero 0)
  obtain ⟨r₂, hr₂, hv⟩ := exists_common_period φ hplace (hs.insert R)
  obtain ⟨r₃, hr₃, hw⟩ := M.exists_constantFrobenius_function_period c e he f
  let r := r₁ * r₂ * r₃
  have hr : r ≠ 0 := mul_ne_zero (mul_ne_zero hr₁ hr₂) hr₃
  let g := φ ^ r
  have hvt (Q) (hq : Q ∈ insert R S) : g • Q = Q :=
    fixed_of_period_dvd (hv Q hq) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hgf : g • f = f := fixed_of_period_dvd hw (dvd_mul_left _ _)
  obtain ⟨a, n, -, hn, hna, ha⟩ :=
    exists_moving_coprime_scalar k K hp hr (B := fun _ => True) (Filter.Eventually.of_forall
      fun _ => trivial)
  have hbase (i : ℕ) : SemilinearAut.baseAut (φ ^ i) a = (σ ^ i) a := by
    rw [← map_pow, M.constantSemilinearAction_baseAut]
    rfl
  have ha' : SemilinearAut.baseAut g a ≠ a := (hbase r).trans_ne ha
  have hna' : SemilinearAut.baseAut (g ^ n) a = a := by
    rw [show g ^ n = φ ^ (r * n) from (pow_mul _ _ _).symm, hbase, hna]
  have hg (P : Place K F) : ∃ l : ℕ, l ≠ 0 ∧ g ^ l • P = P := by
    obtain ⟨l, hl, h⟩ := hplace P
    refine ⟨l, hl, ?_⟩
    rw [show g ^ l = φ ^ (r * l) from (pow_mul _ _ _).symm]
    exact fixed_of_period_dvd h (dvd_mul_left _ _)
  obtain ⟨P, m, hm, hP, hne⟩ := exists_coprime_place_orbit hp g hg
    (hvt R (Set.mem_insert _ _)) hgf ha' hn hna' hd (hf a)
  refine ⟨g, P, m, fun z hz => ?_, hm, hP, hne, ?_, ?_⟩
  · exact fixed_of_period_dvd (ht z hz) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · exact fun h => hne (hvt P (Set.mem_insert_of_mem _ h))
  · exact fun h => hne (MulAction.injective g (hvt _ (Set.mem_insert_of_mem _ h)))

end AlgebraicCurve.CurveModel
