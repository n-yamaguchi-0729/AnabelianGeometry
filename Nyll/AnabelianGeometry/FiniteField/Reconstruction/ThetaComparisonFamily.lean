/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaRetainedFamily
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaCycleFamily
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelIndexedDimension

/-! # A constructible relation comparing the two full arrays of points -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open Constructible Constructible.DivisorFamily

universe u

variable {K F I A : Type u} [Field K] [Field F] [Algebra K F]
  [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K} {k : ℕ}
  [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]
  {t u : I → BlockCoordinates k → Place K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

private theorem alternativeDivisor_family (R : Place K F) (i b : Fin 3) (o : Omission k)
    (hu : ∀ a, PointFamily x (fun z => u z a)) (j : Fin 3) :
    DivisorFamily x (fun z => alternativeDivisor i b o (u z) j) :=
  ordered_divisor R (t := fun z r => u z (mainSlot i b o j (Fin.succ r)))
    (fun r => hu (mainSlot i b o j r.succ))

private theorem comparison_main_family (R : Place K F) (m : ℕ)
    (X : Fin 3 → Divisor K F) (P : Fin 3 → Place K F) (i b : Fin 3) (o : Omission k)
    (hu : ∀ a, PointFamily x (fun z => u z a)) (ht : ∀ a, PointFamily x (fun z => t z a))
    (j : Fin 3) :
    Family x (fun z => IsPrincipal (alternativeDivisor i b o (u z) j -
      mainClass m (mainOutput m X P (t z)) (alternativePoint i b o (u z))
        (auxiliaryPoint (u z)) j)) := by
  have ha := (DivisorFamily.const x (X j + pt[P j] - pt[P (j + 1)])).add
    ((auxiliary_sum R (Z := fun z => auxiliaryPoint (t z)) (fun d => ht (d, 0)) j).multiple m)
  have hq (l : Fin 3) := point R (hu (mainSlot i b o l 0))
  have hy := (auxiliary_sum R (Z := fun z => auxiliaryPoint (u z))
    (fun d => hu (d, 0)) j).multiple m
  exact ((alternativeDivisor_family R i b o hu j).sub
    (((ha.sub (hq j)).add (hq (j + 1))).sub hy)).principal R

/-- Every component of the comparison conditions is constructible. -/
theorem comparison_indexedRelation (R : Place K F) (m : ℕ)
    (X : Fin 3 → Divisor K F) (P : Fin 3 → Place K F) (i b : Fin 3) (o : Omission k) :
    (placeParameter R).indexedRelation (Comparison m X P i b o) := by
  intro J B _ _ y v s hv hs
  refine Family.inter (Family.all fun d => good_tuple R (t := fun z => cellTuple (s z) d)
    (fun a => hs (d, a))) (Family.inter ?_ (Family.inter ?_ (Family.inter ?_ ?_)))
  · exact Family.all fun j => (ordered_divisor R (t := fun z => blockPoints (s z) i b j)
      (fun a => hs (blockCell i b j a, 0))).ell_eq R 1
  · exact Family.all (comparison_main_family R m X P i b o (u := v) (t := s) hv hs)
  · exact Family.all fun d => (retained R (P d.1)
      (t := fun z => cellTuple (s z) d) (u := fun z => cellTuple (v z) d)
      (hv (mainSlot i b o d.1 0)) (fun a => hs (d, a)) (fun a => hv (d, a))
      (o d)).fixed_imp (Reserved i b d)
  · exact Family.all fun d => (cell_agreement R (P d.1)
      (t := fun z => cellTuple (s z) d) (u := fun z => cellTuple (v z) d)
      (hv (mainSlot i b o d.1 0)) (fun a => hs (d, a)) (fun a => hv (d, a))).fixed_imp
      (¬ Reserved i b d)

/-- The generic regularity wanted in the comparison array is constructible. -/
theorem regularComparison_family (R : Place K F) (W : Divisor K F)
    (i b : Fin 3) (o : Omission k) (hu : ∀ a, PointFamily x (fun z => u z a)) :
    Family x (fun z => RegularComparison W i b o (u z)) := by
  have hd := alternativeDivisor_family R i b o hu
  have hc := critical_cycle R W (D := fun z => alternativeDivisor i b o (u z))
    (P := fun z => alternativePoint i b o (u z)) hd (fun j => hu (mainSlot i b o j 0))
  refine (Family.all fun j => (hd j).reduced_star R).inter (hc.compl.inter ?_)
  exact Family.all fun d => (good_tuple R (t := fun z => cellTuple (u z) d)
    (fun a => hu (d, a))).fixed_imp (¬ Reserved i b d)

end AlgebraicCurve.Divisor.ThetaCycle
