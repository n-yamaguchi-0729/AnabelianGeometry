/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaComparisonFamily
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaFiniteComparison
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaGeneralMain

/-! # General source coordinates exclude singular competing arrays -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open Filter Constructible

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [IsCurveOver K F] [Algebra.EssFiniteType K F] {k m : ℕ} {W : Divisor K F}

/-- Every cell of a general array is good. -/
theorem eventually_all_cells_good (p : Place K F) (hk : k + 2 = genusFF K F) :
    ∀ᶠ t : BlockCoordinates k → Place K F in indexedCofinite _,
      ∀ d, GoodTuple (cellTuple t d) := by
  apply eventually_all.mpr
  intro d
  let f : Fin (k + 2) → BlockCoordinates k := fun a => (d, a)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  exact eventually_indexed_subtuple p f hf (p := GoodTuple)
    (fun u hu => DivisorFamily.good_tuple p (t := u) hu) (eventually_goodTuple p hk)

/-- In the comparison coordinates the competing main data are general and
so is each complete auxiliary tuple outside the reserved block. -/
theorem eventually_regular_comparison (p : Place K F) (hw : IsCanonicalClass W)
    (hk : k + 2 = genusFF K F) (i b : Fin 3) (o : Omission k) :
    ∀ᶠ u in indexedCofinite (BlockCoordinates k), RegularComparison W i b o u := by
  let a := fun j => mainSlot i b o j 0
  let f := fun j (r : Fin (k + 1)) => mainSlot i b o j r.succ
  have hi (j l : Fin 3) (x y : Fin (k + 2))
      (h : mainSlot i b o j x = mainSlot i b o l y) : j = l ∧ x = y := by
    have he : (j, x) = (l, y) := mainSlot_injective i b o h
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  have ha : Function.Injective a := fun j l h => (hi j l 0 0 h).1
  have hf (j) : Function.Injective (f j) := fun x y h =>
    Fin.succ_injective _ (hi j j x.succ y.succ h).2
  have hd (j l r) : f j r ≠ a l := fun h =>
    Fin.succ_ne_zero r (hi j l r.succ 0 h).2
  have he (r) : f 0 r ≠ f 2 0 := fun h =>
    (by decide : (0 : Fin 3) ≠ 2) (hi 0 2 _ _ h).1
  filter_upwards [eventually_main_transverse p hw hk a f ha hf hd he,
    eventually_all_cells_good p hk] with u hm hc
  exact ⟨hm.1, hm.2, fun d _ => hc d⟩

/-- A constructible comparison with finite fibers and equal numbers of
coordinates carries the generic regularity test back to the source. -/
theorem eventually_all_comparisons_regular (p : Place K F) (hw : IsCanonicalClass W)
    (hk : k + 2 = genusFF K F) (hm : m ≠ 0)
    (X : Fin 3 → Divisor K F) (P : Fin 3 → Place K F) :
    ∀ᶠ t : BlockCoordinates k → Place K F in indexedCofinite _,
      ∀ (i b : Fin 3) (o : Omission k) u,
        Comparison m X P i b o u t → RegularComparison W i b o u := by
  have : Infinite (Place K F) := IsCurveOver.infinite_places p
  refine eventually_all.mpr fun i => eventually_all.mpr fun b => eventually_all.mpr fun o => ?_
  let r := fun u t => Comparison m X P i b o u t ∧ ¬ RegularComparison W i b o u
  have hr : (placeParameter p).indexedRelation r := by
    intro I A _ _ x u t hu ht
    exact ((comparison_indexedRelation p m X P i b o) u t hu ht).inter
      (regularComparison_family p W i b o (u := u) hu).compl
  have hf (u) : {t | r u t}.Finite :=
    (finite_comparison p hk hm X P i b o u).subset fun _ h => h.1
  have hg : ∀ᶠ u in indexedCofinite (BlockCoordinates k), ¬∃ t, r u t :=
    (eventually_regular_comparison p hw hk i b o).mono fun _ h ⟨_, _, hn⟩ => hn h
  refine ((placeParameter p).avoid_indexed_image rfl hr hf hg).mono ?_
  intro t ht u hu
  exact of_not_not fun hn => ht ⟨u, hu, hn⟩

end AlgebraicCurve.Divisor.ThetaCycle
