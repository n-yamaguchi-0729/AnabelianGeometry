/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.IEqKerGraphOverMul
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.PullbackOfPoint
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulLeftCancel
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Comp

/-! # Representing ordered splittings of finite divisors -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Stacks.Morphisms

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

variable {C S T Y : Scheme.{u}} {f : C ⟶ S} {g : T ⟶ S} {y : Y ⟶ S} {r : ℕ}

/-- Incidence of a point with the family as an inequality on the original product. -/
lemma incidence (D : RelEffCartierDiv f r g)
    (q : Y ⟶ T) (hq : q ≫ g = y) (a : Y ⟶ C) (ha : a ≫ f = y) :
    (D.pullbackAlong q hq).I ≤ (graphOver f a ha).ker ↔
      D.I.subschemeι.ker ≤ (pullback.lift a q (ha.trans hq.symm)).ker := by
  have comp : graphOver f a ha ≫ mapOnProdOver f q hq = pullback.lift a q (ha.trans hq.symm) := by
    apply pullback.hom_ext <;> simp only [Category.assoc, mapOnProdOver_fst, graphOver_fst,
      mapOnProdOver_snd, graphOver_snd_assoc, pullback.lift_fst, pullback.lift_snd]
  change D.I.comap (mapOnProdOver f q hq) ≤ _ ↔ _
  rw [D.I.ker_subschemeι, ← comp, ← Scheme.IdealSheafData.map_ker,
    Scheme.IdealSheafData.le_map_iff_comap_le]

/-- Lift an incident point to the divisor subscheme. -/
noncomputable def liftOfLE (D : RelEffCartierDiv f r g)
    (q : Y ⟶ T) (hq : q ≫ g = y) (a : Y ⟶ C) (ha : a ≫ f = y)
    (h : (D.pullbackAlong q hq).I ≤ (graphOver f a ha).ker) : Y ⟶ D.I.subscheme :=
  IsClosedImmersion.lift _ _ ((incidence D q hq a ha).mp h)

@[reassoc (attr := simp)]
lemma liftOfLE_ι (D : RelEffCartierDiv f r g)
    (q : Y ⟶ T) (hq : q ≫ g = y) (a : Y ⟶ C) (ha : a ≫ f = y)
    (h : (D.pullbackAlong q hq).I ≤ (graphOver f a ha).ker) :
    D.liftOfLE q hq a ha h ≫ D.I.subschemeι = pullback.lift a q (ha.trans hq.symm) :=
  IsClosedImmersion.lift_fac _ _ ((incidence D q hq a ha).mp h)

theorem pullbackAlong_I_le_ker_graphOver_iff (D : RelEffCartierDiv f r g)
    (q : Y ⟶ T) (hq : q ≫ g = y) (a : Y ⟶ C) (ha : a ≫ f = y) :
    (D.pullbackAlong q hq).I ≤ (graphOver f a ha).ker ↔
      ∃ z : Y ⟶ D.I.subscheme, z ≫ D.I.subschemeι = pullback.lift a q (ha.trans hq.symm) := by
  refine ⟨fun h => ⟨_, D.liftOfLE_ι q hq a ha h⟩, ?_⟩
  rintro ⟨z, eq⟩
  apply (incidence D q hq a ha).mpr
  rw [← eq]
  exact Scheme.Hom.le_ker_comp _ _

/-- The rank and universal property suffice. Surjectivity follows from the rank. -/
private structure DivisorOrdering (D : RelEffCartierDiv f r g) where
  P : Scheme.{u}
  p : P ⟶ T
  rank : IsFiniteLocallyFreeOfRank p r.factorial
  base : P ⟶ S
  compatible : p ≫ g = base
  points : Fin r → (P ⟶ C)
  over : ∀ i, points i ≫ f = base
  product : (D.pullbackAlong p compatible).I = prodKerGraph f points over
  represents : ∀ {Y : Scheme.{u}} {y : Y ⟶ S} (q : Y ⟶ T) (hq : q ≫ g = y)
    (a : Fin r → (Y ⟶ C)) (ha : ∀ i, a i ≫ f = y),
    (D.pullbackAlong q hq).I = prodKerGraph f a ha →
    ∃! u : Y ⟶ P, u ≫ p = q ∧ ∀ i, u ≫ points i = a i

variable [IsSeparated f] [SmoothOfRelativeDimension 1 f]

omit [SmoothOfRelativeDimension 1 f] in
/-- The residual equation commutes with every change of parameters. -/
private theorem residualEquation (D : RelEffCartierDiv f (r + 1) g)
    {Z : Scheme.{u}} (p : Z ⟶ T) (a : Z ⟶ C) (ha : a ≫ f = p ≫ g)
    (E : RelEffCartierDiv f r (p ≫ g))
    (eq : (D.pullbackAlong p rfl).I = (graphOver f a ha).ker * E.I)
    (z : Y ⟶ Z) (hz : z ≫ p ≫ g = y)
    (q : Y ⟶ T) (hq : q ≫ g = y) (b : Y ⟶ C) (hb : b ≫ f = y)
    (left : z ≫ p = q) (right : z ≫ a = b) :
    (D.pullbackAlong q hq).I = (graphOver f b hb).ker * (E.pullbackAlong z hz).I := by
  subst q b
  rw [← D.pullbackAlong_comp p rfl z hz]
  change (D.pullbackAlong p rfl).I.comap (mapOnProdOver f z hz) = _
  rw [eq, Stacks.IdealSheaf.comap_mul]
  have graph := congrArg RelEffCartierDiv.I (pullbackAlong_ofPoint f a ha z hz)
  change (graphOver f a ha).ker.comap (mapOnProdOver f z hz) = _ at graph
  rw [graph, ofPoint_I]
  rfl

private theorem orderingExists (D : RelEffCartierDiv f r g) : Nonempty (DivisorOrdering D) := by
  induction r generalizing T with
  | zero =>
    have rank := isFiniteLocallyFreeOfRank_one_of_isIso (𝟙 T)
    refine ⟨⟨T, 𝟙 T, rank, g, Category.id_comp _, Fin.elim0, fun i => i.elim0, ?_, ?_⟩⟩
    · rw [I_eq_top_of_degree_zero, prodKerGraph_zero]
    · intro Y y q hq a ha _
      exact ⟨q, ⟨Category.comp_id _, fun i => i.elim0⟩,
        fun u hu => (Category.comp_id u).symm.trans hu.1⟩
  | succ n ih =>
    let j := D.I.subschemeι
    let p := j ≫ pullback.snd f g
    let a := j ≫ pullback.fst f g
    have over : a ≫ f = p ≫ g := by
      unfold a p
      rw [Category.assoc, pullback.condition, Category.assoc]
    have member : (D.pullbackAlong p rfl).I ≤ (graphOver f a over).ker := by
      apply (D.pullbackAlong_I_le_ker_graphOver_iff p rfl a over).mpr
      refine ⟨𝟙 _, ?_⟩
      rw [Category.id_comp]
      apply pullback.hom_ext
      · exact (pullback.lift_fst _ _ _).symm
      · exact (pullback.lift_snd _ _ _).symm
    obtain ⟨E, eq⟩ := (D.pullbackAlong p rfl).exists_I_eq_ker_graphOver_mul a over member
    obtain ⟨O⟩ := ih E
    have rank : IsFiniteLocallyFreeOfRank (O.p ≫ p) (n + 1).factorial := by
      have := O.rank
      have : IsFiniteLocallyFreeOfRank p (n + 1) := D.finiteLocallyFreeOfRank
      rw [Nat.factorial_succ, Nat.mul_comm]
      exact isFiniteLocallyFreeOfRank_comp O.p p _ _
    let b : Fin (n + 1) → (O.P ⟶ C) := Fin.cons (O.p ≫ a) O.points
    have hp : (O.p ≫ p) ≫ g = O.base := (Category.assoc _ _ _).trans O.compatible
    have hb : ∀ i, b i ≫ f = O.base := by
      refine Fin.cases ?_ (fun i => ?_)
      · change (O.p ≫ a) ≫ f = _
        exact (Category.assoc _ _ _).trans ((congrArg (O.p ≫ ·) over).trans O.compatible)
      · exact O.over i
    refine ⟨⟨O.P, O.p ≫ p, rank, O.base, hp, b, hb, ?_, ?_⟩⟩
    · rw [prodKerGraph_succ]
      refine (residualEquation D p a over E eq O.p O.compatible
        _ hp _ (hb 0) rfl rfl).trans ?_
      exact congrArg ((graphOver f (b 0) (hb 0)).ker * ·) O.product
    · intro Y y q hq v hv split
      rw [prodKerGraph_succ] at split
      have le : (D.pullbackAlong q hq).I ≤ (graphOver f (v 0) (hv 0)).ker :=
        split.trans_le (mul_le_of_le_one_right bot_le le_top)
      let z := D.liftOfLE q hq (v 0) (hv 0) le
      have first : z ≫ a = v 0 := by
        unfold a
        rw [← Category.assoc, show z ≫ j = _ from D.liftOfLE_ι q hq (v 0) (hv 0) le,
          pullback.lift_fst]
      have base : z ≫ p = q := by
        unfold p
        rw [← Category.assoc, show z ≫ j = _ from D.liftOfLE_ι q hq (v 0) (hv 0) le,
          pullback.lift_snd]
      have hz : z ≫ p ≫ g = y := by rw [← Category.assoc, base, hq]
      have cancel : (graphOver f (v 0) (hv 0)).ker.IsInvertible :=
        (ofPoint f (v 0) (hv 0)).isInvertible_I
      have tailEq := cancel.mul_left_cancel
        ((residualEquation D p a over E eq z hz q hq _ (hv 0) base first).symm.trans split)
      obtain ⟨u, ⟨uz, tail⟩, uniq⟩ :=
        O.represents z hz (fun i => v i.succ) (fun i => hv i.succ) tailEq
      refine ⟨u, ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) uz).trans base), ?_⟩, ?_⟩
      · refine Fin.cases ?_ (fun i => tail i)
        exact (Category.assoc u O.p a).symm.trans ((congrArg (· ≫ a) uz).trans first)
      · intro w hw
        apply uniq
        refine ⟨?_, fun i => hw.2 i.succ⟩
        apply (cancel_mono j).mp
        apply pullback.hom_ext
        · simp only [Category.assoc]
          exact (hw.2 0).trans first.symm
        · simp only [Category.assoc]
          exact hw.1.trans base.symm

theorem exists_split
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    {r : ℕ} {T : Scheme.{u}} {g : T ⟶ S} (D : RelEffCartierDiv f r g) :
    ∃ (P : Scheme.{u}) (gP : P ⟶ S) (p : P ⟶ T) (hp : p ≫ g = gP)
      (b : Fin r → (P ⟶ 𝒞)) (hb : ∀ i, b i ≫ f = gP),
      IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
      (∀ t : T, p.finrank t = r.factorial) ∧
      (D.pullbackAlong p hp).I = prodKerGraph f b hb ∧
      ∀ ⦃T' : Scheme.{u}⦄ (g' : T' ⟶ S) (q : T' ⟶ T) (hq : q ≫ g = g')
        (b' : Fin r → (T' ⟶ 𝒞)) (hb' : ∀ i, b' i ≫ f = g'),
        (D.pullbackAlong q hq).I = prodKerGraph f b' hb' →
        ∃! u : T' ⟶ P, u ≫ p = q ∧ ∀ i, u ≫ b i = b' i := by
  obtain ⟨O⟩ := orderingExists D
  have := O.rank
  obtain ⟨fin, flat, fp⟩ :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation O.p).mp
      (IsFiniteLocallyFreeOfRank.isFiniteLocallyFree O.p r.factorial)
  have rank := (isFiniteLocallyFreeOfRank_iff_forall_finrank_eq O.p _).mp O.rank
  have onto : Surjective O.p := (Scheme.Hom.one_le_finrank_iff_surjective O.p).mp
    (fun t => (Nat.factorial_pos r).trans_eq (rank t).symm)
  exact ⟨O.P, O.base, O.p, O.compatible, O.points, O.over, fin, flat, fp, onto, rank, O.product,
    fun _ _ q hq => O.represents q hq⟩

end AlgebraicGeometry.RelEffCartierDiv
