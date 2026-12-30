/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Sites.Pretopology
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Tactic.Set
public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Sober
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
public import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover

import Nyll.SchemeTheory.Divisors.EtaleIrreducibleComponents

/-! # Descent of a difference map defined near the diagonal -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

/-- In the first projection fibre, one can move the second coordinate
to any generalization in the base fibre without leaving a neighborhood. -/
private theorem diagonalLift {T B : Scheme.{u}} (t : T ⟶ B)
    {x y : T} (eq : t y = t x) (sp : y ⤳ x) :
    ∃ z : ↥(Limits.pullback t t), z ⤳ pullback.diagonal t x ∧
      pullback.fst t t z = x ∧ pullback.snd t t z = y := by
  let p := pullback.fst t t
  let q := pullback.snd t t
  let a := p.fiberι x
  let b := t.fiberι (t x)
  let u : p.fiber x ⟶ t.fiber (t x) := pullback.map _ _ _ _ q (Spec.map (t.residueFieldMap x)) t
    (pullback.condition (f := t) (g := t))
    (t.SpecMap_residueFieldMap_fromSpecResidueField x).symm
  have sq : IsPullback u (p.fiberToSpecResidueField x) (t.fiberToSpecResidueField (t x))
      (Spec.map (t.residueFieldMap x)) :=
    isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback t t).flip x
  have : Flat (Spec.map (t.residueFieldMap x)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    unfold RingHom.Flat
    let := (t.residueFieldMap x).hom.toAlgebra
    infer_instance
  have : Flat u := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  have proj : u ≫ b = a ≫ q := pullback.lift_fst _ _ _
  have diag : pullback.diagonal t x ∈ Set.range a := by
    rw [Scheme.Hom.range_fiberι]
    change (pullback.diagonal t ≫ pullback.fst t t) x = x
    exact congrArg (fun m : T ⟶ T => m x) (pullback.diagonal_fst t)
  obtain ⟨w, hw⟩ := diag
  obtain ⟨v, hv⟩ : y ∈ Set.range b := by
    rw [Scheme.Hom.range_fiberι]
    exact eq
  have leg (z : p.fiber x) : b (u z) = q (a z) :=
    congrArg (fun m : p.fiber x ⟶ T => m z) proj
  have lifts : v ⤳ u w := by
    rw [← (IsPreimmersion.isEmbedding b).isInducing.specializes_iff, hv, leg, hw]
    change y ⤳ (pullback.diagonal t ≫ pullback.snd t t) x
    rw [pullback.diagonal_snd]
    exact sp
  obtain ⟨z, hz, hz'⟩ := Flat.generalizingMap u lifts
  refine ⟨a z, hw ▸ hz.map a.continuous, ?_, (leg z).symm.trans ((congrArg b hz').trans hv)⟩
  have h : a z ∈ Set.range a := ⟨z, rfl⟩
  rw [Scheme.Hom.range_fiberι] at h
  exact h

/-- Descent along a smooth cover can be checked over a dense open if the
source of the kernel pair is reduced and the target is separated. -/
private theorem descendOnDense {A T B Z : Scheme.{u}} {f : A ⟶ B} [IsSeparated f]
    [IsReduced B] [IsLocallyNoetherian B] (t : T ⟶ B) [Smooth t]
    (V : T.Opens) (dense : Dense (V : Set T)) (v : SchemeHomOver (V.ι ≫ t) f)
    (p : Z ⟶ T) [Smooth p] [Surjective p] (r : SchemeHomOver (p ≫ t) f)
    (recovers : ∀ {Y : Scheme.{u}} (s : Y ⟶ Z) (b : Y ⟶ ↑V), s ≫ p = b ≫ V.ι →
      s ≫ r.val = b ≫ v.val) : ∃ φ : SchemeHomOver t f, V.ι ≫ φ.val = v.val := by
  let q := pullback.fst p p ≫ p
  have : Smooth q := inferInstance
  let U := q ⁻¹ᵁ V
  have : IsReduced (pullback p p) := isReduced_of_smooth_of_isReduced (q ≫ t)
  have : IsDominant U.ι := AlgebraicGeometry.Opens.isDominant_ι (dense.preimage q.isOpenMap)
  have equal : pullback.fst p p ≫ r.val = pullback.snd p p ≫ r.val := by
    refine ext_of_isDominant_of_isSeparated f ?_ U.ι ?_
    · rw [Category.assoc, Category.assoc, r.property, pullback.condition_assoc]
    · let b := q.resLE V U le_rfl
      have hb : b ≫ V.ι = U.ι ≫ q := Scheme.Hom.resLE_comp_ι _ _
      rw [← Category.assoc, ← Category.assoc]
      refine (recovers (U.ι ≫ pullback.fst p p) b
        ((Category.assoc _ _ _).trans hb.symm)).trans
        (recovers (U.ι ≫ pullback.snd p p) b ?_).symm
      rw [Category.assoc, hb, ← pullback.condition]
  have cond : ∀ {Y : Scheme.{u}} (a b : Y ⟶ Z), a ≫ p = b ≫ p → a ≫ r.val = b ≫ r.val := by
    intro Y a b h
    simpa only [← Category.assoc, pullback.lift_fst, pullback.lift_snd] using
      congrArg (fun g => pullback.lift a b h ≫ g) equal
  let l := EffectiveEpi.desc p r.val cond
  have fac : p ≫ l = r.val := EffectiveEpi.fac p r.val cond
  have hOver : l ≫ f = t := by
    apply (cancel_epi p).mp
    rw [← Category.assoc, fac, r.property]
  refine ⟨⟨l, hOver⟩, ?_⟩
  apply (cancel_epi (pullback.snd p V.ι)).mp
  change pullback.snd p V.ι ≫ V.ι ≫ l = _
  rw [← pullback.condition_assoc, fac]
  exact recovers _ _ pullback.condition

theorem exists_extension_of_diagonal_difference_extension_of_fibrewise_generalization
    (k : Type u) [CommRing k] [IsReduced (Spec (.of k))] [IsLocallyNoetherian (Spec (.of k))]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : ∀ x : T, ∃ y : T, y ∈ V ∧ t y = t x ∧ y ⤳ x)
    (v : SchemeHomOver (V.ι ≫ t) f)
    (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f)
    (hd : (∀ x : T, (pullback.diagonal t).base x ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.val, by rw [Category.assoc, d.property]⟩
            ⟨c ≫ v.val, by rw [Category.assoc, v.property, ← Category.assoc, ← hc, Category.assoc,
              Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.val, by rw [Category.assoc, v.property, ← Category.assoc, ← hb, Category.assoc,
            Category.assoc]⟩)) :
    ∃ φ : SchemeHomOver t f, V.ι ≫ φ.val = v.val := by
  let Z := W ⊓ (pullback.snd t t ⁻¹ᵁ V)
  let p := Z.ι ≫ pullback.fst t t
  have : Smooth p := inferInstance
  let a := (pullback t t).homOfLE (show Z ≤ W from inf_le_left)
  let c := (pullback.snd t t).resLE V Z inf_le_right
  have ha : a ≫ W.ι = Z.ι := Scheme.homOfLE_ι _ _
  have hc : c ≫ V.ι = Z.ι ≫ pullback.snd t t := Scheme.Hom.resLE_comp_ι _ _
  have dense : Dense (V : Set T) := by
    intro x
    obtain ⟨y, hy, _, sp⟩ := hV x
    exact closure_mono (Set.singleton_subset_iff.mpr hy) (specializes_iff_mem_closure.mp sp)
  have : Surjective p := by
    constructor
    intro x
    obtain ⟨y, hy, eq, sp⟩ := hV x
    obtain ⟨z, hz, left, right⟩ := diagonalLift t eq sp
    exact ⟨⟨z, hz.mem_open W.isOpen (hd.1 x), show pullback.snd t t z ∈ V from right.symm ▸ hy⟩,
      left⟩
  let u : SchemeHomOver (p ≫ t) f := ⟨a ≫ d.val, by
    rw [Category.assoc, d.property, ← Category.assoc, ha, ← Category.assoc]⟩
  let w : SchemeHomOver (p ≫ t) f := ⟨c ≫ v.val, by
    rw [Category.assoc, v.property, ← Category.assoc, hc, Category.assoc,
      ← pullback.condition, ← Category.assoc]⟩
  refine descendOnDense t V dense v p (G.mul _ u w) ?_
  intro Y s b hb
  have left : (s ≫ a) ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι := by
    rw [Category.assoc, ← Category.assoc a, ha]
    exact hb
  have right : (s ≫ a) ≫ W.ι ≫ pullback.snd t t = (s ≫ c) ≫ V.ι := by
    rw [Category.assoc, ← Category.assoc a, ha, Category.assoc s c, hc]
  have natural := congrArg Subtype.val (G.mul_natural _ _ s rfl u w)
  have recovery := congrArg Subtype.val (hd.2 Y (s ≫ a) b (s ≫ c) left right)
  refine natural.trans (Eq.trans ?_ recovery)
  exact G.mul_val_congr (Category.assoc s a d.val).symm
    (Category.assoc s c v.val).symm

theorem exists_extension_of_diagonal_difference_extension_of_dense
    (k : Type u) [Field k]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : Dense (V : Set T))
    (v : SchemeHomOver (V.ι ≫ t) f)
    (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f)
    (hd : (∀ x : T, (pullback.diagonal t).base x ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.val, by rw [Category.assoc, d.property]⟩
            ⟨c ≫ v.val, by rw [Category.assoc, v.property, ← Category.assoc, ← hc, Category.assoc,
              Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.val, by rw [Category.assoc, v.property, ← Category.assoc, ← hb, Category.assoc,
            Category.assoc]⟩)) :
    ∃ φ : SchemeHomOver t f, V.ι ≫ φ.val = v.val := by
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  refine exists_extension_of_diagonal_difference_extension_of_fibrewise_generalization
    k G t V ?_ v W d hd
  intro x
  have op := Scheme.isOpen_irreducibleComponent_of_isDomain_stalk T
    (fun y => (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field t y).1)
    _ (irreducibleComponent_mem_irreducibleComponents x)
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober
    (isIrreducible_irreducibleComponent (x := x)) isClosed_irreducibleComponent
  refine ⟨ξ, (hξ.mem_open_set_iff V.isOpen).mpr ?_, Subsingleton.elim _ _,
    hξ.specializes mem_irreducibleComponent⟩
  exact hV.inter_open_nonempty _ op ⟨x, mem_irreducibleComponent⟩

end GoodReductionJacobian.RelativeGroupLaw
