/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.SplitIfs
public import Lean.Elab.Tactic.Omega

import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Fintype.BigOperators
import StacksFrontier.Topology.Sheaves.Cohomology.Cech.AlternatingProjection

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.OrderedChartIndexing

/-! # The Stacks Laurent differential in homogeneous coordinates -/

@[expose] public section

noncomputable section

universe u

open Finset Function
open Stacks.ProjectiveSpace.Cohomology

/-- Contributions that depend only on the unordered pair of omitted vertices cancel in the
alternating double sum. -/
theorem Fin.alternating_sum_two_faces {R A : Type*} [Ring R] [AddCommGroup A] [Module R A]
    {n : ℕ} (c : Fin (n + 2) → Fin (n + 1) → A)
    (hface : ∀ i j, c (i.succAbove j) (j.predAbove i) = c i j) :
    (∑ i : Fin (n + 2), ∑ j : Fin (n + 1),
      (((-1 : R) ^ (i : ℕ)) * ((-1 : R) ^ (j : ℕ))) • c i j) = 0 := by
  cases n with
  | zero =>
    have h := hface 0 0
    rw [Fin.succAbove_zero_apply, Fin.succ_zero_eq_one, Fin.predAbove_right_zero] at h
    rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      mul_one, one_smul, neg_smul, h, add_neg_cancel]
  | succ n =>
    simpa only [Fintype.sum_prod_type, ← Int.cast_smul_eq_zsmul R, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one] using
      (sum_neg_one_pow_smul_eq_zero_of_succAbove_predAbove (p := n) c
        (fun i j => (hface i j).symm))

namespace ProjSpaceCech

/-- Bundle the kernel at zero and the quotient of cocycles in each positive
degree once, for the Laurent and graded section complexes alike. -/
def cohomologyModule {R : Type u} [CommRing R] {A : ℕ → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] (δ : ∀ i, A i →ₗ[R] A (i + 1)) :
    ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R ↥(LinearMap.ker (δ 0))
  | i + 1 =>
    let cycles := LinearMap.ker (δ (i + 1))
    ModuleCat.of R (↥cycles ⧸ (LinearMap.range (δ i)).comap cycles.subtype)

section

variable (n : ℕ)

/-- Integer exponents of a Laurent monomial in the homogeneous coordinates. -/
abbrev Twist.MonExp := Fin (n + 1) → ℤ

/-- Coordinates with negative exponent. -/
def Twist.negSupp (a : Twist.MonExp n) : Finset (Fin (n + 1)) :=
  {j | a j < 0}

theorem Twist.mem_negSupp {a : Twist.MonExp n} {j : Fin (n + 1)} :
    j ∈ Twist.negSupp n a ↔ a j < 0 :=
  mem_filter.trans (and_iff_right (mem_univ j))

/-- Monomials in the Stacks chart with the coordinates in I inverted. -/
def Twist.Mon (d : ℤ) (I : Finset (Fin (n + 1))) : Type :=
  ↥(laurentMonomials n d I)

instance Twist.Mon.instDecidableEq (d : ℤ) (I : Finset (Fin (n + 1))) :
    DecidableEq (Twist.Mon n d I) := Classical.decEq _

/-- Allow poles along the larger set of coordinates. -/
def Twist.Mon.incl (d : ℤ) {I J : Finset (Fin (n + 1))} (hIJ : I ⊆ J) :
    Twist.Mon n d I → Twist.Mon n d J :=
  Set.inclusion (laurentMonomials_mono (Finset.coe_subset.mpr hIJ))

theorem Twist.Mon.incl_injective (d : ℤ) {I J : Finset (Fin (n + 1))}
    (hIJ : I ⊆ J) : Function.Injective (Twist.Mon.incl n d hIJ) :=
  Set.inclusion_injective (laurentMonomials_mono (Finset.coe_subset.mpr hIJ))

/-- Finite linear combinations of admissible Laurent monomials. -/
abbrev Twist.Sec (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (I : Finset (Fin (n + 1))) := Twist.Mon n d I →₀ R

/-- An ordered tuple indexing a chart intersection. -/
def Idx (i : ℕ) := OrdTuple n i

instance Idx.instFintype (i : ℕ) : Fintype (Idx n i) := Subtype.fintype _

instance Idx.instDecidableEq (i : ℕ) : DecidableEq (Idx n i) := Classical.decEq _

/-- The set of charts in the tuple. -/
def Idx.img {i : ℕ} (s : Idx n i) := univ.image s.val

theorem Idx.card_img {i : ℕ} (s : Idx n i) : (Idx.img n s).card = i + 1 :=
  card_image_univ_of_strictMono s.property

/-- Omit the specified chart from the tuple. -/
def Idx.face {i : ℕ} (s : Idx n (i + 1)) (j : Fin (i + 2)) : Idx n i :=
  ⟨s.val ∘ j.succAbove, s.property.comp (Fin.strictMono_succAbove j)⟩

theorem Idx.img_face_subset {i : ℕ} (s : Idx n (i + 1)) (j : Fin (i + 2)) :
    Idx.img n (Idx.face n s j) ⊆ Idx.img n s := by
  apply Finset.coe_subset.mp
  simp only [Idx.img, coe_image_univ_eq_range]
  rintro _ ⟨a, rfl⟩
  exact ⟨j.succAbove a, rfl⟩

/-- The two ways to omit the same pair of coordinates give the same composite restriction. -/
theorem Idx.doubleFace_restrict_eq {P : Finset (Fin (n + 1)) → Type*}
    (res : ∀ {I J}, I ⊆ J → P I → P J)
    (hcomp : ∀ {I J L} (hIJ : I ⊆ J) (hJL : J ⊆ L) (x : P I),
      res hJL (res hIJ x) = res (hIJ.trans hJL) x)
    {i : ℕ} (s : Idx n (i + 2)) (c : ∀ t : Idx n i, P (Idx.img n t))
    (a : Fin (i + 3)) (b : Fin (i + 2)) :
    res (Idx.img_face_subset n s (a.succAbove b))
        (res (Idx.img_face_subset n (Idx.face n s (a.succAbove b)) (b.predAbove a))
          (c (Idx.face n (Idx.face n s (a.succAbove b)) (b.predAbove a)))) =
      res (Idx.img_face_subset n s a)
        (res (Idx.img_face_subset n (Idx.face n s a) b) (c (Idx.face n (Idx.face n s a) b))) := by
  let eval (t : {w : Idx n i // Idx.img n w ⊆ Idx.img n s}) :=
    res t.property (c t.val)
  have same (t u : Idx n i) (ht : Idx.img n t ⊆ Idx.img n s)
      (hu : Idx.img n u ⊆ Idx.img n s) (e : t.val = u.val) :
      res ht (c t) = res hu (c u) :=
    congrArg eval (show (⟨t, ht⟩ : {w : Idx n i // Idx.img n w ⊆ Idx.img n s}) = ⟨u, hu⟩
      from Subtype.ext (Subtype.ext e))
  rw [hcomp, hcomp]
  refine same _ _ _ _ (funext fun k => ?_)
  exact congrArg s.val (Fin.succAbove_succAbove_succAbove_predAbove a b k)

theorem Idx.isEmpty_of_lt {i : ℕ} (hi : n < i) : IsEmpty (Idx n i) := by
  refine ⟨fun s => ?_⟩
  have h := Finset.card_le_univ (Idx.img n s)
  rw [Idx.card_img, Fintype.card_fin] at h
  exact hi.not_ge (Nat.le_of_succ_le_succ h)

end

namespace Twist
section

variable (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)

/-- Cochains of the twist on the ordered standard cover. -/
abbrev cochain (i : ℕ) := ∀ s : Idx n i, Sec R n d (Idx.img n s)

instance cochain.instAddCommGroup (i : ℕ) : AddCommGroup (cochain R n d i) :=
  inferInstanceAs (AddCommGroup (∀ s : Idx n i, Sec R n d (Idx.img n s)))

instance cochain.instModule (i : ℕ) : Module R (cochain R n d i) :=
  inferInstanceAs (Module R (∀ s : Idx n i, Sec R n d (Idx.img n s)))

theorem cochain_subsingleton_of_lt {i : ℕ} (hi : n < i) :
    Subsingleton (cochain R n d i) := by
  have := Idx.isEmpty_of_lt n hi
  exact ⟨fun _ _ => funext fun j => isEmptyElim j⟩

/-- Restriction from a face to the full intersection. -/
def faceRes {i : ℕ} (s : Idx n (i + 1)) (j : Fin (i + 2)) :
    Sec R n d (Idx.img n (Idx.face n s j)) →ₗ[R] Sec R n d (Idx.img n s) :=
  Finsupp.lmapDomain R R (Mon.incl n d (Idx.img_face_subset n s j))

variable {n}

/-- Identify monomial coefficients with Laurent sections on a chart intersection. -/
def chartCoordinates (I : Finset (Fin (n + 1))) (S : Set (Fin (n + 1)))
    (h : (I : Set _) = S) : Sec R n d I ≃ₗ[R] twistChart R n d S := by
  let val : Mon n d I → MonExp n := fun a => a.val
  have range := Finsupp.lmapDomain_supported R R val Set.univ
  have support : Set.range val = laurentMonomials n d S := by
    subst S
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      exact b.property
    · exact fun ha => ⟨⟨a, ha⟩, rfl⟩
  rw [Finsupp.supported_univ, Submodule.map_top, Set.image_univ, support] at range
  exact (LinearEquiv.ofInjective (Finsupp.lmapDomain R R val)
    (Finsupp.mapDomain_injective Subtype.val_injective)).trans (LinearEquiv.ofEq _ _ range)

/-- Reading all coordinates in the Stacks ordered chart family. -/
def laurentCoordinates (n q : ℕ) :
    cochain R n d q ≃ₗ[R] laurentCechCochains R n d q :=
  (LinearEquiv.piCongrRight fun s : Idx n q =>
    chartCoordinates R d (Idx.img n s) (Set.range s.val)
      (coe_image_univ_eq_range s.val)).trans (ordChartEquiv R n d q).symm

theorem read_chart {q : ℕ} (x : cochain R n d q) (s : Idx n q) :
    ((ordChartEquiv R n d q (laurentCoordinates R d n q x) s :
      twistChart R n d (Set.range s.val)) : MonExp n →₀ R) =
      Finsupp.mapDomain (fun a : Mon n d (Idx.img n s) => a.val) (x s) := by
  erw [laurentCoordinates, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

end
/-- In numerator coordinates the coboundary is conjugate to the Laurent differential. -/
def d (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (i : ℕ) :
    cochain R n d i →ₗ[R] cochain R n d (i + 1) :=
  (laurentCoordinates R d n (i + 1)).symm.toLinearMap ∘ₗ
    laurentCechDiffRestrict R n d i ∘ₗ (laurentCoordinates R d n i).toLinearMap

variable (R : Type u) [CommRing R] {n : ℕ} (d : ℤ)

theorem laurentCoordinates_d (n q : ℕ) (x : cochain R n d q) :
    laurentCoordinates R d n (q + 1) (Twist.d R n d q x) =
      laurentCechDiffRestrict R n d q (laurentCoordinates R d n q x) := by
  exact (laurentCoordinates R d n (q + 1)).apply_symm_apply _

variable (n)

theorem d_apply (i : ℕ) (f : cochain R n d i) (s : Idx n (i + 1)) :
    Twist.d R n d i f s = ∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      faceRes R n d s j (f (Idx.face n s j)) := by
  apply Finsupp.mapDomain_injective
    (show Injective (fun a : Mon n d (Idx.img n s) => a.val) from Subtype.val_injective)
  erw [← read_chart, laurentCoordinates_d, coe_ordChartEquiv_laurentCechDiffRestrict]
  symm
  change Finsupp.lmapDomain R R (fun a : Mon n d (Idx.img n s) => a.val)
    (∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      faceRes R n d s j (f (Idx.face n s j))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  apply congrArg (((-1 : ℤ) ^ (j : ℕ)) • ·)
  rw [faceRes, ← LinearMap.comp_apply, ← Finsupp.lmapDomain_comp]
  exact (read_chart R d f (Idx.face n s j)).symm

theorem d_sq (i : ℕ) : Twist.d R n d (i + 1) ∘ₗ Twist.d R n d i = 0 := by
  apply LinearMap.ext
  intro x
  apply (laurentCoordinates R d n (i + 2)).injective
  rw [LinearMap.comp_apply, laurentCoordinates_d, laurentCoordinates_d,
    LinearMap.zero_apply, map_zero]
  exact LinearMap.mem_ker.mp (range_laurentCechDiffRestrict_le_ker
    ⟨laurentCoordinates R d n i x, rfl⟩)

/-- Cohomology of the ordered complex of the twist. -/
def H (i : ℕ) : Type u := cohomologyModule (Twist.d R n d) i

instance H.addCommGroup (i : ℕ) : AddCommGroup (H R n d i) :=
  inferInstanceAs (AddCommGroup (cohomologyModule (Twist.d R n d) i))

instance H.module (i : ℕ) : Module R (H R n d i) :=
  inferInstanceAs (Module R (cohomologyModule (Twist.d R n d) i))

end Twist

end ProjSpaceCech
