/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Lean.Elab.Tactic.NormCast
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechTwist
public import Nyll.SchemeTheory.Cohomology.Cech.LinearConnectingMap
import Mathlib.Algebra.Algebra.Bilinear
import Nyll.SchemeTheory.HomologicalAlgebra.LinearCochainEquiv

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Degree-zero localizations on the coordinate cover

Coordinate words act on a graded module. Clearing denominators is allowed
even for nonregular coordinates. A common denominator stage controls
the operations and the transport of fractions along a graded linear map.
We use the ordered Stacks chart index and the linear Čech complex.
-/

@[expose] public section

noncomputable section

universe u

open Finset Function MvPolynomial

namespace ProjSpaceCech

section Carrier

variable (R : Type u) [CommRing R] (n : ℕ)

/-- Integer-indexed grades with a polynomial action specified on the variables.
The grades need not be an internal direct sum. -/
structure GradedModule where
  /-- Ambient space. -/
  M : Type u
  /-- Addition on the ambient space. -/
  [acg : AddCommGroup M]
  /-- Scalar action. -/
  [modR : Module R M]
  /-- Homogeneous pieces inside the same space. -/
  grade : ℤ → Submodule R M
  /-- Action of the variables. -/
  xMul : Fin (n + 1) → M →ₗ[R] M
  /-- Variables have degree one. -/
  xMul_mem_grade : ∀ j d m, m ∈ grade d → xMul j m ∈ grade (d + 1)
  /-- The action factors through commuting variables. -/
  xMul_comm : ∀ j k, xMul j ∘ₗ xMul k = xMul k ∘ₗ xMul j

attribute [instance] GradedModule.acg GradedModule.modR

variable {R n}
variable (D : GradedModule R n)

theorem GradedModule.xMul_pow_commute (j k : Fin (n + 1)) (a b : ℕ) :
    Commute (D.xMul j ^ a) (D.xMul k ^ b) :=
  (show Commute (D.xMul j) (D.xMul k) from D.xMul_comm j k).pow_pow a b

/-- Compose the coordinate powers along a list of indices. -/
def word (a : Fin (n + 1) → ℕ) (js : List (Fin (n + 1))) : Module.End R D.M :=
  js.foldr (fun j f => D.xMul j ^ a j * f) 1

private theorem word_trivial (a : Fin (n + 1) → ℕ) (js : List (Fin (n + 1)))
    (h : ∀ j ∈ js, a j = 0) : word D a js = 1 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change D.xMul j ^ a j * word D a js = 1
    rw [h j List.mem_cons_self, pow_zero, one_mul]
    exact ih fun k hk => h k (List.mem_cons_of_mem _ hk)

private theorem word_commutes (a : Fin (n + 1) → ℕ) (j : Fin (n + 1)) (k : ℕ)
    (js : List (Fin (n + 1))) : Commute (D.xMul j ^ k) (word D a js) := by
  induction js with
  | nil => exact Commute.one_right _
  | cons i js ih => exact (D.xMul_pow_commute j i k _).mul_right ih

private theorem word_sum (a b : Fin (n + 1) → ℕ) (js : List (Fin (n + 1))) :
    word D (a + b) js = word D a js * word D b js := by
  induction js with
  | nil => exact (one_mul _).symm
  | cons i js ih =>
    change D.xMul i ^ (a + b) i * word D (a + b) js =
      D.xMul i ^ a i * word D a js * (D.xMul i ^ b i * word D b js)
    rw [Pi.add_apply, pow_add, ih, mul_assoc, mul_assoc,
      ← mul_assoc (D.xMul i ^ b i), (word_commutes D a i (b i) js).eq, mul_assoc]

/-- Act once for each coordinate in the enumeration of the finite index set. -/
def GradedModule.monMul (a : Fin (n + 1) → ℕ) : Module.End R D.M :=
  word D a univ.toList

theorem GradedModule.monMul_zero : D.monMul 0 = LinearMap.id :=
  word_trivial D 0 _ fun _ _ => rfl

theorem GradedModule.monMul_add (a b : Fin (n + 1) → ℕ) :
    D.monMul (a + b) = D.monMul a * D.monMul b :=
  word_sum D a b _

theorem GradedModule.monMul_add_apply (a b : Fin (n + 1) → ℕ) (m : D.M) :
    D.monMul (a + b) m = D.monMul a (D.monMul b m) :=
  LinearMap.congr_fun (D.monMul_add a b) m

private theorem word_one_variable (j : Fin (n + 1)) (k : ℕ) (js : List (Fin (n + 1)))
    (unique : js.Nodup) (hit : j ∈ js) : word D (Pi.single j k) js = D.xMul j ^ k := by
  induction js with
  | nil => cases hit
  | cons i js ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp unique
    change D.xMul i ^ (Pi.single j k : Fin (n + 1) → ℕ) i * word D (Pi.single j k) js = _
    rcases List.mem_cons.mp hit with rfl | hj
    · rw [Pi.single_eq_same, word_trivial D _ js, mul_one]
      intro t ht
      rw [Pi.single_eq_of_ne (show t ≠ j from fun h => fresh (h ▸ ht))]
    · have ne : i ≠ j := fun h => fresh (h.symm ▸ hj)
      rw [Pi.single_eq_of_ne ne, pow_zero, one_mul, ih nodup hj]

theorem GradedModule.monMul_single (j : Fin (n + 1)) (k : ℕ) :
    D.monMul (Pi.single j k) = D.xMul j ^ k :=
  word_one_variable D j k _ (Finset.nodup_toList _) (Finset.mem_toList.mpr (mem_univ j))

theorem GradedModule.xMul_pow_mem_grade (j : Fin (n + 1)) (k : ℕ) (d : ℤ) :
    ∀ m ∈ D.grade d, (D.xMul j ^ k) m ∈ D.grade (d + k) := by
  intro m hm
  induction k with
  | zero => simpa only [Nat.cast_zero, add_zero, pow_zero, one_apply_eq_self] using hm
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, ← add_assoc]
    exact D.xMul_mem_grade j _ _ ih

private theorem exponentInduction (P : (Fin (n + 1) → ℕ) → Prop) (zero : P 0)
    (step : ∀ j k a, P a → P (Pi.single j k + a)) (a : Fin (n + 1) → ℕ) : P a := by
  suffices ∀ s : Finset (Fin (n + 1)), P (∑ j ∈ s, Pi.single j (a j)) by
    simpa only [Finset.univ_sum_single] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => rwa [Finset.sum_empty]
  | @insert j t hj ht => rw [Finset.sum_insert hj]; exact step _ _ _ ht

private theorem weight_single (j : Fin (n + 1)) (k : ℕ) :
    (∑ i, ((Pi.single j k : Fin (n + 1) → ℕ) i : ℤ)) = k := by
  exact_mod_cast Fintype.sum_pi_single' j k

theorem GradedModule.monMul_mem_grade (a : Fin (n + 1) → ℕ) (d : ℤ) :
    ∀ m ∈ D.grade d, GradedModule.monMul D a m ∈ D.grade (d + ∑ j, (a j : ℤ)) := by
  intro m hm
  refine exponentInduction (fun e => D.monMul e m ∈ D.grade (d + ∑ i, (e i : ℤ))) ?_ ?_ a
  · simpa only [GradedModule.monMul_zero, LinearMap.id_apply, Pi.zero_apply, Nat.cast_zero,
      Finset.sum_const_zero, add_zero] using hm
  intro j k e ih
  have deg := weight_single j k
  simp only [GradedModule.monMul_add_apply, GradedModule.monMul_single, Pi.add_apply,
    Nat.cast_add, Finset.sum_add_distrib, deg]
  rw [add_comm (k : ℤ), ← add_assoc]
  exact D.xMul_pow_mem_grade j k _ _ ih

theorem GradedModule.monMul_commute (a b : Fin (n + 1) → ℕ) :
    Commute (GradedModule.monMul D a) (GradedModule.monMul D b) := by
  change GradedModule.monMul D a * GradedModule.monMul D b
    = GradedModule.monMul D b * GradedModule.monMul D a
  rw [← GradedModule.monMul_add, ← GradedModule.monMul_add, add_comm]

theorem GradedModule.monMul_commute_apply (a b : Fin (n + 1) → ℕ) (m : D.M) :
    GradedModule.monMul D a (GradedModule.monMul D b m)
      = GradedModule.monMul D b (GradedModule.monMul D a m) := by
  have := GradedModule.monMul_commute D a b
  exact LinearMap.congr_fun this m

end Carrier

section GradSec

variable {R : Type u} [CommRing R] {n : ℕ}
variable (D : GradedModule R n) (I : Finset (Fin (n + 1)))

/-- A representative in degree zero, with a monomial denominator. -/
structure GradedModule.Frac where
  /-- Coordinate multiplicities. -/
  denExp : Fin (n + 1) → ℕ
  /-- Inversion only uses the chosen variables. -/
  hden : ∀ j, j ∉ I → denExp j = 0
  /-- Element before localization. -/
  num : D.M
  /-- Numerator and denominator have equal weight. -/
  hnum : num ∈ D.grade (∑ j, (denExp j : ℤ))

theorem GradedModule.Frac.supp_add {a b : Fin (n + 1) → ℕ}
    (ha : ∀ j ∉ I, a j = 0) (hb : ∀ j ∉ I, b j = 0) :
    ∀ j ∉ I, (a + b) j = 0 := by
  intro j hj; simp only [Pi.add_apply, ha j hj, hb j hj, add_zero]

/-- Equality of two homogeneous fractions after multiplication by a common denominator. -/
def GradedModule.Frac.Rel (x y : GradedModule.Frac D I) : Prop :=
  ∃ (c : Fin (n + 1) → ℕ) (_ : ∀ j ∉ I, c j = 0),
    GradedModule.monMul D (c + y.denExp) x.num = GradedModule.monMul D (c + x.denExp) y.num

theorem GradedModule.Frac.Rel.refl (x : GradedModule.Frac D I) :
    GradedModule.Frac.Rel D I x x := by
  exact ⟨0, fun _ _ => rfl, rfl⟩

theorem GradedModule.Frac.Rel.symm {x y : GradedModule.Frac D I}
    (h : GradedModule.Frac.Rel D I x y) : GradedModule.Frac.Rel D I y x := by
  obtain ⟨c, hc, heq⟩ := h
  exact ⟨c, hc, heq.symm⟩

theorem GradedModule.Frac.Rel.trans {x y z : GradedModule.Frac D I}
    (hxy : GradedModule.Frac.Rel D I x y) (hyz : GradedModule.Frac.Rel D I y z) :
    GradedModule.Frac.Rel D I x z := by
  obtain ⟨a, ha, h⟩ := hxy
  obtain ⟨b, hb, k⟩ := hyz
  refine ⟨a + b + y.denExp,
    GradedModule.Frac.supp_add I (GradedModule.Frac.supp_add I ha hb) y.hden, ?_⟩
  calc
    _ = D.monMul (b + z.denExp) (D.monMul (a + y.denExp) x.num) := by
      rw [← D.monMul_add_apply]
      exact congrArg (fun c => D.monMul c x.num) (by abel)
    _ = D.monMul (a + x.denExp) (D.monMul (b + z.denExp) y.num) := by
      rw [h, D.monMul_commute_apply]
    _ = _ := by
      rw [k, ← D.monMul_add_apply]
      exact congrArg (fun c => D.monMul c z.num) (by abel)

instance GradedModule.Frac.setoid : Setoid (GradedModule.Frac D I) where
  r := GradedModule.Frac.Rel D I
  iseqv := ⟨GradedModule.Frac.Rel.refl D I, GradedModule.Frac.Rel.symm D I,
    GradedModule.Frac.Rel.trans D I⟩

/-- Homogeneous degree zero fractions supported on the selected coordinate chart. -/
def GradedModule.sec : Type u := Quotient (GradedModule.Frac.setoid D I)

/-- The class of a homogeneous fraction in the chart section module. -/
def GradedModule.sec.mk (x : GradedModule.Frac D I) : GradedModule.sec D I := ⟦x⟧

theorem GradedModule.sec_mk_eq {x y : GradedModule.Frac D I} :
    GradedModule.sec.mk D I x = GradedModule.sec.mk D I y
      ↔ GradedModule.Frac.Rel D I x y := by
  exact Quotient.eq

instance GradedModule.sec.instZero : Zero (GradedModule.sec D I) :=
  ⟨GradedModule.sec.mk D I ⟨0, fun _ _ => rfl, 0, Submodule.zero_mem _⟩⟩

/-- Cross multiplication in the homogeneous components, before passing to classes. -/
abbrev GradedModule.Frac.addRep (x y : D.Frac I) : D.Frac I where
  denExp := x.denExp + y.denExp
  hden := GradedModule.Frac.supp_add I x.hden y.hden
  num := D.monMul y.denExp x.num + D.monMul x.denExp y.num
  hnum := by
    simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
    refine Submodule.add_mem _ (D.monMul_mem_grade _ _ _ x.hnum) ?_
    rw [add_comm]
    exact D.monMul_mem_grade _ _ _ y.hnum

/-- Add two equalities with independent clearing factors. -/
theorem plus_compatible (x y : D.Frac I) (h : GradedModule.Frac.Rel D I x y)
    (z w : D.Frac I) (k : GradedModule.Frac.Rel D I z w) :
    GradedModule.Frac.Rel D I (GradedModule.Frac.addRep D I x z)
      (GradedModule.Frac.addRep D I y w) := by
  obtain ⟨a, ha, hx⟩ := h
  obtain ⟨b, hb, hz⟩ := k
  refine ⟨a + b, GradedModule.Frac.supp_add I ha hb, ?_⟩
  have H := congrArg (D.monMul (b + z.denExp + w.denExp)) hx
  have K := congrArg (D.monMul (a + x.denExp + y.denExp)) hz
  simpa only [GradedModule.Frac.addRep, map_add, ← GradedModule.monMul_add_apply,
    add_assoc, add_left_comm, add_comm] using congrArg₂ (· + ·) H K

instance GradedModule.sec.instAdd : Add (D.sec I) :=
  ⟨Quotient.map₂ (GradedModule.Frac.addRep D I) (plus_compatible D I)⟩

/-- Apply a compatible map to the numerator of each fraction. -/
def numeratorAction (f : D.M → D.M)
    (pres : ∀ d z, z ∈ D.grade d → f z ∈ D.grade d)
    (comm : ∀ a z, D.monMul a (f z) = f (D.monMul a z)) : D.sec I → D.sec I :=
  Quotient.map (fun x : D.Frac I => (⟨x.denExp, x.hden, f x.num, pres _ _ x.hnum⟩ : D.Frac I))
    fun _ _ ⟨c, hc, h⟩ => ⟨c, hc, (comm _ _).trans ((congrArg f h).trans (comm _ _).symm)⟩

instance GradedModule.sec.instNeg : Neg (D.sec I) :=
  ⟨numeratorAction D I Neg.neg (fun _ _ h => Submodule.neg_mem _ h)
    (fun _ _ => map_neg _ _)⟩

instance GradedModule.sec.instSMul : SMul R (D.sec I) :=
  ⟨fun r => numeratorAction D I (r • ·) (fun _ _ h => Submodule.smul_mem _ r h)
    (fun _ _ => map_smul _ _ _)⟩

theorem GradedModule.sec_mk_smul (r : R) (x : GradedModule.Frac D I) :
    r • GradedModule.sec.mk D I x
      = GradedModule.sec.mk D I
          ⟨x.denExp, x.hden, r • x.num, Submodule.smul_mem _ r x.hnum⟩ := by
  rfl

theorem GradedModule.sec_mk_zero_num (a : Fin (n + 1) → ℕ) (ha : ∀ j ∉ I, a j = 0) :
    GradedModule.sec.mk D I ⟨a, ha, 0, Submodule.zero_mem _⟩ = 0 := by
  refine (GradedModule.sec_mk_eq D I).mpr ⟨0, fun _ _ => rfl, ?_⟩
  simp only [map_zero]

/-- The homogeneous component indexed by the total denominator degree. -/
abbrev piece (a : Fin (n + 1) → ℕ) := ↥(D.grade (∑ j, (a j : ℤ)))

/-- Represent a homogeneous element with the given denominator. -/
def stage (a : Fin (n + 1) → ℕ) (ha : ∀ j ∉ I, a j = 0)
    (m : piece D a) : D.sec I := GradedModule.sec.mk D I ⟨a, ha, m, m.property⟩

theorem stage_zero (a : Fin (n + 1) → ℕ) (ha : ∀ j ∉ I, a j = 0) :
    stage D I a ha 0 = 0 := GradedModule.sec_mk_zero_num D I a ha

theorem stage_add (a : Fin (n + 1) → ℕ) (ha : ∀ j ∉ I, a j = 0)
    (x y : piece D a) : stage D I a ha (x + y) = stage D I a ha x + stage D I a ha y := by
  refine (GradedModule.sec_mk_eq D I).mpr ⟨0, fun _ _ => rfl, ?_⟩
  change D.monMul (0 + (a + a)) (x.val + y.val) =
    D.monMul (0 + a) (D.monMul a x.val + D.monMul a y.val)
  rw [zero_add, zero_add, D.monMul_add_apply, map_add]

theorem stage_scalar (r : R) (a : Fin (n + 1) → ℕ) (ha : ∀ j ∉ I, a j = 0)
    (m : piece D a) : stage D I a ha (r • m) = r • stage D I a ha m := rfl

private theorem expand_stage (x : D.Frac I) (b : Fin (n + 1) → ℕ) (hb : ∀ j ∉ I, b j = 0)
    (c : Fin (n + 1) → ℕ) (hc : ∀ j ∉ I, c j = 0) (e : x.denExp + b = c) :
    ∃ m : piece D c, GradedModule.sec.mk D I x = stage D I c hc m := by
  subst c
  have ready : D.monMul b x.num ∈ D.grade (∑ j, ((x.denExp + b) j : ℤ)) := by
    simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
    exact D.monMul_mem_grade _ _ _ x.hnum
  refine ⟨⟨_, ready⟩, (GradedModule.sec_mk_eq D I).mpr ⟨b, hb, ?_⟩⟩
  change D.monMul (b + (x.denExp + b)) x.num = D.monMul (b + x.denExp) (D.monMul b x.num)
  rw [← add_assoc, D.monMul_add_apply]

theorem common_stage (x y z : D.sec I) :
    ∃ a : Fin (n + 1) → ℕ, ∃ ha : ∀ j ∉ I, a j = 0, ∃ l m n : piece D a,
      x = stage D I a ha l ∧ y = stage D I a ha m ∧ z = stage D I a ha n := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain ⟨z⟩ := z
  have xy := GradedModule.Frac.supp_add I x.hden y.hden
  have xyz := GradedModule.Frac.supp_add I xy z.hden
  obtain ⟨l, hl⟩ := expand_stage D I x _ (GradedModule.Frac.supp_add I y.hden z.hden)
    _ xyz (add_assoc _ _ _).symm
  obtain ⟨m, hm⟩ := expand_stage D I y _ (GradedModule.Frac.supp_add I x.hden z.hden)
    _ xyz (by abel)
  obtain ⟨n, hn⟩ := expand_stage D I z _ xy _ xyz (add_comm _ _)
  exact ⟨_, xyz, l, m, n, hl, hm, hn⟩

instance GradedModule.sec.instAddCommGroup : AddCommGroup (D.sec I) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by
    obtain ⟨a, h, l, m, n, rfl, rfl, rfl⟩ := common_stage D I x y z
    simp only [← stage_add, add_assoc]
  add_comm x y := by
    obtain ⟨a, h, l, m, _, rfl, rfl, _⟩ := common_stage D I x y 0
    rw [← stage_add, ← stage_add, add_comm l]
  zero_add := by
    rintro ⟨x⟩
    have e := stage_add D I x.denExp x.hden 0 ⟨x.num, x.hnum⟩
    rw [zero_add, stage_zero] at e
    exact e.symm
  add_zero := by
    rintro ⟨x⟩
    have e := stage_add D I x.denExp x.hden ⟨x.num, x.hnum⟩ 0
    rw [add_zero, stage_zero] at e
    exact e.symm
  neg_add_cancel := by
    rintro ⟨x⟩
    let m : piece D x.denExp := ⟨x.num, x.hnum⟩
    exact (stage_add D I _ x.hden (-m) m).symm.trans
      ((congrArg (stage D I _ x.hden) (neg_add_cancel m)).trans (stage_zero D I _ x.hden))

instance GradedModule.sec.instModule : Module R (D.sec I) where
  one_smul := by
    rintro ⟨x⟩
    exact congrArg (stage D I _ x.hden) (one_smul R (⟨x.num, x.hnum⟩ : piece D x.denExp))
  mul_smul r s := by
    rintro ⟨x⟩
    exact congrArg (stage D I _ x.hden) (mul_smul r s (⟨x.num, x.hnum⟩ : piece D x.denExp))
  smul_zero r := by
    have e := stage_scalar D I r 0 (fun _ _ => rfl) 0
    rw [smul_zero, stage_zero] at e
    exact e.symm
  smul_add r x y := by
    obtain ⟨a, h, l, m, _, rfl, rfl, _⟩ := common_stage D I x y 0
    rw [← stage_add, ← stage_scalar, smul_add, stage_add, stage_scalar, stage_scalar]
  add_smul r s := by
    rintro ⟨x⟩
    let m : piece D x.denExp := ⟨x.num, x.hnum⟩
    exact (congrArg (stage D I _ x.hden) (add_smul r s m)).trans
      (stage_add D I _ x.hden _ _)
  zero_smul := by
    rintro ⟨x⟩
    let m : piece D x.denExp := ⟨x.num, x.hnum⟩
    exact (congrArg (stage D I _ x.hden) (zero_smul R m)).trans (stage_zero D I _ x.hden)

theorem GradedModule.sec_mk_add (a : Fin (n + 1) → ℕ) (ha : ∀ j ∉ I, a j = 0)
    {m m' : D.M} (hm : m ∈ D.grade (∑ j, (a j : ℤ))) (hm' : m' ∈ D.grade (∑ j, (a j : ℤ))) :
    GradedModule.sec.mk D I ⟨a, ha, m + m', Submodule.add_mem _ hm hm'⟩
      = GradedModule.sec.mk D I ⟨a, ha, m, hm⟩
        + GradedModule.sec.mk D I ⟨a, ha, m', hm'⟩ := by
  exact stage_add D I a ha ⟨m, hm⟩ ⟨m', hm'⟩

/-- The linear map from homogeneous numerators with a fixed denominator to chart sections. -/
def GradedModule.secMkAt (a : Fin (n + 1) → ℕ) (ha : ∀ j ∉ I, a j = 0) :
    D.grade (∑ j, (a j : ℤ)) →ₗ[R] GradedModule.sec D I where
  toFun := stage D I a ha
  map_add' := stage_add D I a ha
  map_smul' := fun r => stage_scalar D I r a ha

/-- Simultaneous change of chart and of coefficients. -/
def transportFrac {E : GradedModule R n} {J : Finset (Fin (n + 1))}
    (i : I ⊆ J) (f : D.M →ₗ[R] E.M) (hf : ∀ d m, m ∈ D.grade d → f m ∈ E.grade d)
    (comm : ∀ b m, f (D.monMul b m) = E.monMul b (f m)) : D.sec I →ₗ[R] E.sec J := by
  let send : D.Frac I → E.Frac J := fun x =>
    ⟨x.denExp, fun j hj => x.hden j (fun h => hj (i h)), f x.num, hf _ _ x.hnum⟩
  have sound (x y : D.Frac I) (h : GradedModule.Frac.Rel D I x y) :
      GradedModule.Frac.Rel E J (send x) (send y) := by
    obtain ⟨b, hb, eq⟩ := h
    exact ⟨b, fun j hj => hb j (fun h => hj (i h)),
      (comm _ _).symm.trans ((congrArg f eq).trans (comm _ _))⟩
  refine { toFun := Quotient.map send sound, map_add' := ?_, map_smul' := ?_ }
  · rintro ⟨x⟩ ⟨y⟩
    let a := GradedModule.Frac.addRep D I x y
    let b := GradedModule.Frac.addRep E J (send x) (send y)
    have eq : f a.num = b.num := (map_add f _ _).trans (congrArg₂ (· + ·)
      (comm y.denExp x.num) (comm x.denExp y.num))
    exact congrArg (stage E J _ b.hden)
      (show (⟨f a.num, hf _ _ a.hnum⟩ : piece E b.denExp) = ⟨b.num, b.hnum⟩ from Subtype.ext eq)
  · rintro r ⟨x⟩
    change stage E J _ (send x).hden ⟨f (r • x.num), hf _ _ (Submodule.smul_mem _ r x.hnum)⟩ =
      stage E J _ (send x).hden (r • (⟨_, (send x).hnum⟩ : piece E x.denExp))
    exact congrArg (stage E J _ (send x).hden) (Subtype.ext (map_smul f r x.num))

/-- Enlarge the set of inverted variables without changing the numerator. -/
def GradedModule.secIncl {I J : Finset (Fin (n + 1))} (hIJ : I ⊆ J) :
    D.sec I →ₗ[R] D.sec J :=
  transportFrac D I (E := D) hIJ LinearMap.id (fun _ _ hm => hm) (fun _ _ => rfl)

theorem GradedModule.secIncl_mk {I J : Finset (Fin (n + 1))} (hIJ : I ⊆ J)
    (x : GradedModule.Frac D I) :
    GradedModule.secIncl D hIJ (GradedModule.sec.mk D I x)
      = GradedModule.sec.mk D J
          ⟨x.denExp, fun j hj => x.hden j (fun h => hj (hIJ h)), x.num, x.hnum⟩ := by
  rfl

theorem GradedModule.secIncl_trans {I J K : Finset (Fin (n + 1))} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) :
    (GradedModule.secIncl D hJK).comp (GradedModule.secIncl D hIJ)
      = GradedModule.secIncl D (hIJ.trans hJK) := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨x⟩ := z; rfl

end GradSec

section GradAltC

variable {R : Type u} [CommRing R] {n : ℕ}
variable (D : GradedModule R n)

/-- Alternating Cech cochains of the graded module on the standard coordinate cover. -/
abbrev GradedModule.cochain (i : ℕ) : Type u :=
  ∀ s : Idx n i, GradedModule.sec D (Idx.img n s)

/-- The restriction map from a face chart to its containing Cech chart. -/
def GradedModule.faceRes {i : ℕ} (s : Idx n (i + 1)) (j : Fin (i + 2)) :
    GradedModule.sec D (Idx.img n (Idx.face n s j))
      →ₗ[R] GradedModule.sec D (Idx.img n s) :=
  GradedModule.secIncl D (Idx.img_face_subset n s j)

/-- The alternating sum of face restrictions defining the Cech differential. -/
def GradedModule.d (i : ℕ) :
    GradedModule.cochain D i →ₗ[R] GradedModule.cochain D (i + 1) :=
  LinearMap.pi fun s =>
    { toFun := fun c => ∑ j, (-1 : R) ^ (j : Fin (i + 2)).val •
        D.faceRes s j (c (Idx.face n s j))
      map_add' := fun _ _ => by
        simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [RingHom.id_apply, Pi.smul_apply, map_smul, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => smul_comm _ r _ }

theorem GradedModule.d_apply (i : ℕ) (f : GradedModule.cochain D i)
    (s : Idx n (i + 1)) :
    GradedModule.d D i f s
      = ∑ j : Fin (i + 2), (-1 : R) ^ (j : ℕ) •
          GradedModule.faceRes D s j (f (Idx.face n s j)) := by
  rfl

/-- Two consecutive differentials of the graded module Čech complex compose to zero. -/
theorem GradedModule.d_sq (i : ℕ) : GradedModule.d D (i + 1) ∘ₗ GradedModule.d D i = 0 := by
  have compose {I J L : Finset (Fin (n + 1))} (h : I ⊆ J) (k : J ⊆ L) (x : D.sec I) :
      D.secIncl k (D.secIncl h x) = D.secIncl (h.trans k) x :=
    LinearMap.congr_fun (D.secIncl_trans h k) x
  refine LinearMap.ext fun c => funext fun s => ?_
  have cancel := Fin.alternating_sum_two_faces (R := R) (n := i + 1)
    (fun a b => D.faceRes s a (D.faceRes (Idx.face n s a) b
      (c (Idx.face n (Idx.face n s a) b))))
    (Idx.doubleFace_restrict_eq n (P := fun I => D.sec I) (fun h x => D.secIncl h x) compose s c)
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, GradedModule.d_apply,
    GradedModule.faceRes, map_sum, map_smul, Finset.smul_sum, smul_smul] using cancel

/-- The kernel in degree zero and the kernel modulo the preceding image in positive degrees. -/
def GradedModule.H (i : ℕ) : Type u := cohomologyModule (GradedModule.d D) i

instance GradedModule.H.addCommGroup (i : ℕ) : AddCommGroup (GradedModule.H D i) :=
  inferInstanceAs (AddCommGroup (cohomologyModule (GradedModule.d D) i))

instance GradedModule.H.module (i : ℕ) : Module R (GradedModule.H D i) :=
  inferInstanceAs (Module R (cohomologyModule (GradedModule.d D) i))

theorem GradedModule.subsingleton_cohomology_of_lt {i : ℕ} (hi : n < i) :
    Subsingleton (GradedModule.H D i) := by
  obtain _ | q := i
  · omega
  have : IsEmpty (Idx n (q + 1)) := Idx.isEmpty_of_lt n hi
  have cycles : Subsingleton ↥(LinearMap.ker (D.d (q + 1))) :=
    ⟨fun x y => Subtype.ext (funext fun j => isEmptyElim j)⟩
  let K := LinearMap.ker (D.d (q + 1))
  let B := (LinearMap.range (D.d q)).comap K.subtype
  change Subsingleton (↥K ⧸ B)
  exact ⟨fun x y => Submodule.Quotient.induction_on B x fun u =>
    Submodule.Quotient.induction_on B y fun v =>
      congrArg Submodule.Quotient.mk (cycles.elim u v)⟩

/-- Transport the alternating face sum by checking the unsigned restrictions.
This also applies when the source coordinates are Laurent monomials. -/
theorem mapSignedFaces {A B : Type u} [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    {k : ℕ} (f : A →ₗ[R] B) (x : Fin k → A) (y : Fin k → B)
    (face : ∀ j, y j = f (x j)) :
    (∑ j : Fin k, (-1 : R) ^ j.val • y j) = f (∑ j : Fin k, (-1 : R) ^ j.val • x j) := by
  rw [show y = fun j => f (x j) from funext face]
  simp only [map_sum, map_smul]

end GradAltC

section Instances

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The homogeneous component of the polynomial ring in the indicated integer degree. -/
def GradedModule.freeGrade (d : ℤ) : Submodule R (MvPolynomial (Fin (n + 1)) R) :=
  if 0 ≤ d then MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d.toNat else ⊥

theorem GradedModule.freeGrade_of_nonneg {d : ℤ} (hd : 0 ≤ d) :
    GradedModule.freeGrade R n d
      = MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d.toNat := by
  rw [GradedModule.freeGrade, ite_eq_left hd]

/-- Multiplication by one coordinate variable as a polynomial linear endomorphism. -/
def GradedModule.freeXMul (j : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) R →ₗ[R] MvPolynomial (Fin (n + 1)) R :=
  (Algebra.lmul R (MvPolynomial (Fin (n + 1)) R)) (X j)

/-- The graded module of homogeneous polynomials with coordinate multiplication. -/
def GradedModule.free : GradedModule R n where
  M := MvPolynomial (Fin (n + 1)) R
  grade := GradedModule.freeGrade R n
  xMul := GradedModule.freeXMul R n
  xMul_mem_grade j d m hm := by
    unfold GradedModule.freeGrade at hm ⊢
    split at hm
    next hd =>
      rw [ite_eq_left (by omega : 0 ≤ d + 1), show (d + 1).toNat = 1 + d.toNat by omega]
      exact (isHomogeneous_X R j).mul hm
    next =>
      rw [Submodule.mem_bot] at hm
      rw [hm, map_zero]
      exact Submodule.zero_mem _
  xMul_comm j k := LinearMap.ext fun p => mul_left_comm (X j) (X k) p

variable {R n}

/-- The graded module obtained by shifting all degrees by the specified integer. -/
def GradedModule.shift (D : GradedModule R n) (d₀ : ℤ) :
    GradedModule R n where
  M := D.M
  grade d := D.grade (d + d₀)
  xMul := D.xMul
  xMul_mem_grade j d m hm := by
    rw [add_right_comm d 1 d₀]
    exact D.xMul_mem_grade j _ m hm
  xMul_comm := D.xMul_comm

/-- The finite product of graded modules with componentwise grading and coordinate operators. -/
def GradedModule.pi {ι : Type} [Fintype ι] (D : ι → GradedModule R n) :
    GradedModule R n where
  M := ∀ k, (D k).M
  grade d := Submodule.pi Set.univ (fun k => (D k).grade d)
  xMul j :=
    { toFun := fun m k => (D k).xMul j (m k)
      map_add' := fun m l => funext fun k => map_add ((D k).xMul j) (m k) (l k)
      map_smul' := fun r m => funext fun k => map_smul ((D k).xMul j) r (m k) }
  xMul_mem_grade j d _ h := fun k hk => (D k).xMul_mem_grade j d _ (h k hk)
  xMul_comm j k := LinearMap.ext fun m => funext fun l =>
    LinearMap.congr_fun ((D l).xMul_comm j k) (m l)

/-- The graded quotient by a submodule preserved by every coordinate operator. -/
def GradedModule.quot (D : GradedModule R n) (K : Submodule R D.M)
    (hstab : ∀ j, ∀ m ∈ K, D.xMul j m ∈ K) : GradedModule R n where
  M := D.M ⧸ K
  grade d := (D.grade d).map K.mkQ
  xMul j := K.mapQ K (D.xMul j) (fun m hm => hstab j m hm)
  xMul_mem_grade j d _ := fun ⟨x, hx, eq⟩ =>
    eq ▸ (show K.mapQ K (D.xMul j) (fun m hm => hstab j m hm) (K.mkQ x) ∈
      (D.grade (d + 1)).map K.mkQ from ⟨_, D.xMul_mem_grade _ _ _ hx, rfl⟩)
  xMul_comm j k := LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun m =>
    congrArg K.mkQ (LinearMap.congr_fun (D.xMul_comm j k) m)

theorem GradedModule.free_monMul_apply (a : Fin (n + 1) → ℕ)
    (p : MvPolynomial (Fin (n + 1)) R) :
    GradedModule.monMul (GradedModule.free R n) a p = (∏ j, X j ^ a j) * p := by
  refine exponentInduction
    (fun b => (GradedModule.free R n).monMul b p = (∏ j, X j ^ b j) * p) ?_ ?_ a
  · simp only [GradedModule.monMul_zero, Pi.zero_apply, pow_zero,
      Finset.prod_const_one]
    exact (one_mul p).symm
  intro j k b ih
  have single : (∏ i, (X i : MvPolynomial (Fin (n + 1)) R) ^
      (Pi.single j k : Fin (n + 1) → ℕ) i) = X j ^ k := by
    rw [Finset.prod_eq_single j, Pi.single_eq_same]
    · intro t _ h
      rw [Pi.single_eq_of_ne h, pow_zero]
    · exact fun h => (h (mem_univ j)).elim
  erw [GradedModule.monMul_add_apply, GradedModule.monMul_single, ih]
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, single]
  erw [mul_assoc]
  let alg := Algebra.lmul R (MvPolynomial (Fin (n + 1)) R)
  exact congrArg (fun g : Module.End R (MvPolynomial (Fin (n + 1)) R) =>
    g ((∏ j, X j ^ b j) * p)) (map_pow alg (X j) k).symm

theorem GradedModule.free_monMul_injective (a : Fin (n + 1) → ℕ) :
    Function.Injective (GradedModule.monMul (GradedModule.free R n) a) := by
  let D := GradedModule.free R n
  refine exponentInduction (fun e => Function.Injective (D.monMul e)) ?_ ?_ a
  · rw [GradedModule.monMul_zero]
    exact fun _ _ eq => eq
  intro j k b ih p q h
  rw [GradedModule.monMul_add_apply, GradedModule.monMul_add_apply,
    GradedModule.monMul_single] at h
  apply ih
  have cancel (r : ℕ) : Function.Injective (D.xMul j ^ r) := by
    induction r with
    | zero => exact fun _ _ eq => eq
    | succ r hr =>
      rw [pow_succ']
      have one : Function.Injective (D.xMul j) :=
        (MvPolynomial.isRegular_X (R := R) (n := j)).left
      exact one.comp hr
  exact cancel k h

end Instances

section FD

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The free polynomial graded module shifted by the indicated integer. -/
abbrev GradedModule.FD (d₀ : ℤ) : GradedModule R n :=
  GradedModule.shift (GradedModule.free R n) d₀

variable {R n}

theorem GradedModule.isHomogeneous_prod_X_pow (e : Fin (n + 1) → ℕ) :
    (∏ j, (X j : MvPolynomial (Fin (n + 1)) R) ^ e j).IsHomogeneous (∑ j, e j) := by
  exact IsHomogeneous.prod _ _ _ (fun j _ => isHomogeneous_X_pow _ _)

theorem GradedModule.prod_X_pow_mem_freeGrade (e : Fin (n + 1) → ℕ) :
    (∏ j, (X j : MvPolynomial (Fin (n + 1)) R) ^ e j)
      ∈ GradedModule.freeGrade R n (∑ j, (e j : ℤ)) := by
  rw [GradedModule.freeGrade_of_nonneg R n (by positivity), mem_homogeneousSubmodule]
  convert GradedModule.isHomogeneous_prod_X_pow e using 1
  exact_mod_cast Int.toNat_natCast _

end FD

section SubMod

variable {R : Type u} [CommRing R] {n : ℕ}

/-- Keep the ambient space and cut down only its homogeneous pieces. -/
def GradedModule.sub (D : GradedModule R n) (K : Submodule R D.M)
    (hstab : ∀ j, ∀ m ∈ K, D.xMul j m ∈ K) : GradedModule R n :=
  { D with
    grade := fun d => D.grade d ⊓ K
    xMul_mem_grade := fun j d m h => ⟨D.xMul_mem_grade j d m h.1, hstab j m h.2⟩ }

end SubMod

section Hom

variable {R : Type u} [CommRing R] {n : ℕ}

/-- A linear map preserving grades and commuting with coordinate multiplication. -/
structure GradedModule.Hom (D₁ D₂ : GradedModule R n) where
  /-- The underlying linear map. -/
  toLinearMap : D₁.M →ₗ[R] D₂.M
  /-- The map preserves every integer grade. -/
  mem_grade : ∀ d m, m ∈ D₁.grade d → toLinearMap m ∈ D₂.grade d
  /-- The map commutes with each coordinate operator. -/
  xMul_comm : ∀ j, toLinearMap ∘ₗ D₁.xMul j = D₂.xMul j ∘ₗ toLinearMap

/-- The inclusion of any summand into a finite graded product. -/
def GradedModule.summandInclusion {J : Type} [Fintype J] [DecidableEq J]
    (D : J → GradedModule R n) (j : J) : GradedModule.Hom (D j) (GradedModule.pi D) := by
  let ins := LinearMap.single R (fun k : J => (D k).M) j
  let entry (k : J) : (D j).M →ₗ[R] (D k).M := (LinearMap.proj k).comp ins
  have check (P : ∀ k, ((D j).M →ₗ[R] (D k).M) → Prop)
      (diag : P j LinearMap.id) (off : ∀ k, P k 0) (k : J) : P k (entry k) := by
    rcases eq_or_ne k j with h | hk
    · subst k
      have e : entry j = LinearMap.id :=
        LinearMap.proj_comp_single_same R (fun k : J => (D k).M) j
      rw [e]
      exact diag
    · have e : entry k = 0 :=
        LinearMap.proj_comp_single_ne R (fun i : J => (D i).M) k j hk
      rw [e]
      exact off k
  refine ⟨ins, fun d p hp k _ => ?_, fun i => LinearMap.ext fun p => funext fun k => ?_⟩
  · exact check (fun l f => f p ∈ (D l).grade d) hp (fun l => ((D l).grade d).zero_mem) k
  · exact check (fun l f => f ((D j).xMul i p) = (D l).xMul i (f p))
      rfl (fun l => (map_zero ((D l).xMul i)).symm) k

variable {D₁ D₂ : GradedModule R n}

theorem GradedModule.Hom.map_monMul (φ : GradedModule.Hom D₁ D₂) (a : Fin (n + 1) → ℕ)
    (m : D₁.M) :
    φ.toLinearMap (GradedModule.monMul D₁ a m) = GradedModule.monMul D₂ a (φ.toLinearMap m) := by
  refine exponentInduction (fun e => φ.toLinearMap (D₁.monMul e m) =
    D₂.monMul e (φ.toLinearMap m)) ?_ ?_ a
  · simp only [GradedModule.monMul_zero, LinearMap.id_apply]
  intro j k e ih
  rw [GradedModule.monMul_add_apply, GradedModule.monMul_add_apply,
    GradedModule.monMul_single, GradedModule.monMul_single, ← ih]
  induction k with
  | zero => rfl
  | succ k h =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      ← LinearMap.comp_apply, φ.xMul_comm j, LinearMap.comp_apply, h]

/-- Transport a numerator while retaining its denominator. -/
def GradedModule.Hom.secMap (φ : GradedModule.Hom D₁ D₂) (I : Finset (Fin (n + 1))) :
    D₁.sec I →ₗ[R] D₂.sec I :=
  transportFrac D₁ I (E := D₂) (Subset.refl _) φ.toLinearMap φ.mem_grade φ.map_monMul

/-- An injective graded map remains injective on fraction sections. -/
theorem GradedModule.Hom.secMap_injective {R : Type u} [CommRing R] {n : ℕ}
  {D₁ D₂ : ProjSpaceCech.GradedModule R n} (φ : ProjSpaceCech.GradedModule.Hom D₁ D₂)
    (hinj : Function.Injective φ.toLinearMap) (I : Finset (Fin (n + 1))) :
    Function.Injective (ProjSpaceCech.GradedModule.Hom.secMap φ I) := by
  rintro ⟨x⟩ ⟨y⟩ h
  obtain ⟨a, ha, eq⟩ := (GradedModule.sec_mk_eq D₂ I).mp h
  exact (GradedModule.sec_mk_eq D₁ I).mpr ⟨a, ha, hinj
    ((φ.map_monMul _ x.num).trans (eq.trans (φ.map_monMul _ y.num).symm))⟩

private theorem GradedModule.Hom.secMap_surjective_of_saturated (φ : GradedModule.Hom D₁ D₂)
    (hsat : ∀ (j : Fin (n + 1)) (e : ℤ), ∀ m ∈ D₂.grade e,
      ∃ k : ℕ, ∃ m' ∈ D₁.grade (e + k), φ.toLinearMap m' = (D₂.xMul j ^ k) m)
    (I : Finset (Fin (n + 1))) (hI : I.Nonempty) :
    Function.Surjective (GradedModule.Hom.secMap φ I) := by
  obtain ⟨j, hj⟩ := hI
  rintro ⟨x⟩
  obtain ⟨k, m, hm, eq⟩ := hsat j _ x.num x.hnum
  let b : Fin (n + 1) → ℕ := Pi.single j k
  have good : ∀ t ∉ I, b t = 0 :=
    fun t ht => by simp only [Pi.single_eq_of_ne (show t ≠ j from fun h => ht (h.symm ▸ hj)), b]
  have grade : m ∈ D₁.grade (∑ t, ((x.denExp + b) t : ℤ)) := by
    simp only [b, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, weight_single]
    exact hm
  refine ⟨stage D₁ I _ (GradedModule.Frac.supp_add I x.hden good) ⟨m, grade⟩,
    (GradedModule.sec_mk_eq D₂ I).mpr ⟨0, fun _ _ => rfl, ?_⟩⟩
  change D₂.monMul (0 + x.denExp) (φ.toLinearMap m) =
    D₂.monMul (0 + (x.denExp + b)) x.num
  rw [eq, ← D₂.monMul_single, ← D₂.monMul_add_apply, add_assoc]

/-- Saturation supplies preimages of sections on each nonempty chart. -/
theorem GradedModule.Hom.secMap_bijective_of_saturated {R : Type u}
  [CommRing R] {n : ℕ} {D₁ D₂ : ProjSpaceCech.GradedModule R n} (φ :
  ProjSpaceCech.GradedModule.Hom D₁ D₂)
    (hinj : Function.Injective φ.toLinearMap)
    (hsat : ∀ (j : Fin (n + 1)) (e : ℤ), ∀ m ∈ D₂.grade e,
      ∃ k : ℕ, ∃ m' ∈ D₁.grade (e + k), φ.toLinearMap m' = (D₂.xMul j ^ k) m)
    (I : Finset (Fin (n + 1))) (hI : I.Nonempty) :
    Function.Bijective (ProjSpaceCech.GradedModule.Hom.secMap φ I) :=
  ⟨GradedModule.Hom.secMap_injective φ hinj I,
    GradedModule.Hom.secMap_surjective_of_saturated φ hsat I hI⟩

theorem GradedModule.Hom.secMap_incl (φ : GradedModule.Hom D₁ D₂)
    {I J : Finset (Fin (n + 1))} (hIJ : I ⊆ J) :
    (GradedModule.secIncl D₂ hIJ).comp (GradedModule.Hom.secMap φ I)
      = (GradedModule.Hom.secMap φ J).comp (GradedModule.secIncl D₁ hIJ) := by
  refine LinearMap.ext fun z => ?_; obtain ⟨x⟩ := z; rfl

/-- The componentwise map on Cech cochains induced by a graded module homomorphism. -/
def GradedModule.Hom.cochainMap (φ : GradedModule.Hom D₁ D₂) (i : ℕ) :
    GradedModule.cochain D₁ i →ₗ[R] GradedModule.cochain D₂ i :=
  LinearMap.pi fun s => (φ.secMap (Idx.img n s)).comp (LinearMap.proj s)

theorem GradedModule.Hom.cochainMap_apply (φ : GradedModule.Hom D₁ D₂) (i : ℕ)
    (x : GradedModule.cochain D₁ i) (s : Idx n i) :
    φ.cochainMap i x s = φ.secMap (Idx.img n s) (x s) := rfl

/-- The inverse on a saturated map is assembled chartwise. -/
def GradedModule.Hom.saturatedCochainEquiv (φ : GradedModule.Hom D₁ D₂)
    (hinj : Function.Injective φ.toLinearMap)
    (hsat : ∀ (j : Fin (n + 1)) (e : ℤ), ∀ m ∈ D₂.grade e,
      ∃ k : ℕ, ∃ m' ∈ D₁.grade (e + k), φ.toLinearMap m' = (D₂.xMul j ^ k) m) (i : ℕ) :
    GradedModule.cochain D₁ i ≃ₗ[R] GradedModule.cochain D₂ i :=
  LinearEquiv.piCongrRight fun s : Idx n i =>
    LinearEquiv.ofBijective (φ.secMap (Idx.img n s)) (φ.secMap_bijective_of_saturated hinj hsat
      (Idx.img n s)
      ⟨s.val 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩)

/-- The same section maps induce a coordinatewise bijection on Čech cochains. -/
theorem GradedModule.Hom.cochainMap_bijective_of_saturated {R : Type u}
  [CommRing R] {n : ℕ} {D₁ D₂ : ProjSpaceCech.GradedModule R n} (φ :
  ProjSpaceCech.GradedModule.Hom D₁ D₂)
    (hinj : Function.Injective φ.toLinearMap)
    (hsat : ∀ (j : Fin (n + 1)) (e : ℤ), ∀ m ∈ D₂.grade e,
      ∃ k : ℕ, ∃ m' ∈ D₁.grade (e + k), φ.toLinearMap m' = (D₂.xMul j ^ k) m) (i : ℕ) :
    Function.Bijective (ProjSpaceCech.GradedModule.Hom.cochainMap φ i) := by
  exact (φ.saturatedCochainEquiv hinj hsat i).bijective

theorem GradedModule.Hom.cochainMap_comm (φ : GradedModule.Hom D₁ D₂) (i : ℕ) :
    (GradedModule.d D₂ i).comp (GradedModule.Hom.cochainMap φ i)
      = (GradedModule.Hom.cochainMap φ (i + 1)).comp (GradedModule.d D₁ i) := by
  apply LinearMap.ext
  intro c
  funext s
  rw [LinearMap.comp_apply, LinearMap.comp_apply, GradedModule.Hom.cochainMap_apply,
    GradedModule.d_apply, GradedModule.d_apply]
  apply mapSignedFaces
  intro j
  exact LinearMap.congr_fun (φ.secMap_incl (Idx.img_face_subset n s j)) (c (Idx.face n s j))

/-- The restriction of the cochain map to the kernel of the differential. -/
def GradedModule.Hom.cochainMapKer (φ : GradedModule.Hom D₁ D₂) (i : ℕ) :
    ↥(LinearMap.ker (GradedModule.d D₁ i))
      →ₗ[R] ↥(LinearMap.ker (GradedModule.d D₂ i)) :=
  LinearCech.cyclesMap (GradedModule.d D₁) (GradedModule.d D₂) φ.cochainMap
    (fun q => (φ.cochainMap_comm q).symm) i

/-- The induced map uses the same cycle and boundary maps as the connecting sequence. -/
def GradedModule.Hom.HMap (φ : GradedModule.Hom D₁ D₂) :
    (i : ℕ) → GradedModule.H D₁ i →ₗ[R] GradedModule.H D₂ i
  | 0 => φ.cochainMapKer 0
  | i + 1 => LinearCech.nextMap (GradedModule.d D₁) (GradedModule.d D₂) φ.cochainMap
      (fun q => (φ.cochainMap_comm q).symm) i

/-- A degreewise bijective cochain map induces a bijection on the original Čech cohomology. -/
theorem GradedModule.HMap_bijective_of_cochainMap_bijective {R : Type u}
  [CommRing R] {n : ℕ} {D₁ D₂ : ProjSpaceCech.GradedModule R n}
    (φ : ProjSpaceCech.GradedModule.Hom D₁ D₂) (h : ∀ i, Function.Bijective
      (ProjSpaceCech.GradedModule.Hom.cochainMap φ i)) (i : ℕ) :
    Function.Bijective (ProjSpaceCech.GradedModule.Hom.HMap φ i) := by
  let e := fun q => LinearEquiv.ofBijective (φ.cochainMap q) (h q)
  have square (q) (x) : e (q + 1) (D₁.d q x) = D₂.d q (e q x) :=
    LinearMap.congr_fun (φ.cochainMap_comm q).symm x
  cases i with
  | zero => exact (LinearEquiv.cochainKernelEquiv D₁.d D₂.d e square 0).bijective
  | succ q =>
    let E := LinearEquiv.cochainQuotientEquiv D₁.d D₂.d e square q
    have same : ⇑(φ.HMap (q + 1)) = ⇑E := by
      funext x
      exact Submodule.Quotient.induction_on _ x fun _ => rfl
    rw [same]
    exact E.bijective

/-- A saturated injective graded map induces a bijection on each Čech cohomology module. -/
theorem GradedModule.Hom.HMap_bijective_of_saturated {R : Type u} [CommRing
  R] {n : ℕ} {D₁ D₂ : ProjSpaceCech.GradedModule R n} (φ : ProjSpaceCech.GradedModule.Hom D₁ D₂)
    (hinj : Function.Injective φ.toLinearMap)
    (hsat : ∀ (j : Fin (n + 1)) (e : ℤ), ∀ m ∈ D₂.grade e,
      ∃ k : ℕ, ∃ m' ∈ D₁.grade (e + k), φ.toLinearMap m' = (D₂.xMul j ^ k) m) (i : ℕ) :
    Function.Bijective (ProjSpaceCech.GradedModule.Hom.HMap φ i) := by
  exact GradedModule.HMap_bijective_of_cochainMap_bijective φ
    (φ.cochainMap_bijective_of_saturated hinj hsat) i

end Hom

section IsFG

variable {R : Type u} [CommRing R] {n : ℕ}

/-- A finite degreewise surjective presentation by shifted free polynomial graded modules. -/
structure GradedModule.Presentation (D : GradedModule R n) where
  /-- The index type of the presentation generators. -/
  J : Type
  /-- The finite enumeration of the generator indices. -/
  [fJ : Fintype J]
  /-- The degree shift of each generator. -/
  d₀ : J → ℤ
  /-- The graded homomorphism from the shifted free source. -/
  hom : GradedModule.Hom (GradedModule.pi (fun k => GradedModule.FD R n (d₀ k))) D
  /-- Every homogeneous element lifts to an element of the same degree. -/
  surj : ∀ d, ∀ m ∈ D.grade d,
    ∃ m' ∈ (GradedModule.pi (fun k => GradedModule.FD R n (d₀ k))).grade d,
      hom.toLinearMap m' = m

attribute [instance] GradedModule.Presentation.fJ

/-- Existence of a finite presentation by shifted free polynomial graded modules. -/
abbrev GradedModule.IsFG (D : GradedModule R n) : Prop := Nonempty (GradedModule.Presentation D)

/-- The finite product of shifted free graded modules appearing in the presentation. -/
abbrev GradedModule.Presentation.F {D : GradedModule R n} (σ : GradedModule.Presentation D) :
    GradedModule R n :=
  GradedModule.pi (fun k => GradedModule.FD R n (σ.d₀ k))

/-- The kernel submodule of the presentation map. -/
abbrev GradedModule.Presentation.K {D : GradedModule R n} (σ : GradedModule.Presentation D) :
    Submodule R σ.F.M := LinearMap.ker σ.hom.toLinearMap

theorem GradedModule.Presentation.K_xMul_stable {D : GradedModule R n} (σ :
    GradedModule.Presentation D)
    (j : Fin (n + 1)) : ∀ m ∈ σ.K, σ.F.xMul j m ∈ σ.K := by
  intro m hm
  exact (LinearMap.congr_fun (σ.hom.xMul_comm j) m).trans
    ((congrArg (D.xMul j) (LinearMap.mem_ker.mp hm)).trans (map_zero _))

/-- The presentation kernel with its induced grading and coordinate multiplication. -/
abbrev GradedModule.Presentation.ker {D : GradedModule R n} (σ : GradedModule.Presentation D) :
    GradedModule R n :=
  GradedModule.sub σ.F σ.K (GradedModule.Presentation.K_xMul_stable σ)

/-- The graded inclusion of the presentation kernel into its free source. -/
def GradedModule.Presentation.kerIncl {D : GradedModule R n} (σ : GradedModule.Presentation D) :
    GradedModule.Hom σ.ker σ.F where
  toLinearMap := LinearMap.id
  mem_grade _ _ hm := hm.1
  xMul_comm _ := rfl

end IsFG

section HomShift

variable {R : Type u} [CommRing R] {n : ℕ} {D₁ D₂ : GradedModule R n}

/-- The same graded homomorphism after shifting both source and target degrees. -/
def GradedModule.Hom.shift (φ : GradedModule.Hom D₁ D₂) (d₀ : ℤ) :
    GradedModule.Hom (GradedModule.shift D₁ d₀) (GradedModule.shift D₂ d₀) where
  toLinearMap := φ.toLinearMap
  mem_grade d m hm := φ.mem_grade (d + d₀) m hm
  xMul_comm j := φ.xMul_comm j

@[simp] theorem GradedModule.Hom.shift_toLinearMap (φ : GradedModule.Hom D₁ D₂) (d₀ : ℤ) :
    (φ.shift d₀).toLinearMap = φ.toLinearMap := rfl

end HomShift

end ProjSpaceCech

end
