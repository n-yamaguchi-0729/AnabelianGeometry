/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Nyll.SchemeTheory.Cohomology.Sheaves.DoubleComplex
import Nyll.SchemeTheory.RingTheory.LinearAlgebra.LinearMapKerLinearEquivQuotientLinearEquiv

/-! # Row augmentation as a cohomology equivalence

A cochain whose differential lies in column zero has an augmented
representative modulo total boundaries, even when it is not a cocycle.
Use this relative statement for both surjectivity and injectivity.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.HomologicalAlgebra.Proofs
namespace DoubleComplex_exists_HTot_equiv_mk_eq_mk_single_of_rows_exact_of_augmentation

universe u

noncomputable section

namespace P1SOL

open DoubleComplex

variable {R : Type u} [CommRing R] {D : Bounded R}

private def below {n : ℕ} (c : Tot D n) (p : ℕ) : Prop :=
  ∀ i : Diag n, p < i.val.1 → c i = 0

/-- To the right of the support only the horizontal term can contribute. -/
private lemma outside {n p q : ℕ} {c : Tot D n} (h : p + q = n) (hc : below c p) :
    dTot D n c ⟨(p + 1, q), by omega⟩ = D.dH p q (c ⟨(p, q), h⟩) := by
  change D.dH p q (c ⟨(p, q), h⟩) + (-1 : ℤ) ^ (p + 1) • dTotV D ⟨(p + 1, q), by omega⟩ c = _
  apply add_eq_left.mpr
  have v : dTotV D ⟨(p + 1, q), by omega⟩ c = 0 := by
    cases q with
    | zero => rfl
    | succ q =>
      change D.dV (p + 1) q (c ⟨(p + 1, q), by omega⟩) = 0
      rw [hc _ (Nat.lt_succ_self p), map_zero]
  rw [v, smul_zero]

theorem dTot_single_apply_succ {n pp q : ℕ} (h : pp + 1 + q = n + 1)
    (j : DoubleComplex.Diag n) (x : D.C j.val.1 j.val.2) (hne : pp + 1 ≠ j.val.1) :
    DoubleComplex.dTot D n
        (Pi.single (M := fun i : DoubleComplex.Diag n => D.C i.val.1 i.val.2) j x)
        ⟨(pp + 1, q), h⟩
      = D.dH pp q (Pi.single (M := fun i : DoubleComplex.Diag n => D.C i.val.1 i.val.2)
          j x ⟨(pp, q), by omega⟩) := by
  have hv : dTotV D ⟨(pp + 1, q), h⟩
      (Pi.single (M := fun i : Diag n => D.C i.val.1 i.val.2) j x) = 0 := by
    cases q with
    | zero => rfl
    | succ q =>
      simp only [dTotV, LinearMap.comp_apply, LinearMap.proj_apply]
      rw [Pi.single_eq_of_ne (fun e => hne (congrArg (fun i : Diag n => i.val.1) e)), map_zero]
  change D.dH pp q _ + (-1 : ℤ) ^ (pp + 1) • dTotV D ⟨(pp + 1, q), h⟩ _ = _
  rw [hv, smul_zero, add_zero]
  rfl

private theorem dTot_sq_apply (n : ℕ) (x : DoubleComplex.Tot D n) :
    DoubleComplex.dTot D (n + 1) (DoubleComplex.dTot D n x) = 0 :=
  LinearMap.congr_fun (DoubleComplex.dTot_comp_dTot D n) x

variable {A : ℕ → Type u} [∀ m, AddCommGroup (A m)] [∀ m, Module R (A m)]
variable {dA : ∀ m, A m →ₗ[R] A (m + 1)} (ε : ∀ m, A m →ₗ[R] D.C 0 m)

theorem dH_aug (hker : ∀ m, LinearMap.ker (D.dH 0 m) = LinearMap.range (ε m)) (b : ℕ) (y : A b) :
    D.dH 0 b (ε b y) = 0 := by
  exact LinearMap.mem_ker.mp ((hker b).ge (LinearMap.mem_range_self (ε b) y))

theorem exists_aug_eq (hker : ∀ m, LinearMap.ker (D.dH 0 m) = LinearMap.range (ε m)) (b : ℕ) (x :
  D.C 0 b) (hx : D.dH 0 b x = 0) :
    ∃ y, ε b y = x := by
  exact (hker b).le (LinearMap.mem_ker.mpr hx)

theorem exists_dH_eq (hrows : ∀ p m, LinearMap.ker (D.dH (p + 1) m) ≤ LinearMap.range (D.dH p m))
  (P Q : ℕ)
    (x : D.C (P + 1) Q) (hx : D.dH (P + 1) Q x = 0) : ∃ b : D.C P Q, D.dH P Q b = x :=
  hrows P Q (LinearMap.mem_ker.mpr hx)

/-- Place an augmented section at the left end of the diagonal. -/
def edge (m : ℕ) : A m →ₗ[R] Tot D m :=
  LinearMap.single R (fun i : Diag m => D.C i.val.1 i.val.2) ⟨(0, m), Nat.zero_add m⟩ ∘ₗ ε m

theorem edge_apply_zero {m : ℕ} (h : 0 + m = m) (y : A m) :
    edge ε m y ⟨(0, m), h⟩ = ε m y :=
  Pi.single_eq_same (M := fun i : DoubleComplex.Diag m => D.C i.val.1 i.val.2) _ _

theorem edge_apply_pos {m p' q : ℕ} (h : p' + 1 + q = m) (y : A m) :
    edge ε m y ⟨(p' + 1, q), h⟩ = 0 := by
  exact Pi.single_eq_of_ne (M := fun i : Diag m => D.C i.val.1 i.val.2)
    (show (⟨(p' + 1, q), h⟩ : Diag m) ≠ ⟨(0, m), Nat.zero_add m⟩ from
      fun e => Nat.succ_ne_zero p' (congrArg (fun i : Diag m => i.val.1) e)) (ε m y)

private lemma edgeBelow {n : ℕ} (x : A n) : below (edge ε n x) 0 := by
  rintro ⟨⟨p, q⟩, h⟩ hp
  cases p with
  | zero => exact False.elim (lt_irrefl 0 hp)
  | succ p => exact edge_apply_pos ε h x

private lemma edgeInjective (hε : ∀ m, Function.Injective (ε m)) (n : ℕ) :
    Function.Injective (edge ε n) := by
  intro x y e
  have eq := congrFun e ⟨(0, n), Nat.zero_add n⟩
  rw [edge_apply_zero, edge_apply_zero] at eq
  exact hε n eq

theorem edge_chain (hεd : ∀ m, D.dV 0 m ∘ₗ ε m = ε (m + 1) ∘ₗ dA m)
    (hker : ∀ m, LinearMap.ker (D.dH 0 m) = LinearMap.range (ε m)) (n : ℕ) :
    DoubleComplex.dTot D n ∘ₗ edge ε n
      = edge ε (n + 1) ∘ₗ dA n := by
  refine LinearMap.ext fun y => funext fun ⟨⟨p, q⟩, h⟩ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  cases p with
  | zero =>
    obtain rfl : q = n + 1 := (Nat.zero_add q).symm.trans h
    rw [dTot_apply_zero_succ, edge_apply_zero, edge_apply_zero]
    exact LinearMap.congr_fun (hεd n) y
  | succ p =>
    have cut : below (edge ε n y) p := fun i hi =>
      edgeBelow ε y i (lt_of_le_of_lt (Nat.zero_le p) hi)
    rw [outside (show p + q = n by omega) cut, edge_apply_pos]
    cases p with
    | zero =>
      have eq : q = n := by omega
      subst q
      rw [edge_apply_zero]
      exact dH_aug ε hker n y
    | succ p => rw [edge_apply_pos, map_zero]

private def boundaries (D : Bounded R) : ∀ n, Submodule R (Tot D n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (dTot D n)

private lemma differential_eq {n : ℕ} {x y : Tot D n} (h : x - y ∈ boundaries D n) :
    dTot D n x = dTot D n y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  cases n with
  | zero => rw [(Submodule.mem_bot R).mp h, map_zero]
  | succ n =>
    obtain ⟨b, hb⟩ := h
    rw [← hb, dTot_sq_apply]

private lemma representative (hker : ∀ m, LinearMap.ker (D.dH 0 m) = LinearMap.range (ε m))
    (hrows : ∀ p m, LinearMap.ker (D.dH (p + 1) m) ≤ LinearMap.range (D.dH p m))
    {n : ℕ} (x : Tot D n) (hx : below (dTot D n x) 0) :
    ∃ y, x - edge ε n y ∈ boundaries D n := by
  suffices reduce : ∀ p n (c : Tot D n), below c p → below (dTot D n c) 0 →
      ∃ y, c - edge ε n y ∈ boundaries D n by
    exact reduce n n x (fun i hi => False.elim (by have := i.property; omega)) hx
  intro p
  induction p with
  | zero =>
    intro k c hc hd
    have h := (outside (Nat.zero_add k) hc).symm.trans (hd _ (Nat.zero_lt_succ 0))
    obtain ⟨y, hy⟩ := exists_aug_eq ε hker k _ h
    have e : c = edge ε k y := by
      funext i
      obtain ⟨⟨a, b⟩, hab⟩ := i
      cases a with
      | zero =>
        have eq : b = k := (Nat.zero_add b).symm.trans hab
        subst b
        exact hy.symm.trans (edge_apply_zero ε hab y).symm
      | succ a => exact (hc _ (Nat.zero_lt_succ a)).trans (edge_apply_pos ε hab y).symm
    exact ⟨y, by rw [e, sub_self]; exact Submodule.zero_mem _⟩
  | succ p ih =>
    intro k c hc hd
    by_cases hk : ∃ q, k = p + q + 1
    · obtain ⟨q, rfl⟩ := hk
      have h := (outside (show p + 1 + q = p + q + 1 by omega) hc).symm.trans
        (hd _ (Nat.zero_lt_succ (p + 1)))
      obtain ⟨v, hv⟩ := exists_dH_eq hrows p q _ h
      let b : Tot D (p + q) := Pi.single (M := fun i : Diag (p + q) => D.C i.val.1 i.val.2)
        ⟨(p, q), rfl⟩ v
      have low : below b p := by
        intro i hi
        exact Pi.single_eq_of_ne (M := fun i : Diag (p + q) => D.C i.val.1 i.val.2)
          (show i ≠ ⟨(p, q), rfl⟩ from fun e => hi.ne (congrArg (fun j => j.val.1) e).symm) v
      let w := dTot D (p + q) b
      have cut : below (c - w) p := by
        rintro ⟨⟨a, t⟩, hat⟩ ha
        rw [Pi.sub_apply, sub_eq_zero]
        change p < a at ha
        cases a with
        | zero => omega
        | succ a =>
          have ha' : a + t = p + q := by omega
          have low' : below b a := fun i hi => low i (by omega)
          refine Eq.trans ?_ (outside ha' low').symm
          rcases (Nat.le_of_lt_succ ha).eq_or_lt with he | he
          · subst a
            have eq : t = q := by omega
            subst t
            unfold b
            rw [Pi.single_eq_same]
            exact hv.symm
          · rw [hc _ (show p + 1 < a + 1 by omega),
              low _ (show p < a from he), map_zero]
      obtain ⟨y, hy⟩ := ih _ (c - w) cut (by
        unfold w
        rw [map_sub, dTot_sq_apply, sub_zero]
        exact hd)
      refine ⟨y, ?_⟩
      have hw : w ∈ boundaries D (p + q + 1) := LinearMap.mem_range_self (dTot D (p + q)) b
      rw [sub_right_comm] at hy
      have mem := (boundaries D (p + q + 1)).add_mem hy hw
      rw [sub_add_cancel] at mem
      exact mem
    · refine ih k c ?_ hd
      rintro ⟨⟨a, b⟩, h⟩ ha
      exact False.elim (hk ⟨k - (p + 1), by change p < a at ha; omega⟩)

theorem stair_surj (hε : ∀ m, Function.Injective (ε m))
    (hεd : ∀ m, D.dV 0 m ∘ₗ ε m = ε (m + 1) ∘ₗ dA m)
    (hker : ∀ m, LinearMap.ker (D.dH 0 m) = LinearMap.range (ε m))
    (hrows : ∀ p m, LinearMap.ker (D.dH (p + 1) m) ≤ LinearMap.range (D.dH p m)) (n : ℕ)
    (c : DoubleComplex.Tot D (n + 1)) (hc : DoubleComplex.dTot D (n + 1) c = 0) :
    ∃ (y : A (n + 1)) (bb : DoubleComplex.Tot D n),
      dA (n + 1) y = 0 ∧
      c = edge ε (n + 1) y + DoubleComplex.dTot D n bb := by
  obtain ⟨y, hy⟩ := representative ε hker hrows c
    (fun i _ => congrFun hc i)
  have h := (differential_eq hy).symm.trans hc
  have he := LinearMap.congr_fun (edge_chain ε hεd hker (n + 1)) y
  obtain ⟨b, hb⟩ := hy
  exact ⟨y, b, edgeInjective ε hε _ (he.symm.trans (h.trans (map_zero _).symm)),
    (sub_eq_iff_eq_add'.mp hb.symm)⟩

theorem stair_inj (hε : ∀ m, Function.Injective (ε m))
    (hεd : ∀ m, D.dV 0 m ∘ₗ ε m = ε (m + 1) ∘ₗ dA m)
    (hker : ∀ m, LinearMap.ker (D.dH 0 m) = LinearMap.range (ε m))
    (hrows : ∀ p m, LinearMap.ker (D.dH (p + 1) m) ≤ LinearMap.range (D.dH p m)) (n : ℕ) (y : A (n
      + 1))
    (bb : DoubleComplex.Tot D n)
    (hb : edge ε (n + 1) y = DoubleComplex.dTot D n bb) :
    ∃ y', y = dA n y' := by
  obtain ⟨z, hz⟩ := representative ε hker hrows bb (by rw [← hb]; exact edgeBelow ε y)
  exact ⟨z, edgeInjective ε hε _ (hb.trans ((differential_eq hz).trans
    (LinearMap.congr_fun (edge_chain ε hεd hker n) z)))⟩

end P1SOL

end

open DoubleComplex P1SOL

theorem _root_.DoubleComplex.exists_HTot_equiv_mk_eq_mk_single_of_rows_exact_of_augmentation
    {R : Type u} [CommRing R] (D : DoubleComplex.Bounded R)
    (A : ℕ → Type u) [∀ m, AddCommGroup (A m)] [∀ m, Module R (A m)]
    (dA : ∀ m, A m →ₗ[R] A (m + 1)) (ε : ∀ m, A m →ₗ[R] D.C 0 m)
    (hε : ∀ m, Function.Injective (ε m))
    (hεd : ∀ m, D.dV 0 m ∘ₗ ε m = ε (m + 1) ∘ₗ dA m)
    (hker : ∀ m, LinearMap.ker (D.dH 0 m) = LinearMap.range (ε m))
    (hrows : ∀ p m, LinearMap.ker (D.dH (p + 1) m) ≤ LinearMap.range (D.dH p m)) :
    (∃ e : LinearMap.ker (dA 0) ≃ₗ[R] DoubleComplex.HTot D 0,
        ∀ (a : A 0) (ha : a ∈ LinearMap.ker (dA 0)),
          ∃ hE : Pi.single (M := fun i : DoubleComplex.Diag 0 => D.C i.val.1 i.val.2) ⟨(0, 0),
            rfl⟩ (ε
            0 a)
              ∈ LinearMap.ker (DoubleComplex.dTot D 0),
            e ⟨a, ha⟩ = Submodule.Quotient.mk ⟨_, hE⟩) ∧
      ∀ n : ℕ, ∃ e : (LinearMap.ker (dA (n + 1)) ⧸
            (LinearMap.range (dA n)).comap (LinearMap.ker (dA (n + 1))).subtype) ≃ₗ[R]
              DoubleComplex.HTot D (n + 1),
        ∀ (a : A (n + 1)) (ha : a ∈ LinearMap.ker (dA (n + 1))),
          ∃ hE : Pi.single (M := fun i : DoubleComplex.Diag (n + 1) => D.C i.val.1 i.val.2) ⟨(0, n +
            1), by omega⟩ (ε (n + 1) a)
              ∈ LinearMap.ker (DoubleComplex.dTot D (n + 1)),
            e (Submodule.Quotient.mk ⟨a, ha⟩) = Submodule.Quotient.mk ⟨_, hE⟩ := by
  classical
  have hedge (n : ℕ) (x : A n) :
      edge ε (n + 1) (dA n x) = DoubleComplex.dTot D n (edge ε n x) :=
    (LinearMap.congr_fun (edge_chain ε hεd hker n) x).symm
  have hEdgeInj := edgeInjective ε hε
  have hdA (n : ℕ) (x : A n) : dA (n + 1) (dA n x) = 0 := by
    apply hEdgeInj (n + 2)
    rw [hedge (n + 1), hedge n, P1SOL.dTot_sq_apply (D := D), map_zero]
  have hZeroSurj (c : DoubleComplex.Tot D 0) (hc : DoubleComplex.dTot D 0 c = 0) :
      ∃ x, dA 0 x = 0 ∧ edge ε 0 x = c := by
    obtain ⟨x, hx⟩ := representative ε hker hrows c (fun i _ => congrFun hc i)
    have e : edge ε 0 x = c := (sub_eq_zero.mp ((Submodule.mem_bot R).mp hx)).symm
    exact ⟨x, hEdgeInj 1 (by rw [hedge, e, hc, map_zero]), e⟩
  obtain ⟨⟨e₀, he₀⟩, hsucc⟩ :=
    LinearMap.exists_ker_linearEquiv_and_quotient_linearEquiv_of_elementwise_quasiIso
      dA (DoubleComplex.dTot D) (edge ε) hedge hdA (P1SOL.dTot_sq_apply (D := D))
      (fun x _ hx => hEdgeInj 0 (hx.trans (map_zero _).symm)) hZeroSurj
      (fun n x _ ⟨b, hb⟩ => by
        obtain ⟨y, hy⟩ := stair_inj ε hε hεd hker hrows n x b hb.symm
        exact ⟨y, hy.symm⟩)
      (fun n c hc => by
        obtain ⟨y, b, hy, hb⟩ := stair_surj ε hε hεd hker hrows n c hc
        refine ⟨y, hy, -b, ?_⟩
        rw [map_neg, hb, sub_add_eq_sub_sub, sub_self, zero_sub])
  refine ⟨⟨e₀.trans (Submodule.quotEquivOfEqBot (DoubleComplex.HTotB D 0) rfl).symm, ?_⟩,
    fun n => ?_⟩
  · intro a ha
    have hE : edge ε 0 a ∈ LinearMap.ker (DoubleComplex.dTot D 0) :=
      he₀ ⟨a, ha⟩ ▸ (e₀ ⟨a, ha⟩).property
    refine ⟨hE, ?_⟩
    erw [LinearEquiv.trans_apply, Submodule.quotEquivOfEqBot_symm_apply]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (he₀ ⟨a, ha⟩))
  · obtain ⟨e, he⟩ := hsucc n
    refine ⟨e, fun a ha => ?_⟩
    have hE : edge ε (n + 1) a ∈ LinearMap.ker (DoubleComplex.dTot D (n + 1)) := by
      rw [LinearMap.mem_ker, ← hedge, LinearMap.mem_ker.mp ha, map_zero]
    exact ⟨hE, he ⟨a, ha⟩ ⟨_, hE⟩ rfl⟩
end DoubleComplex_exists_HTot_equiv_mk_eq_mk_single_of_rows_exact_of_augmentation
end AlgebraicCurves.Foundations.HomologicalAlgebra.Proofs
end ProofImplementation
