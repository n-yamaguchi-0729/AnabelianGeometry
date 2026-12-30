/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Noetherian.Basic
public import Nyll.SchemeTheory.Cohomology.Sheaves.DoubleComplex

import Nyll.SchemeTheory.HomologicalAlgebra.DoubleComplexHTotEquivMkEqMkSingle

/-! # The row-zero edge of the bounded spectral sequence

The first nonzero column of a filtered cochain detects when its differential
moves one step farther into the filtration. We apply this to edge cycles
and to representatives of the incoming differentials.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.HomologicalAlgebra.Proofs
namespace DoubleComplex_boundedSpectralSequence

universe u

noncomputable section

namespace DoubleComplex
open _root_.DoubleComplex

/-- The linear equivalence between two subsingleton modules. -/
def leOfSubsingleton (R : Type u) [CommRing R]
    (M N : Type u) [AddCommGroup M] [Module R M] [Subsingleton M]
    [AddCommGroup N] [Module R N] [Subsingleton N] : M ≃ₗ[R] N :=
  LinearEquiv.ofSubsingleton _ _

variable {R : Type u} [CommRing R] (D : Bounded R)

section FilTot

/-- Restrict the support on a diagonal to columns at least p. -/
def FilTot (p n : ℕ) : Submodule R (Tot D n) where
  carrier := {c | ∀ i : Diag n, i.val.1 < p → c i = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy i hi := (congrArg₂ (· + ·) (hx i hi) (hy i hi)).trans (zero_add _)
  smul_mem' r _ hx i hi := (congrArg (r • ·) (hx i hi)).trans (smul_zero _)

theorem mem_FilTot {p n : ℕ} (c : Tot D n) :
    c ∈ FilTot D p n ↔ ∀ i : Diag n, i.val.1 < p → c i = 0 := Iff.rfl

theorem FilTot_antitone (n : ℕ) : Antitone (fun p => FilTot D p n) :=
  fun _ _ h _ hc i hi => hc i (hi.trans_le h)

theorem FilTot_zero (n : ℕ) : FilTot D 0 n = ⊤ :=
  top_unique fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)

theorem FilTot_top (n : ℕ) : FilTot D (n + 1) n = ⊥ :=
  bot_unique fun _ hc => (Submodule.mem_bot R).mpr
    (funext fun i => hc i (Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans i.property.le)))

theorem FilTot_N_subsingleton (n : ℕ) (c : Tot D n)
    (hc : c ∈ FilTot D D.N n) (i : Diag n) : c i = 0 := by
  by_cases hi : i.val.1 < D.N
  · exact hc i hi
  · exact @Subsingleton.elim _ (D.hBound i.val.1 i.val.2 (.inl (le_of_not_gt hi))) _ _

theorem FilTot_N (n : ℕ) : FilTot D D.N n = ⊥ :=
  bot_unique fun c hc => (Submodule.mem_bot R).mpr (funext (FilTot_N_subsingleton D n c hc))

private theorem horizontal_below {n p : ℕ} (c : Tot D n) (hc : c ∈ FilTot D p n)
    (i : Diag (n + 1)) (hi : i.val.1 ≤ p) : dTotH D i c = 0 := by
  obtain ⟨⟨a,b⟩, h⟩ := i
  cases a with
  | zero => rfl
  | succ a =>
    change D.dH a b (c ⟨(a,b), by omega⟩) = 0
    rw [hc ⟨(a,b), by omega⟩ (show a < p from hi), map_zero]

theorem dTot_FilTot_le (p n : ℕ) :
    (FilTot D p n).map (dTot D n)
      ≤ FilTot D p (n + 1) := by
  rintro _ ⟨c,hc,rfl⟩ i hi
  have v : dTotV D i c = 0 := by
    obtain ⟨⟨a,b⟩, h⟩ := i
    cases b with
    | zero => rfl
    | succ b =>
      change D.dV a b (c ⟨(a,b), by omega⟩) = 0
      rw [hc ⟨(a,b), by omega⟩ (show a < p from hi), map_zero]
  change dTotH D i c + (-1 : ℤ) ^ i.val.1 • dTotV D i c = 0
  rw [horizontal_below D c hc i hi.le, v, smul_zero, add_zero]

private theorem leading {n a q : ℕ} (h : a + q = n) (c : Tot D n) (hc : c ∈ FilTot D a n) :
    dTot D n c ⟨(a, q + 1), by omega⟩ =
      (-1 : ℤ) ^ a • D.dV a q (c ⟨(a, q), h⟩) := by
  exact (congrArg (· + (-1 : ℤ) ^ a • D.dV a q (c ⟨(a, q), h⟩))
    (horizontal_below D c hc ⟨(a,q + 1), by omega⟩ le_rfl)).trans (zero_add _)

theorem mem_FilTot_succ_iff {p a q : ℕ} (haq : a + q = p)
    (c : Tot D p) :
    c ∈ FilTot D (a + 1) p
      ↔ c ∈ FilTot D a p ∧ c ⟨(a, q), haq⟩ = 0 := by
  constructor
  · intro hc
    exact ⟨FilTot_antitone D p (Nat.le_succ a) hc, hc ⟨(a,q),haq⟩ (Nat.lt_succ_self a)⟩
  · rintro ⟨hc, hz⟩ i hi
    by_cases ht : i.val.1 < a
    · exact hc i ht
    · have he : i = ⟨(a,q),haq⟩ := by
        apply Subtype.ext
        have sum := i.property
        exact Prod.ext (show i.val.1 = a by omega) (show i.val.2 = q by omega)
      subst i
      exact hz

/-- A vertical cycle in the first column forces the differential to move to the right. -/
private theorem advance {n a q : ℕ} (h : a + q = n) (c : Tot D n)
    (hc : c ∈ FilTot D a n) (hv : D.dV a q (c ⟨(a, q), h⟩) = 0) :
    dTot D n c ∈ FilTot D (a + 1) (n + 1) :=
  (mem_FilTot_succ_iff D (show a + (q + 1) = n + 1 by omega) _).mpr
    ⟨dTot_FilTot_le D a n ⟨c,hc,rfl⟩, by rw [leading D h c hc, hv, smul_zero]⟩

/-- A total cochain supported in a single component. -/
abbrev totSingle {n : ℕ} (i : Diag n) (v : D.C i.val.1 i.val.2) : Tot D n :=
  LinearMap.single R (fun j : Diag n => D.C j.val.1 j.val.2) i v

theorem totSingle_mem_FilTot {n : ℕ} (i : Diag n) (v : D.C i.val.1 i.val.2) :
    totSingle D i v ∈ FilTot D i.val.1 n :=
  fun _ h => Pi.single_eq_of_ne (M := fun j : Diag n => D.C j.val.1 j.val.2)
    (fun e => h.ne (congrArg (fun j : Diag n => j.val.1) e)) v

theorem ownSlot {n : ℕ} (i : Diag n) (v : D.C i.val.1 i.val.2) :
    totSingle D i v i = v := Pi.single_eq_same _ _

theorem dTot_totSingle_col_same {n a q : ℕ} (haq : a + q = n) (v : D.C a q) :
    dTot D n (totSingle D ⟨(a, q), haq⟩ v) ⟨(a, q + 1), by omega⟩
      = ((-1 : ℤ) ^ a) • D.dV a q v := by
  rw [leading D haq _ (totSingle_mem_FilTot D ⟨(a,q),haq⟩ v), ownSlot]

open DoubleComplex_exists_HTot_equiv_mk_eq_mk_single_of_rows_exact_of_augmentation.P1SOL in
theorem dTot_totSingle_col_succ {n a q : ℕ} (haq : a + q = n) (v : D.C a q) :
    dTot D n (totSingle D ⟨(a, q), haq⟩ v) ⟨(a + 1, q), by omega⟩
      = D.dH a q v := by
  have h := dTot_single_apply_succ (D := D) (show a + 1 + q = n + 1 by omega)
    ⟨(a,q),haq⟩ v (Nat.succ_ne_self a)
  exact h.trans (congrArg (D.dH a q) (ownSlot D ⟨(a,q),haq⟩ v))

end FilTot

section Edge

/-- The index of the bottom row on a diagonal. -/
abbrev edgeSlot (p : ℕ) : Diag p := ⟨(p,0), rfl⟩

theorem ne_edgeSlot_of_lt {p : ℕ} (i : Diag p) (hi : i.val.1 < p) : i ≠ edgeSlot p :=
  fun e => hi.ne (congrArg (fun j : Diag p => j.val.1) e)

theorem Diag_col_lt_of_ne {p : ℕ} (i : Diag p) (hi : i ≠ edgeSlot p) : i.val.1 < p := by
  by_contra h
  have sum := i.property
  exact hi (Subtype.ext (Prod.ext (show i.val.1 = p by omega) (show i.val.2 = 0 by omega)))

/-- A total cochain supported on the bottom row. -/
abbrev edgeSingle (p : ℕ) (x : D.C p 0) : Tot D p := totSingle D (edgeSlot p) x

theorem edgeSingle_mem_FilTot (p : ℕ) (x : D.C p 0) : edgeSingle D p x ∈ FilTot D p p :=
  totSingle_mem_FilTot D (edgeSlot p) x

theorem edgeExpansion {p : ℕ} (c : Tot D p) (hc : c ∈ FilTot D p p) :
    edgeSingle D p (c (edgeSlot p)) = c := by
  funext i
  by_cases e : i = edgeSlot p
  · subst i
    exact ownSlot D _ _
  · have h := Diag_col_lt_of_ne i e
    exact (edgeSingle_mem_FilTot D p _ i h).trans (hc i h).symm

/-- Identify the last filtration step with the bottom component. -/
def edgeProj (p : ℕ) : ↥(FilTot D p p) ≃ₗ[R] D.C p 0 :=
  LinearEquiv.ofBijective
    ((LinearMap.proj (R := R) (φ := fun j : Diag p => D.C j.val.1 j.val.2)
      (edgeSlot p)).comp (FilTot D p p).subtype)
    ⟨fun x y h => Subtype.ext ((edgeExpansion D _ x.property).symm.trans
      ((congrArg (edgeSingle D p) h).trans (edgeExpansion D _ y.property))),
      fun x => ⟨⟨_, edgeSingle_mem_FilTot D p x⟩, ownSlot D _ _⟩⟩

theorem neg_one_pow_zsmul_eq_zero {M : Type*} [AddCommGroup M] (n : ℕ) (x : M) :
    ((-1 : ℤ) ^ n) • x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, smul_zero]⟩
  have e := congrArg (((-1 : ℤ)^n) • ·) h
  rw [smul_smul, ← pow_add, Even.neg_one_pow (show Even (n + n) from ⟨n,rfl⟩),
    one_smul, smul_zero] at e
  exact e

theorem edge_ker_fwd (p : ℕ) (c : Tot D p)
    (hcF : c ∈ FilTot D p p)
    (hker : c ∈ LinearMap.ker (dTot D p)) :
    c (edgeSlot p) ∈ LinearMap.ker (D.dH p 0) ⊓ LinearMap.ker (D.dV p 0) := by
  have hz := LinearMap.mem_ker.mp hker
  refine ⟨LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr
    ((neg_one_pow_zsmul_eq_zero p _).mp ?_)⟩
  · exact (dTot_apply_succ_zero (show p + 1 + 0 = p + 1 from rfl) c).symm.trans
      (congrFun hz (edgeSlot (p + 1)))
  · exact (leading D (Nat.add_zero p) c hcF).symm.trans (congrFun hz _)

theorem dTot_edgeSingle_of_ker_dV (p' : ℕ) (y : D.C p' 0)
    (hy : y ∈ LinearMap.ker (D.dV p' 0)) :
    dTot D p' (edgeSingle D p' y)
      = edgeSingle D (p' + 1) (D.dH p' 0 y) := by
  have hf := advance D (Nat.add_zero p') (edgeSingle D p' y)
    (edgeSingle_mem_FilTot D p' y) (by
      rw [edgeSingle, ownSlot]
      exact LinearMap.mem_ker.mp hy)
  exact (edgeExpansion D _ hf).symm.trans
    (congrArg (edgeSingle D (p' + 1)) (dTot_totSingle_col_succ D (Nat.add_zero p') y))

theorem edge_ker_rev (p : ℕ) (x : D.C p 0)
    (hH : x ∈ LinearMap.ker (D.dH p 0)) (hV : x ∈ LinearMap.ker (D.dV p 0)) :
    edgeSingle D p x ∈ LinearMap.ker (dTot D p) := by
  rw [LinearMap.mem_ker, dTot_edgeSingle_of_ker_dV D p x hV, LinearMap.mem_ker.mp hH]
  exact map_zero (LinearMap.single R (fun i : Diag (p + 1) => D.C i.val.1 i.val.2)
    (edgeSlot (p + 1)))

end Edge

section KerHV

/-- The simultaneous kernel of the horizontal and vertical differentials at the row-zero edge. -/
abbrev KerHV (p : ℕ) : Submodule R (D.C p 0) :=
  LinearMap.ker (D.dH p 0) ⊓ LinearMap.ker (D.dV p 0)

/-- Pass the column filtration to classes. -/
def FilH (p n : ℕ) : Submodule R (HTot D n) :=
  ((FilTot D p n).comap (LinearMap.ker (dTot D n)).subtype).map (HTotB D n).mkQ

theorem FilH_zero (n : ℕ) : FilH D 0 n = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨z, rfl⟩ := (HTotB D n).mkQ_surjective x
  exact ⟨z, Submodule.mem_comap.mpr (by rw [FilTot_zero]; exact Submodule.mem_top), rfl⟩

theorem FilH_top (n : ℕ) : FilH D (n + 1) n = ⊥ := by
  apply bot_unique
  rintro _ ⟨z,hz,rfl⟩
  have e : z = 0 := Subtype.ext ((Submodule.mem_bot R).mp
    (FilTot_top D n ▸ (Submodule.mem_comap.mp hz : z.val ∈ FilTot D (n + 1) n)))
  exact (Submodule.mem_bot R).mpr ((congrArg (HTotB D n).mkQ e).trans (map_zero _))

/-- The equivalence identifying degree-zero column cohomology with the kernel of the vertical
differential. -/
def colH0_equiv (p : ℕ) :
    colH D p 0 ≃ₗ[R] ↥(LinearMap.ker (D.dV p 0)) :=
  Submodule.quotEquivOfEqBot _ rfl

/-- Project a simultaneous cycle to degree zero in its column. -/
def toColH (p : ℕ) : ↥(KerHV D p) →ₗ[R] colH D p 0 :=
  (colH0_equiv D p).symm.toLinearMap.comp
    (Submodule.inclusion (inf_le_right : KerHV D p ≤ LinearMap.ker (D.dV p 0)))

theorem KerHV_le_ker_colHdH (p : ℕ) (x : ↥(KerHV D p)) :
    toColH D p x ∈ LinearMap.ker (colHdH D p 0) := by
  apply LinearMap.mem_ker.mpr
  apply (colH0_equiv D (p + 1)).injective
  rw [map_zero]
  exact Subtype.ext (LinearMap.mem_ker.mp x.property.1)

/-- The canonical class of a cycle in any column cohomology group. -/
def rowClass (a q : ℕ) {M : Type u} [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] colH D a q) (hf : ∀ x, f x ∈ LinearMap.ker (colHdH D a q)) :
    M →ₗ[R] E₂I D a q :=
  (E₂IB D a q).mkQ.comp (f.codRestrict _ hf)

/-- The second-page class of a simultaneous cycle. -/
def toE₂ (p : ℕ) : ↥(KerHV D p) →ₗ[R] E₂I D p 0 :=
  rowClass D p 0 (toColH D p) (KerHV_le_ker_colHdH D p)

theorem toE₂_surjective (p : ℕ) : Function.Surjective (toE₂ D p) := by
  intro z
  obtain ⟨⟨t,ht⟩, rfl⟩ := (E₂IB D p 0).mkQ_surjective z
  obtain ⟨x, rfl⟩ := (colB D p 0).mkQ_surjective t
  have zero := congrArg (colH0_equiv D (p + 1)) (LinearMap.mem_ker.mp ht)
  rw [map_zero] at zero
  have hh : D.dH p 0 x.val = 0 := congrArg Subtype.val zero
  exact ⟨⟨x.val, LinearMap.mem_ker.mpr hh, x.property⟩, rfl⟩

end KerHV

section ZigZag

/-- The submodule of total-degree p terms whose total differential is supported at the next
row-zero edge. -/
def zigTarget (p : ℕ) : Submodule R (Tot D p) :=
  (FilTot D (p + 1) (p + 1)).comap (dTot D p)

/-- The submodule of zig-zag inputs whose components below column p+1-r vanish. -/
def A (r p : ℕ) : Submodule R (Tot D p) :=
  FilTot D (p + 1 - r) p ⊓ zigTarget D p

theorem A_mono (p : ℕ) : Monotone fun r => A D r p := by
  intro r s h c hc
  exact ⟨FilTot_antitone D p (Nat.sub_le_sub_left h _) hc.1, hc.2⟩

theorem A_zero (p : ℕ) : A D 0 p = ⊥ :=
  bot_unique (inf_le_left.trans (FilTot_top D p).le)

theorem A_full (p : ℕ) : A D (p + 1) p = zigTarget D p :=
  inf_eq_right.mpr (by rw [Nat.sub_self, FilTot_zero]; exact le_top)

/-- The output of a primitive is the horizontal differential at its rightmost slot. -/
def zigOut (p : ℕ) : Tot D p →ₗ[R] D.C (p + 1) 0 :=
  (D.dH p 0).comp (LinearMap.proj (R := R)
    (φ := fun j : Diag p => D.C j.val.1 j.val.2) (edgeSlot p))

private theorem readOutput (p : ℕ) (b : Tot D p) :
    dTot D p b (edgeSlot (p + 1)) = zigOut D p b :=
  dTot_apply_succ_zero rfl b

theorem dTot_eq_edgeSingle_zigOut (p : ℕ) (b : Tot D p) (hb : b ∈ zigTarget D p) :
    dTot D p b = edgeSingle D (p + 1) (zigOut D p b) :=
  (edgeExpansion D (dTot D p b) hb).symm.trans
    (congrArg (edgeSingle D (p + 1)) (readOutput D p b))

theorem zigOut_mem_KerHV (p : ℕ) (b : Tot D p) (hb : b ∈ zigTarget D p) :
    zigOut D p b ∈ KerHV D (p + 1) := by
  rw [← readOutput]
  exact edge_ker_fwd D (p +
    1) (dTot D p b) hb (LinearMap.mem_ker.mpr (LinearMap.congr_fun (dTot_comp_dTot D p) b))

/-- The simultaneous cycle obtained from the zigzag output. -/
def outputCycle (p : ℕ) : ↥(zigTarget D p) →ₗ[R] ↥(KerHV D (p + 1)) :=
  ((zigOut D p).comp (zigTarget D p).subtype).codRestrict _ fun b =>
    zigOut_mem_KerHV D p b.val b.property

/-- The second-page class of the zigzag output. -/
abbrev η (p : ℕ) : ↥(zigTarget D p) →ₗ[R] E₂I D (p + 1) 0 :=
  (toE₂ D (p + 1)).comp (outputCycle D p)

/-- Second-page classes arising from the specified filtration step. -/
def B (r p : ℕ) : Submodule R (E₂I D (p + 1) 0) :=
  ((A D r p).comap (zigTarget D p).subtype).map (η D p)

theorem B_mono (p : ℕ) : Monotone fun r => B D r p := by
  rintro r s hrs _ ⟨b,hb,rfl⟩
  exact ⟨b, (A_mono D p hrs) (Submodule.mem_comap.mp hb), rfl⟩

theorem B_zero (p : ℕ) : B D 0 p = ⊥ := by
  apply bot_unique
  rintro _ ⟨b,hb,rfl⟩
  have e : b.val ∈ A D 0 p := hb
  rw [A_zero] at e
  have hz : b = 0 := Subtype.ext ((Submodule.mem_bot R).mp e)
  exact (Submodule.mem_bot R).mpr ((congrArg (η D p) hz).trans (map_zero _))

theorem A_inter_FilTot (r p : ℕ) (hr : 1 ≤ r) :
    A D r p ⊓ FilTot D (p + 2 - r) p = A D (r - 1) p := by
  have e : p + 1 - (r - 1) = p + 2 - r := by omega
  apply le_antisymm
  · intro x hx
    exact ⟨e.symm ▸ hx.2,hx.1.2⟩
  · intro x hx
    exact ⟨A_mono D p (Nat.sub_le r 1) hx,e ▸ hx.1⟩

theorem θ_mem_ker_dV (p a q : ℕ) (haq : a + q = p) (_ha : a ≤ p - q)
    (b : Tot D p) (hbF : b ∈ FilTot D a p)
    (hbT : b ∈ zigTarget D p) :
    D.dV a q (b ⟨(a, q), haq⟩) = 0 := by
  exact (neg_one_pow_zsmul_eq_zero a _).mp
    ((leading D haq b hbF).symm.trans
      ((mem_FilTot D (dTot D p b)).mp hbT ⟨(a,q + 1), by omega⟩ (show a < p + 1 by omega)))

theorem toE₂_dH_kerV (p : ℕ) (y : D.C p 0) (hy : y ∈ LinearMap.ker (D.dV p 0)) :
    toE₂ D (p + 1)
      ⟨D.dH p 0 y, LinearMap.mem_ker.mpr (LinearMap.congr_fun (D.dH_sq p 0) y),
        LinearMap.mem_ker.mpr (by
          rw [← LinearMap.comp_apply, D.dHV_comm, LinearMap.comp_apply,
            LinearMap.mem_ker.mp hy, map_zero])⟩ = 0 := by
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.mem_comap.mpr ⟨(colB D p 0).mkQ ⟨y, hy⟩, rfl⟩)

theorem B_one (p : ℕ) : B D 1 p = ⊥ := by
  apply bot_unique
  rintro _ ⟨b, hb, rfl⟩
  have hc : b.val ∈ FilTot D p p := (Submodule.mem_comap.mp hb).1
  have e := θ_mem_ker_dV D p p 0 rfl le_rfl b.val hc b.property
  exact (Submodule.mem_bot R).mpr (toE₂_dH_kerV D p _ (LinearMap.mem_ker.mpr e))

theorem zigzag_dH (p a q' : ℕ) (haq : a + (q' + 1) = p)
    (b : Tot D p) (hbT : b ∈ zigTarget D p) :
    D.dH a (q' + 1) (b ⟨(a, q' + 1), haq⟩)
      = ((-1 : ℤ) ^ a) • D.dV (a + 1) q' (b ⟨(a + 1, q'), by omega⟩) := by
  have e := (mem_FilTot D (dTot D p b)).mp hbT ⟨(a+1,q'+1), by omega⟩
    (show a+1 < p+1 by omega)
  rw [dTot_apply_succ_succ, pow_succ, mul_neg_one, neg_smul, ← sub_eq_add_neg] at e
  exact sub_eq_zero.mp e

theorem θ_dH_mem_colB (p a q' : ℕ) (haq : a + (q' + 1) = p)
    (b : Tot D p) (hbT : b ∈ zigTarget D p)
    (hbV : D.dV a (q' + 1) (b ⟨(a, q' + 1), haq⟩) = 0) :
    (⟨D.dH a (q' + 1) (b ⟨(a, q' + 1), haq⟩), LinearMap.mem_ker.mpr (by
        rw [← LinearMap.comp_apply, D.dHV_comm, LinearMap.comp_apply, hbV, map_zero])⟩
      : ↥(LinearMap.ker (D.dV (a + 1) (q' + 1))))
        ∈ colB D (a + 1) (q' + 1) := by
  refine ⟨((-1 : ℤ) ^ a) • b ⟨(a+1,q'), by omega⟩, ?_⟩
  rw [map_zsmul]
  exact (zigzag_dH D p a q' haq b hbT).symm

private theorem unchanged (n : ℕ) (b : Tot D (n + 1)) (w : Tot D n) :
    dTot D (n + 1) (b - dTot D n w) = dTot D (n + 1) b := by
  rw [map_sub, ← LinearMap.comp_apply, dTot_comp_dTot, LinearMap.zero_apply, sub_zero]

theorem sub_dTot_mem_zigTarget (p' : ℕ) (b : Tot D (p' + 1))
    (hbT : b ∈ zigTarget D (p' + 1)) (w : Tot D p') :
    b - dTot D p' w ∈ zigTarget D (p' + 1) := by
  change dTot D (p' + 1) (b - dTot D p' w) ∈ FilTot D (p' + 2) (p' + 2)
  rw [unchanged]
  exact hbT

theorem zigOut_sub_dTot (p' : ℕ) (b : Tot D (p' + 1))
    (w : Tot D p') :
    zigOut D (p' + 1) (b - dTot D p' w)
      = zigOut D (p' + 1) b := by
  rw [← readOutput, ← readOutput, unchanged]

/-- Extract the leading vertical cycle. -/
def ψ₁ (p a q' : ℕ) (haq : a + (q' + 1) = p) :
    ↥(FilTot D a p ⊓ zigTarget D p) →ₗ[R] ↥(LinearMap.ker (D.dV a (q' + 1))) where
  toFun b := ⟨b.val ⟨(a, q' + 1), haq⟩, LinearMap.mem_ker.mpr
    (θ_mem_ker_dV D p a _ haq (by omega) b.val b.property.1 b.property.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem leadingCycle (p a q' : ℕ) (haq : a + (q' + 1) = p)
    (b : ↥(FilTot D a p ⊓ zigTarget D p)) :
    (colB D a (q' + 1)).mkQ (ψ₁ D p a q' haq b) ∈ LinearMap.ker (colHdH D a (q' + 1)) :=
  LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr
    (θ_dH_mem_colB D p a q' haq b.val b.property.2
      (LinearMap.mem_ker.mp (ψ₁ D p a q' haq b).property)))

/-- The second-page class of the leading cycle. -/
def ψ (p a q' : ℕ) (haq : a + (q' + 1) = p) :
    ↥(FilTot D a p ⊓ zigTarget D p) →ₗ[R] E₂I D a (q' + 1) :=
  rowClass D a (q' + 1) ((colB D a (q' + 1)).mkQ.comp (ψ₁ D p a q' haq))
    (leadingCycle D p a q' haq)

theorem ψ_eq_zero_iff (p a q' : ℕ) (haq : a + (q' + 1) = p)
    (b : ↥(FilTot D a p ⊓ zigTarget D p)) :
    ψ D p a q' haq b = 0
      ↔ (⟨(colB D a (q' + 1)).mkQ (ψ₁ D p a q' haq b), leadingCycle D p a q' haq b⟩
          : ↥(LinearMap.ker (colHdH D a (q' + 1)))) ∈ E₂IB D a (q' + 1) :=
  Submodule.Quotient.mk_eq_zero _

theorem η_mem_B_of_zigOut_eq (p a q' : ℕ) (haq : a + (q' + 1) = p)
    (bT : ↥(zigTarget D p)) (c : Tot D p)
    (hcF : c ∈ FilTot D (a + 1) p) (hcT : c ∈ zigTarget D p)
    (hcO : zigOut D p c = zigOut D p bT.val) :
    η D p bT ∈ B D (q' + 1) p := by
  have he : outputCycle D p ⟨c,hcT⟩ = outputCycle D p bT := Subtype.ext hcO
  have hc : c ∈ A D (q' + 1) p := by
    rw [A, show p + 1 - (q' + 1) = a + 1 by omega]
    exact ⟨hcF,hcT⟩
  exact ⟨⟨c,hcT⟩, hc, congrArg (toE₂ D (p + 1)) he⟩

/-- Lift the horizontal boundary part of a vanishing second-page class.
The remaining discrepancy in the first column is a vertical boundary. -/
private theorem liftHorizontal {n a q : ℕ} (h : a + q = n)
    (b : ↥(FilTot D a (n + 1) ⊓ zigTarget D (n + 1)))
    (hz : ψ D (n + 1) a q (by omega) b = 0) :
    ∃ w : Tot D n, dTot D n w ∈ FilTot D a (n + 1) ∧
      ∃ v : D.C a q, D.dV a q v =
        (b.val - dTot D n w) ⟨(a, q + 1), by omega⟩ := by
  have he := (ψ_eq_zero_iff D (n + 1) a q (by omega) b).mp hz
  cases a with
  | zero =>
    have e := congrArg Subtype.val ((Submodule.mem_bot R).mp he)
    have hm : ψ₁ D (n + 1) 0 q (by omega) b ∈ colB D 0 (q + 1) :=
      (Submodule.Quotient.mk_eq_zero _).mp e
    obtain ⟨v,hv⟩ := hm
    refine ⟨0, by rw [map_zero]; exact Submodule.zero_mem _, v, ?_⟩
    rw [map_zero, sub_zero]
    exact hv
  | succ a =>
    obtain ⟨y,hy⟩ := he
    obtain ⟨u,rfl⟩ := (colB D a (q + 1)).mkQ_surjective y
    let w : Tot D n := totSingle D (n := n) ⟨(a, q + 1), by omega⟩ u.val
    have hw : dTot D n w ∈ FilTot D (a + 1) (n + 1) := by
      apply advance D (show a + (q + 1) = n by omega) w
        (totSingle_mem_FilTot D (n := n) ⟨(a, q + 1), by omega⟩ u.val)
      unfold w
      rw [ownSlot]
      exact LinearMap.mem_ker.mp u.property
    let y' : LinearMap.ker (D.dV (a + 1) (q + 1)) := ⟨D.dH a (q + 1) u.val, by
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, D.dHV_comm, LinearMap.comp_apply,
        LinearMap.mem_ker.mp u.property, map_zero]⟩
    have diff : ψ₁ D (n + 1) (a + 1) q (by omega) b - y' ∈ colB D (a + 1) (q + 1) :=
      (Submodule.Quotient.eq _).mp hy.symm
    obtain ⟨v,hv⟩ := diff
    refine ⟨w, hw, v, ?_⟩
    unfold w
    rw [Pi.sub_apply, dTot_totSingle_col_succ]
    exact hv

/-- Remove the first column with a single total boundary. -/
private theorem liftBoundary {n a q : ℕ} (h : a + q = n)
    (b : ↥(FilTot D a (n + 1) ⊓ zigTarget D (n + 1)))
    (hz : ψ D (n + 1) a q (by omega) b = 0) :
    ∃ w : Tot D n, b.val - dTot D n w ∈ FilTot D (a + 1) (n + 1) := by
  obtain ⟨w,hw,v,hv⟩ := liftHorizontal D h b hz
  let z := totSingle D ⟨(a,q),h⟩ (((-1 : ℤ)^a) • v)
  refine ⟨w + z, ?_⟩
  rw [map_add, sub_add_eq_sub_sub]
  apply (mem_FilTot_succ_iff D (show a + (q + 1) = n + 1 by omega) _).mpr
  refine ⟨Submodule.sub_mem _ (Submodule.sub_mem _ b.property.1 hw)
    (dTot_FilTot_le D a n ⟨z, totSingle_mem_FilTot D ⟨(a,q),h⟩ _, rfl⟩), ?_⟩
  unfold z
  rw [Pi.sub_apply, dTot_totSingle_col_same, map_zsmul, smul_smul, ← pow_add,
    Even.neg_one_pow (show Even (a + a) from ⟨a,rfl⟩), one_smul, hv, sub_self]

theorem core_mem_B_pred (p a q' : ℕ) (haq : a + (q' + 1) = p)
    (b : ↥(FilTot D a p ⊓ zigTarget D p))
    (hψ0 : ψ D p a q' haq b = 0) :
    η D p ⟨b.val, b.property.2⟩ ∈ B D (q' + 1) p := by
  subst p
  obtain ⟨w,hw⟩ := liftBoundary D (show a + q' = a + q' from rfl) b hψ0
  exact η_mem_B_of_zigOut_eq D _ a q' rfl ⟨b.val, b.property.2⟩ _
    hw (sub_dTot_mem_zigTarget D _ _ b.property.2 w) (zigOut_sub_dTot D _ _ w)

/-- The map from filtered zig-zag inputs to the quotient of consecutive B submodules induced by
the edge second-page class. -/
def φ (p a q' : ℕ) (haq : a + (q' + 1) = p) :
    ↥(FilTot D a p ⊓ zigTarget D p) →ₗ[R]
      ↥(B D (q' + 2) p)
        ⧸ (B D (q' + 1) p).comap (B D (q' + 2) p).subtype :=
  let f := (η D p).comp (Submodule.inclusion (inf_le_right :
    FilTot D a p ⊓ zigTarget D p ≤ zigTarget D p))
  have hf : ∀ b, f b ∈ B D (q' + 2) p := by
    intro b
    refine ⟨⟨b.val, b.property.2⟩, ?_, rfl⟩
    change b.val ∈ A D (q' + 2) p
    rw [A, show p + 1 - (q' + 2) = a by omega]
    exact b.property
  (Submodule.mkQ _).comp (f.codRestrict _ hf)

/-- A common system of representatives presents one module as a
subquotient of the other by taking the image of the relations. -/
private theorem imageRelations {L M N : Type u} [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : L →ₗ[R] M) (g : L →ₗ[R] N) (hg : Function.Surjective g)
    (hk : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ s : SubQuot R M, Nonempty (N ≃ₗ[R] s.carrier) := by
  let S : SubQuot R M := ⟨LinearMap.range f, (LinearMap.ker g).map f,
    fun _ hx => by obtain ⟨x,_,rfl⟩ := hx; exact LinearMap.mem_range_self _ _⟩
  let π : L →ₗ[R] S.carrier := (S.B.comap S.Z.subtype).mkQ.comp f.rangeRestrict
  have onto : Function.Surjective π := by
    refine (Submodule.mkQ_surjective (S.B.comap S.Z.subtype)).comp ?_
    rintro ⟨_, x, rfl⟩
    exact ⟨x,rfl⟩
  have equal : LinearMap.ker g = LinearMap.ker π := by
    ext x
    change x ∈ LinearMap.ker g ↔ Submodule.Quotient.mk (f.rangeRestrict x) = (0 : S.carrier)
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hx
      exact ⟨x,hx,rfl⟩
    · rintro ⟨y,hy,he⟩
      have diff : x - y ∈ LinearMap.ker f :=
        LinearMap.mem_ker.mpr ((map_sub f x y).trans (sub_eq_zero.mpr he.symm))
      have hmem := (LinearMap.ker g).add_mem (hk diff) hy
      rwa [sub_add_cancel] at hmem
  exact ⟨S, ⟨(g.quotKerEquivOfSurjective hg).symm.trans
    ((Submodule.quotEquivOfEq _ _ equal).trans (π.quotKerEquivOfSurjective onto))⟩⟩

theorem B_gr_subquot (p a q' : ℕ) (haq : a + (q' + 1) = p) :
    ∃ s : SubQuot R (E₂I D a (q' + 1)),
      Nonempty ((↥(B D (q' + 2) p)
          ⧸ (B D (q' + 1) p).comap (B D (q' + 2) p).subtype)
        ≃ₗ[R] s.carrier) := by
  refine imageRelations (ψ D p a q' haq) (φ D p a q' haq) ?_ ?_
  · intro z
    obtain ⟨⟨_,c,hc,rfl⟩, rfl⟩ := (Submodule.mkQ_surjective _ z)
    have h : c.val ∈ A D (q' + 2) p := hc
    rw [A, show p + 1 - (q' + 2) = a by omega] at h
    exact ⟨⟨c.val,h⟩,rfl⟩
  · intro b hb
    exact LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr
      (core_mem_B_pred D p a q' haq b (LinearMap.mem_ker.mp hb)))

end ZigZag

section Bfilt

private theorem constantLayer {M : Type u} [AddCommGroup M] [Module R M]
    {S T : Submodule R M} (h : T ≤ S) : Subsingleton (T ⧸ S.comap T.subtype) :=
  Submodule.Quotient.subsingleton_iff.mpr (top_unique fun x _ => h x.property)

/-- Once the lower bound on the column has reached zero every primitive is allowed. -/
private theorem allInputs {p r : ℕ} (h : p + 1 ≤ r) : A D r p = zigTarget D p := by
  rw [A, Nat.sub_eq_zero_of_le h, FilTot_zero, top_inf_eq]

/-- The finite filtration of row-zero second-page terms by images of filtered zig-zag inputs. -/
def Bfilt : ∀ p', Fin (D.N + 1) → Submodule R (E₂I D p' 0)
  | 0, _ => ⊥
  | p + 1, i => B D (i.val + 1) p

theorem Bfilt_gr (p' : ℕ) (i : Fin D.N) :
    ∃ a q, 1 ≤ q ∧ ∃ s : SubQuot R (E₂I D a q),
      Nonempty ((↥(Bfilt D p' i.succ)
          ⧸ (Bfilt D p' i.castSucc).comap (Bfilt D p' i.succ).subtype)
        ≃ₗ[R] s.carrier) := by
  by_cases eq : Bfilt D p' i.succ ≤ Bfilt D p' i.castSucc
  · have zero := constantLayer eq
    exact ⟨0, 1, le_rfl, ⟨⊥, ⊥, le_rfl⟩, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  cases p' with
  | zero => exact False.elim (eq le_rfl)
  | succ p =>
    have inside : i.val + 1 ≤ p := by
      by_contra outside
      apply eq
      change B D (i.val + 2) p ≤ B D (i.val + 1) p
      rw [B, B, allInputs D (show p + 1 ≤ i.val + 2 by omega),
        allInputs D (show p + 1 ≤ i.val + 1 by omega)]
    exact ⟨p - (i.val + 1), i.val + 1, Nat.succ_pos _,
      B_gr_subquot D _ _ _ (Nat.sub_add_cancel inside)⟩

end Bfilt

section Hfilt

/-- Only the bottom row is needed for the edge comparison. -/
def Einf (p : ℕ) : ∀ q, SubQuot R (E₂I D p q)
  | 0 => ⟨⊤, Bfilt D p (Fin.last D.N), le_top⟩
  | _ + 1 => ⟨⊤, ⊤, le_rfl⟩

/-- The total cycle supported at the edge. -/
def edgeCycle (p : ℕ) : ↥(KerHV D p) →ₗ[R] ↥(LinearMap.ker (dTot D p)) where
  toFun x := ⟨edgeSingle D p x.val, edge_ker_rev D p _ x.property.1 x.property.2⟩
  map_add' x y := Subtype.ext
    (map_add (LinearMap.single R (fun i : Diag p => D.C i.val.1 i.val.2) (edgeSlot p)) x.val y.val)
  map_smul' r x := Subtype.ext
    (map_smul (LinearMap.single R (fun i : Diag p => D.C i.val.1 i.val.2) (edgeSlot p)) r x.val)

/-- The filtered cohomology class of an edge cycle. -/
def τ (p : ℕ) : ↥(KerHV D p) →ₗ[R] ↥(FilH D p p) :=
  ((HTotB D p).mkQ.comp (edgeCycle D p)).codRestrict _ fun x =>
    ⟨edgeCycle D p x, edgeSingle_mem_FilTot D p x.val, rfl⟩

/-- The limiting class of an edge cycle. -/
def σ (p : ℕ) : ↥(KerHV D p) →ₗ[R] (Einf D p 0).carrier :=
  (Submodule.mkQ _).comp ((toE₂ D p).codRestrict _ fun _ => Submodule.mem_top)

private theorem τ_zero (p : ℕ) (x : ↥(KerHV D p)) :
    τ D p x = 0 ↔ edgeCycle D p x ∈ HTotB D p := by
  constructor
  · intro h
    exact (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr h)

/-- Boundaries already killed on page two vanish in total cohomology. -/
private theorem edgeFactors (p : ℕ) (x : ↥(KerHV D p)) (h : toE₂ D p x = 0) :
    τ D p x = 0 := by
  have zero := (Submodule.Quotient.mk_eq_zero _).mp h
  cases p with
  | zero =>
    have hz : toColH D 0 x = 0 := congrArg Subtype.val ((Submodule.mem_bot R).mp zero)
    have e := congrArg (colH0_equiv D 0) hz
    rw [map_zero] at e
    simp only [toColH, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] at e
    have he := congrArg Subtype.val e
    have hx : x = 0 := Subtype.ext he
    rw [hx,map_zero]
  | succ p =>
    obtain ⟨t,ht⟩ := zero
    obtain ⟨u,rfl⟩ := (colB D p 0).mkQ_surjective t
    have e : D.dH p 0 u.val = x.val :=
      congrArg Subtype.val (congrArg (colH0_equiv D (p + 1)) ht)
    apply (τ_zero D _ x).mpr
    refine ⟨edgeSingle D p u.val, ?_⟩
    exact (dTot_edgeSingle_of_ker_dV D p u.val u.property).trans
      (congrArg (edgeSingle D (p + 1)) e)

private theorem outputBoundary (p : ℕ) (b : ↥(zigTarget D p)) :
    τ D (p + 1) (outputCycle D p b) = 0 :=
  (τ_zero D _ _).mpr ⟨b.val, dTot_eq_edgeSingle_zigOut D p b.val b.property⟩

theorem incoming (p : ℕ) (x : ↥(KerHV D p)) :
    toE₂ D p x ∈ Bfilt D p (Fin.last D.N) ↔ τ D p x = 0 := by
  constructor
  · intro h
    cases p with
    | zero => exact edgeFactors D _ x ((Submodule.mem_bot R).mp h)
    | succ p =>
      obtain ⟨b,_,hb⟩ := h
      have same : toE₂ D (p + 1) (x - outputCycle D p b) = 0 :=
        (map_sub _ _ _).trans (sub_eq_zero.mpr hb.symm)
      have e := edgeFactors D _ _ same
      rwa [map_sub, outputBoundary, sub_zero] at e
  · intro h
    have hx := (τ_zero D p x).mp h
    cases p with
    | zero =>
      have he := congrArg Subtype.val ((Submodule.mem_bot R).mp hx)
      have ex : x = 0 := Subtype.ext ((ownSlot D (edgeSlot 0) x.val).symm.trans
        (congrFun he (edgeSlot 0)))
      rw [ex,map_zero]
      exact Submodule.zero_mem _
    | succ p =>
      by_cases top : D.N ≤ p + 1
      · have small := D.hBound (p + 1) 0 (Or.inl top)
        rw [show x = 0 from Subsingleton.elim _ _, map_zero]
        exact Submodule.zero_mem _
      obtain ⟨w,hw⟩ := hx
      have e : dTot D p w = edgeSingle D (p + 1) x.val := hw
      have hwT : w ∈ zigTarget D p := by
        change dTot D p w ∈ FilTot D (p + 1) (p + 1)
        rw [e]
        exact edgeSingle_mem_FilTot D _ _
      refine ⟨⟨w,hwT⟩, ?_, congrArg (toE₂ D (p + 1)) (Subtype.ext ?_)⟩
      · change w ∈ A D (D.N + 1) p
        rw [allInputs D (by omega : p + 1 ≤ D.N + 1)]
        exact hwT
      · change zigOut D p w = x.val
        rw [← readOutput, e]
        exact ownSlot D _ _

/-- Both edge maps are quotient presentations with the same relations. -/
def FilH_edge_iso (p : ℕ) : ↥(FilH D p p) ≃ₗ[R] (Einf D p 0).carrier := by
  have ht : Function.Surjective (τ D p) := by
    rintro ⟨_,c,hc,rfl⟩
    have low : c.val ∈ FilTot D p p := hc
    exact ⟨⟨_,edge_ker_fwd D p c.val low c.property⟩,
      Subtype.ext (congrArg (HTotB D p).mkQ (Subtype.ext (edgeExpansion D c.val low)))⟩
  have hs : Function.Surjective (σ D p) := by
    intro y
    obtain ⟨t,rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨x,hx⟩ := toE₂_surjective D p t.val
    exact ⟨x,congrArg (Submodule.mkQ _) (Subtype.ext hx)⟩
  have same : LinearMap.ker (τ D p) = LinearMap.ker (σ D p) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← incoming D p x]
    unfold σ
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  exact ((τ D p).quotKerEquivOfSurjective ht).symm.trans
    ((Submodule.quotEquivOfEq _ _ same).trans ((σ D p).quotKerEquivOfSurjective hs))

/-- The edge appears at step n + 1, and the last step always exhausts the abutment. -/
def Hfilt (n : ℕ) (k : Fin (D.N + 2)) : Submodule R (HTot D n) :=
  if k.val = 0 then ⊥ else if n + 1 < k.val ∨ D.N ≤ n then ⊤
    else if n < k.val then FilH D n n else ⊥

private theorem Hmono (n : ℕ) : Monotone (Hfilt D n) := by
  intro i j h
  have hi : i.val ≤ j.val := h
  unfold Hfilt
  split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega

theorem Hfilt_gr (p : Fin (D.N + 1)) :
    Nonempty (((Hfilt D (↑p) p.succ)
        ⧸ (Hfilt D (↑p) p.castSucc).comap (Hfilt D (↑p) p.succ).subtype)
      ≃ₗ[R] (Einf D (↑p) 0).carrier) := by
  by_cases inside : p.val < D.N
  · have lo : Hfilt D p.val p.castSucc = ⊥ := by
      unfold Hfilt
      rw [Fin.val_castSucc]
      split_ifs <;> first | rfl | omega
    have hi : Hfilt D p.val p.succ = FilH D p.val p.val := by
      unfold Hfilt
      rw [Fin.val_succ, ite_eq_right (Nat.succ_ne_zero _),
        ite_eq_right (by omega : ¬ (p.val + 1 < p.val + 1 ∨ D.N ≤ p.val)),
        ite_eq_left (Nat.lt_succ_self _)]
    have hz : (Hfilt D p.val p.castSucc).comap (Hfilt D p.val p.succ).subtype = ⊥ := by
      rw [lo, Submodule.comap_bot, Submodule.ker_subtype]
    exact ⟨(Submodule.quotEquivOfEqBot _ hz).trans
      ((LinearEquiv.ofEq _ _ hi).trans (FilH_edge_iso D p.val))⟩
  have hp : D.N ≤ p.val := le_of_not_gt inside
  have small := D.hBound p.val 0 (Or.inl hp)
  have smallE : Subsingleton (E₂I D p.val 0) := inferInstance
  have top : Hfilt D p.val p.castSucc = ⊤ := by
    by_cases zero : p.val = 0
    · have hN : D.N = 0 := by omega
      have single : Subsingleton (Tot D p.val) := by
        refine ⟨fun x y => funext fun i => ?_⟩
        exact @Subsingleton.elim _ (D.hBound i.val.1 i.val.2 (.inl (by omega))) _ _
      apply top_unique
      intro y _
      rw [Subsingleton.elim y 0]
      exact Submodule.zero_mem _
    unfold Hfilt
    rw [Fin.val_castSucc, ite_eq_right zero,
      ite_eq_left (show p.val + 1 < p.val ∨ D.N ≤ p.val from Or.inr hp)]
  have vanishing := constantLayer (show Hfilt D p.val p.succ ≤ Hfilt D p.val p.castSucc
    from le_top.trans top.ge)
  exact ⟨LinearEquiv.ofSubsingleton _ _⟩

end Hfilt

theorem boundedSpectralSequence : BoundedSpectralSequence.{u} := by
  intro S _ C
  refine ⟨⟨Einf C, fun _ => rfl, Bfilt C, ?_, ?_, fun _ => rfl, Bfilt_gr C,
    Hfilt C, Hmono C, fun _ => rfl, ?_, Hfilt_gr C⟩⟩
  · rintro (_ | p)
    · exact monotone_const
    · intro i j h
      exact B_mono C p (Nat.succ_le_succ (show i.val ≤ j.val from h))
  · rintro (_ | p)
    · rfl
    · exact B_one C p
  · intro n
    unfold Hfilt
    rw [Fin.val_last, ite_eq_right (Nat.succ_ne_zero _),
      ite_eq_left (by omega : n + 1 < C.N + 1 ∨ C.N ≤ n)]

end DoubleComplex

theorem _root_.DoubleComplex.boundedSpectralSequence : DoubleComplex.BoundedSpectralSequence.{u} :=
  DoubleComplex_boundedSpectralSequence.DoubleComplex.boundedSpectralSequence

private theorem finiteLayer {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {S T : Submodule R M} (h : S ≤ T) (hs : Module.Finite R S)
    (hq : Module.Finite R (T ⧸ S.comap T.subtype)) : Module.Finite R T := by
  let P := S.comap T.subtype
  refine Module.Finite.of_exact (f := Submodule.inclusion h) (g := P.mkQ) ?_ P.mkQ_surjective
  intro x
  change Submodule.Quotient.mk x = (0 : T ⧸ P) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · exact fun hx => ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩
  · rintro ⟨y,rfl⟩
    exact y.property

/-- Finiteness of the abutment and positive rows implies finiteness of the zeroth row. -/
theorem _root_.DoubleComplex.Convergence.finite_E2_q0 {R : Type u} [CommRing R] [IsNoetherianRing R]
    {E₂ : ℕ → ℕ → Type u} [∀ p q, AddCommGroup (E₂ p q)] [∀ p q, Module R (E₂ p q)]
    {H : ℕ → Type u} [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)] {N : ℕ}
    (conv : DoubleComplex.Convergence R E₂ H N)
    (hH : ∀ n, Module.Finite R (H n)) (hE₂ : ∀ p q, 1 ≤ q → Module.Finite R (E₂ p q))
    (p : ℕ) (hp : p ≤ N) : Module.Finite R (E₂ p 0) := by
  have layers (i : Fin N) : Module.Finite R
      (conv.Bfilt p i.succ ⧸ (conv.Bfilt p i.castSucc).comap (conv.Bfilt p i.succ).subtype) := by
    obtain ⟨a,b,positive,S,⟨e⟩⟩ := conv.Bfilt_gr p i
    have finite := hE₂ a b positive
    exact Module.Finite.equiv e.symm
  have stage (k : Fin (N + 1)) : Module.Finite R (conv.Bfilt p k) := by
    induction k using Fin.induction with
    | zero => rw [conv.Bfilt_bot]; infer_instance
    | succ i ih => exact finiteLayer (conv.Bfilt_mono p (Fin.castSucc_le_succ i)) ih (layers i)
  have relations := stage (Fin.last N)
  rw [conv.Bfilt_top] at relations
  have edge : Module.Finite R (conv.Einf p 0).carrier := by
    obtain ⟨e⟩ := conv.Hfilt_gr ⟨p, Nat.lt_succ_of_le hp⟩
    have finite := hH p
    exact Module.Finite.equiv e
  have whole := finiteLayer (conv.Einf p 0).hBZ relations edge
  rw [conv.hZ0] at whole
  exact Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule R (E₂ p 0)) ≃ₗ[R] E₂ p 0)

end
end AlgebraicCurves.Foundations.HomologicalAlgebra.Proofs.DoubleComplex_boundedSpectralSequence
end ProofImplementation
