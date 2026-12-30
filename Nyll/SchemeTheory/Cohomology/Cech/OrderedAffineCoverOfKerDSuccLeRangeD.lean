/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverOf
public import Mathlib.RingTheory.LocalProperties.Submodule
public import Mathlib.RingTheory.Localization.Away.Basic
import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafCoherence
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Choose

/-!
# Acyclicity on an affine open

Extend ordered cocycles to all tuples via Stacks 01FJ. Prepending one chart gives a
primitive over that chart. We clear denominators on each intersection and show that
the ideal of scalars sending a fixed cocycle to a boundary is the unit ideal.
-/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
  {W : V.Opens}

namespace OModulePresheaf

variable (F : OModulePresheaf π) (K : V.OrderedAffineCoverOf W)

namespace OrderedDescent

private abbrev C (p : ℕ) := ∀ s : K.Idx p, F.obj (K.inter s)

private def δ (p : ℕ) : C F K p →+ C F K (p + 1) :=
  (F.orderedD K.U p).toAddMonoidHom

private theorem eval {p : ℕ} (x : C F K p) (s : K.Idx (p + 1)) :
    δ F K p x s = ∑ j : Fin (p + 2),
      ((-1 : ℤ) ^ j.val) • F.res (CechCochains.inter_le_omit K.U s.val j) (x (K.face s j)) := rfl

private def scalar {p : ℕ} (s : K.Idx p) : Γ(V, W) →+* Γ(V, K.inter s) :=
  (V.presheaf.map (homOfLE (K.inter_le_base s)).op).hom

private def scale {p : ℕ} (f : Γ(V, W)) (x : C F K p) : C F K p :=
  fun s => scalar K s f • x s

private theorem δ_scale {p : ℕ} (f : Γ(V, W)) (x : C F K p) :
    δ F K p (scale F K f x) = scale F K f (δ F K p x) := by
  funext s
  rw [eval]
  change _ = scalar K s f • δ F K p x s
  let : Module Γ(V, K.inter s) (F.obj (K.inter s)) := F.moduleSections _
  rw [eval]
  have distribute (g : Fin (p + 2) → F.obj (K.inter s)) :
      scalar K s f • ∑ j, g j = ∑ j, scalar K s f • g j := Finset.smul_sum
  erw [distribute]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [scale, scalar]
  erw [F.res_smul, ← CommRingCat.comp_apply, ← V.presheaf.map_comp, smul_comm]
  rfl

private def annihilator {p : ℕ} (z : C F K (p + 1)) : Ideal Γ(V, W) where
  carrier := {f | ∃ x, δ F K p x = scale F K f z}
  zero_mem' := ⟨0, by rw [map_zero]; funext s; simp only [scale, map_zero, zero_smul,
    Pi.zero_apply]⟩
  add_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨x + y, ?_⟩
    rw [map_add, hx, hy]
    funext s
    simp only [Pi.add_apply, scale, map_add, add_smul]
  smul_mem' := by
    rintro a b ⟨x, hx⟩
    refine ⟨scale F K a x, ?_⟩
    rw [δ_scale, hx]
    funext s
    simp only [scale, smul_eq_mul, map_mul, mul_smul]

private abbrev meet {q : ℕ} (t : Fin q → K.ι) :=
  CechCochains.inter (X := TopCat.of V) K.U t

private theorem prepend {p : ℕ} (s : K.Idx p) (a : K.ι) {T : V.Opens}
    (hs : T ≤ K.inter s) (ha : T ≤ K.U a) : T ≤ meet K (Fin.cons a s.val) := by
  refine le_iInf fun j => ?_
  cases j using Fin.cases with
  | zero => exact ha
  | succ j =>
    rw [Fin.cons_succ]
    exact hs.trans (K.inter_le s j)

private theorem omit_after {p : ℕ} (s : K.Idx (p + 1)) (a : K.ι) (j : Fin (p + 2)) :
    (Fin.cons a s.val : Fin (p + 3) → K.ι) ∘ j.succ.succAbove = Fin.cons a (K.face s j).val := by
  funext k
  cases k using Fin.cases with
  | zero => rw [Function.comp_apply, Fin.succ_succAbove_zero, Fin.cons_zero, Fin.cons_zero]
  | succ k =>
    rw [Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ]
    rfl

private theorem contract {p : ℕ} (z : C F K (p + 1)) (hz : δ F K (p + 1) z = 0)
    (a : K.ι) (s : K.Idx (p + 1)) {T : V.Opens} (hs : T ≤ K.inter s) (ha : T ≤ K.U a) :
    F.res hs (z s) = ∑ j : Fin (p + 2), ((-1 : ℤ) ^ j.val) •
      F.res (prepend K (K.face s j) a (hs.trans (CechCochains.inter_le_omit K.U s.val j)) ha)
        (CechCochains.c K.U F.cechAb (p + 1) z (Fin.cons a (K.face s j).val)) := by
  let y := CechCochains.c K.U F.cechAb (p + 1) z
  have hy : CechCochains.cechD K.U F.cechAb (p + 1) y = 0 := by
    change CechCochains.ordD K.U F.cechAb (p + 1) z = 0 at hz
    unfold y
    erw [← CechCochains.c_chainMap, hz, map_zero]
  let t : Fin (p + 3) → K.ι := Fin.cons a s.val
  have h : (∑ k : Fin (p + 3), ((-1 : ℤ) ^ k.val) •
      F.res (CechCochains.inter_le_omit (X := TopCat.of V) K.U t k) (y (t ∘ k.succAbove))) = 0 :=
    congrFun hy t
  have e := congrArg (F.res (prepend K s a hs ha)) h
  rw [Fin.sum_univ_succ] at e
  erw [map_add] at e
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ,
    pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, map_neg, map_sum,
    map_zsmul, map_zero, ← sub_eq_add_neg, sub_eq_zero] at e
  erw [F.res_res] at e
  have eq (u v : Fin (p + 2) → K.ι) (he : u = v) (hu : T ≤ meet K u) (hv : T ≤ meet K v) :
      F.res hu (y u) = F.res hv (y v) := by subst v; rfl
  have first : t ∘ (0 : Fin (p + 3)).succAbove = s.val := by
    funext j
    simp only [t, Function.comp_apply, Fin.succAbove_zero, Fin.cons_succ]
  have start : y s.val = z s := CechCochains.c_on_ord K.U F.cechAb z s
  rw [← start]
  refine (eq _ _ first ((prepend K s a hs ha).trans
    (CechCochains.inter_le_omit (X := TopCat.of V) K.U t 0)) hs).symm.trans (e.trans ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [F.res_res]
  exact congrArg (((-1 : ℤ) ^ j.val) • ·) (eq _ _ (omit_after K s a j) _ _)

private theorem basic [IsSeparated π] (hF : F.IsQuasicoherent) {p : ℕ}
    (z : C F K (p + 1)) (hz : δ F K (p + 1) z = 0)
    (a : K.ι) (f : Γ(V, W)) (hf : V.basicOpen f ≤ K.U a) :
    f ∈ (annihilator F K z).radical := by
  let chart {q : ℕ} (s : K.Idx q) : V.affineOpens :=
    ⟨K.inter s, Stacks.Cech.inter_isAffineOpen π K.U K.isAffineOpen s.val⟩
  have into {q : ℕ} (s : K.Idx q) : V.basicOpen (scalar K s f) ≤ K.U a := by
    unfold scalar
    rw [Scheme.basicOpen_res]
    exact inf_le_right.trans hf
  let localSection (s : K.Idx p) : F.obj (V.basicOpen (scalar K s f)) :=
    F.res (prepend K s a (V.basicOpen_le _) (into s))
      (CechCochains.c K.U F.cechAb (p + 1) z (Fin.cons a s.val))
  obtain ⟨m, hm⟩ := (Filter.eventually_all.mpr fun s : K.Idx p =>
    eventually_lifts hF (chart s) (scalar K s f) (localSection s)).exists
  choose x hx using hm
  have error (s : K.Idx (p + 1)) :
      F.res (V.basicOpen_le (scalar K s f)) (δ F K p x s - scale F K (f ^ m) z s) = 0 := by
    let T := V.basicOpen (scalar K s f)
    let i : T ≤ K.inter s := V.basicOpen_le _
    erw [map_sub, sub_eq_zero, eval, map_sum]
    change _ = F.res i (scalar K s (f ^ m) • z s)
    rw [F.res_smul, contract F K z hz a s i (into s), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let r := K.face s j
    have hT : T ≤ V.basicOpen (scalar K r f) := by
      dsimp only [T, scalar]
      rw [Scheme.basicOpen_res, Scheme.basicOpen_res]
      exact inf_le_inf_right _ (CechCochains.inter_le_omit K.U s.val j)
    have lift := congrArg (F.res hT) (hx r)
    change F.res hT (F.res (V.basicOpen_le (scalar K r f)) (x r)) =
      F.res hT ((V.presheaf.map (homOfLE (V.basicOpen_le (scalar K r f))).op).hom
        (scalar K r f ^ m) • localSection r) at lift
    dsimp only [localSection] at lift
    erw [F.res_res, F.res_smul, F.res_res, ← map_pow] at lift
    dsimp only [scalar] at lift
    erw [← CommRingCat.comp_apply, ← V.presheaf.map_comp,
      ← CommRingCat.comp_apply, ← V.presheaf.map_comp] at lift
    erw [map_zsmul, F.res_res, smul_comm ((V.presheaf.map (homOfLE i).op).hom _)]
    dsimp only [scalar]
    erw [← CommRingCat.comp_apply, ← V.presheaf.map_comp]
    exact congrArg (((-1 : ℤ) ^ j.val) • ·) lift
  obtain ⟨n, hn⟩ := (Filter.eventually_all.mpr fun s : K.Idx (p + 1) =>
    eventually_killed hF (chart s) (scalar K s f) _ (error s)).exists
  refine ⟨n + m, scale F K (f ^ n) x, ?_⟩
  rw [δ_scale, pow_add]
  funext s
  have h : (scalar K s f ^ n) • (δ F K p x s - scalar K s (f ^ m) • z s) = 0 := hn s
  rw [smul_sub, sub_eq_zero] at h
  simp only [scale, map_mul, mul_smul, map_pow] at h ⊢
  exact h

private theorem exact_on_affine [IsSeparated π] (hF : F.IsQuasicoherent) (hW : IsAffineOpen W)
    {p : ℕ} (z : C F K (p + 1)) (hz : δ F K (p + 1) z = 0) :
    ∃ x, δ F K p x = z := by
  let I := annihilator F K z
  have top : I = ⊤ := by
    apply Ideal.radical_eq_top.mp
    have cover : Ideal.span (I.radical : Set Γ(V, W)) = ⊤ := by
      rw [← hW.iSup_basicOpen_eq_self_iff]
      refine le_antisymm (iSup_le fun r => V.basicOpen_le _) ?_
      intro x hx
      obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (K.iSup_eq.ge hx)
      obtain ⟨f, hf, hxf⟩ := hW.exists_basicOpen_le ⟨x, ha⟩ hx
      exact Opens.mem_iSup.mpr ⟨⟨f, basic F K hF z hz a f hf⟩, hxf⟩
    exact top_unique (cover.ge.trans (Ideal.span_le.mpr (Set.Subset.refl _)))
  have one : (1 : Γ(V, W)) ∈ I := by rw [top]; exact Submodule.mem_top
  obtain ⟨x, hx⟩ := one
  refine ⟨x, hx.trans ?_⟩
  funext s
  simp only [scale, map_one, one_smul]

end OrderedDescent

open OrderedDescent in
theorem exists_primitive [IsSeparated π] (hF : F.IsQuasicoherent) (hW : IsAffineOpen W)
    (p : ℕ) (z : ∀ s : K.Idx (p + 1), F.obj (K.inter s))
    (hz : ∀ s : K.Idx (p + 2), (∑ j : Fin (p + 3), ((-1 : ℤ) ^ j.val) •
      F.res (CechCochains.inter_le_omit K.U s.val j) (z (K.face s j))) = 0) :
    ∃ x : ∀ s : K.Idx p, F.obj (K.inter s), ∀ s : K.Idx (p + 1),
      (∑ j : Fin (p + 2), ((-1 : ℤ) ^ j.val) •
        F.res (CechCochains.inter_le_omit K.U s.val j) (x (K.face s j))) = z s := by
  obtain ⟨x, hx⟩ := exact_on_affine F K hF hW z
    (funext fun s => (eval F K z s).trans (hz s))
  exact ⟨x, fun s => (eval F K x s).symm.trans (congrFun hx s)⟩

end OModulePresheaf

theorem Scheme.OrderedAffineCoverOf.ker_d_succ_le_range_d_of_isAffineOpen
    (π : V ⟶ Spec (.of R)) [IsSeparated π] (K : V.OrderedAffineCoverOf W)
    (hW : IsAffineOpen W) (p : ℕ) :
    let := Scheme.OrderedAffineCoverOf.moduleSections π
    LinearMap.ker (K.d π (p + 1)) ≤ LinearMap.range (K.d π p) :=
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  by
    intro _ z hz
    obtain ⟨x, hx⟩ := OModulePresheaf.exists_primitive (OModulePresheaf.unit π) K
      (OModulePresheaf.isQuasicoherent_unit π) hW p z
      (fun s => (K.d_apply π (p + 1) z s).symm.trans (congrFun (LinearMap.mem_ker.mp hz) s))
    exact ⟨x, funext fun s => (K.d_apply π p x s).trans (hx s)⟩

end AlgebraicGeometry
