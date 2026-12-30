/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Tactic.Choose

/-! # Clearing denominators simultaneously on a finite affine cover

One common iterate lifts the section on every chart. The pairwise
differences vanish over the prescribed open, so a second common iterate
turns the lifts into a matching family.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.Scheme.AbelianSectionLocalization

private theorem uniform {I : Type*} [Finite I] (P : I → ℕ → Prop)
    (step : ∀ i m n, P i n → P i (m + n)) (start : ∀ i, ∃ n, P i n) :
    ∃ n, ∀ i, P i n := by
  let := Fintype.ofFinite I
  choose degree h using start
  let bound := Finset.univ.sup degree
  refine ⟨bound, fun i => ?_⟩
  have le : degree i ≤ bound := Finset.le_sup (Finset.mem_univ i)
  exact Nat.sub_add_cancel le ▸ step i (bound - degree i) (degree i) (h i)

private theorem finiteCover {X : Scheme.{u}} {U : X.Opens} (compact : IsCompact (U : Set X)) :
    ∃ (I : Type u) (_ : Fintype I) (A : I → X.affineOpens), (⨆ i, (A i).val) = U := by
  obtain ⟨T, hT, e⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp compact
  refine ⟨↥T, hT.fintype, Subtype.val, ?_⟩
  simpa only [iSup_subtype] using e.symm

variable {X : Scheme.{u}} (F : X.Opensᵒᵖ ⥤ Ab.{u})
    (hF : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology (X : Type u)) F) (α : End F)

/-- Restriction of an abelian presheaf section. -/
abbrev res {V W : X.Opens} (h : V ≤ W) : F.obj (op W) → F.obj (op V) :=
  F.map (homOfLE h).op

/-- Action of a power of the chosen endomorphism. -/
abbrev act (n : ℕ) (V : X.Opens) : F.obj (op V) → F.obj (op V) :=
  (α ^ n).asHom.app (op V)

lemma res_res {V W Z : X.Opens} (hVW : V ≤ W) (hZV : Z ≤ V)
    (x : F.obj (op W)) : res F hZV (res F hVW x) = res F (hZV.trans hVW) x :=
  (ConcreteCategory.congr_hom (F.map_comp (homOfLE hVW).op (homOfLE hZV).op) x).symm

lemma res_act {V W : X.Opens} (h : V ≤ W) (n : ℕ) (x : F.obj (op W)) :
    res F h (act F α n W x) = act F α n V (res F h x) :=
  (ConcreteCategory.congr_hom ((α ^ n).asHom.naturality (homOfLE h).op) x).symm

lemma act_add (m n : ℕ) (V : X.Opens) (x : F.obj (op V)) :
    act F α (m + n) V x = act F α m V (act F α n V x) :=
  congrArg (fun e : End F => e.asHom.app (op V) x) (pow_add α m n)

/-- The lifting and vanishing conditions after applying a suitable power. -/
def Clauses (D U : X.Opens) : Prop :=
  (∀ x : F.obj (op (U ⊓ D)), ∃ n : ℕ, ∃ y : F.obj (op U),
    res F inf_le_left y = act F α n (U ⊓ D) x) ∧
  (∀ y : F.obj (op U), res F (inf_le_left : U ⊓ D ≤ U) y = 0 →
    ∃ n : ℕ, act F α n U y = 0)

variable (D : X.Opens) (hlocal : ∀ V : X.affineOpens, Clauses F α D V.val)

include hF hlocal

lemma ker_of_isCompact {U : X.Opens} (hU : IsCompact (U : Set X))
    (y : F.obj (op U)) (hy : res F (inf_le_left : U ⊓ D ≤ U) y = 0) :
    ∃ n : ℕ, act F α n U y = 0 := by
  obtain ⟨I, fintype, A, cover⟩ := finiteCover hU
  let V (i : I) := (A i).val
  have inc (i : I) : V i ≤ U := (le_iSup V i).trans cover.le
  have vanish (i : I) : ∃ n, act F α n (V i) (res F (inc i) y) = 0 := by
    apply (hlocal (A i)).2
    have k := inf_le_inf (inc i) (le_refl D)
    rw [res_res, ← res_res F inf_le_left k, hy]
    exact map_zero (F.map (homOfLE k).op).hom
  obtain ⟨n, hn⟩ := uniform (fun i n => act F α n (V i) (res F (inc i) y) = 0)
    (fun i m n e => by
      rw [act_add, e]
      exact map_zero ((α ^ m).asHom.app (op (V i))).hom) vanish
  let G : TopCat.Sheaf Ab.{u} (TopCat.of (X : Type u)) := ⟨F, hF⟩
  refine ⟨n, G.eq_of_locally_eq' V U (fun i => homOfLE (inc i)) cover.ge _ _ ?_⟩
  intro i
  exact (res_act F α (inc i) n y).trans ((hn i).trans (map_zero (F.map (homOfLE
    (inc i)).op).hom).symm)

private theorem equalize {V : X.Opens} (compact : IsCompact (V : Set X))
    (a b : F.obj (op V)) (agree : res F (inf_le_left : V ⊓ D ≤ V) a = res F inf_le_left b) :
    ∃ n, act F α n V a = act F α n V b := by
  have h : res F (inf_le_left : V ⊓ D ≤ V) (a - b) = 0 :=
    (map_sub (F.map (homOfLE (inf_le_left : V ⊓ D ≤ V)).op).hom a b).trans (sub_eq_zero.mpr agree)
  obtain ⟨n, hn⟩ := ker_of_isCompact F hF α D hlocal compact _ h
  exact ⟨n, sub_eq_zero.mp ((map_sub ((α ^ n).asHom.app (op V)).hom a b).symm.trans hn)⟩

lemma surj_of_qcqs {U : X.Opens} (hU : IsCompact (U : Set X))
    (hqs : IsQuasiSeparated (U : Set X)) (x : F.obj (op (U ⊓ D))) :
    ∃ n : ℕ, ∃ y : F.obj (op U), res F inf_le_left y = act F α n (U ⊓ D) x := by
  obtain ⟨I, fintype, A, cover⟩ := finiteCover hU
  let V (i : I) := (A i).val
  have inc (i : I) : V i ≤ U := (le_iSup V i).trans cover.le
  let B (i : I) := V i ⊓ D
  have into (i : I) : B i ≤ U ⊓ D := inf_le_inf (inc i) le_rfl
  let lifting (i : I) (n : ℕ) := ∃ a : F.obj (op (V i)),
    res F (inf_le_left : B i ≤ V i) a = act F α n (B i) (res F (into i) x)
  have advance (i : I) (m n : ℕ) : lifting i n → lifting i (m + n) := by
    rintro ⟨a, ha⟩
    exact ⟨act F α m _ a, by rw [res_act, ha, act_add]⟩
  obtain ⟨n, hn⟩ := uniform lifting advance (fun i => (hlocal (A i)).1 (res F (into i) x))
  unfold lifting at hn
  choose y hy using hn
  let overlap (p : I × I) := V p.1 ⊓ V p.2
  let left (p : I × I) := res F (inf_le_left : overlap p ≤ V p.1) (y p.1)
  let right (p : I × I) := res F (inf_le_right : overlap p ≤ V p.2) (y p.2)
  have compare (p : I × I) :
      ∃ m, act F α m (overlap p) (left p) = act F α m (overlap p) (right p) := by
    have compact : IsCompact (overlap p : Set X) :=
      hqs (V p.1 : Set X) (V p.2 : Set X) (inc p.1) (V p.1).isOpen (A p.1).property.isCompact
        (inc p.2) (V p.2).isOpen (A p.2).property.isCompact
    apply equalize F hF α D hlocal compact
    have i : overlap p ⊓ D ≤ B p.1 := inf_le_inf inf_le_left le_rfl
    have j : overlap p ⊓ D ≤ B p.2 := inf_le_inf inf_le_right le_rfl
    unfold left right
    rw [res_res, res_res, ← res_res F (inf_le_left : B p.1 ≤ V p.1) i,
      ← res_res F (inf_le_left : B p.2 ≤ V p.2) j, hy, hy, res_act, res_act, res_res, res_res]
  obtain ⟨m, hm⟩ := uniform
    (fun p k => act F α k (overlap p) (left p) = act F α k (overlap p) (right p))
    (fun p k l e => by rw [act_add, act_add, e]) compare
  let G : TopCat.Sheaf Ab.{u} (TopCat.of (X : Type u)) := ⟨F, hF⟩
  let z (i : I) := act F α m (V i) (y i)
  have matchOn : TopCat.Presheaf.IsCompatible F V z := by
    intro i j
    exact (res_act F α inf_le_left m (y i)).trans
      ((hm (i, j)).trans (res_act F α inf_le_right m (y j)).symm)
  obtain ⟨s, hs, _⟩ := G.existsUnique_gluing' V U (fun i => homOfLE (inc i)) cover.ge z matchOn
  have full : U ⊓ D ≤ iSup B := by
    intro t ht
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (cover.ge ht.1)
    exact Opens.mem_iSup.mpr ⟨i, hi, ht.2⟩
  refine ⟨m + n, s, G.eq_of_locally_eq' B _ (fun i => homOfLE (into i)) full _ _ ?_⟩
  intro i
  change res F (into i) (res F inf_le_left s) = res F (into i) (act F α (m + n) _ x)
  have localEq : res F (inc i) s = act F α m (V i) (y i) := hs i
  rw [res_res, ← res_res F (inc i) (inf_le_left : B i ≤ V i), localEq, res_act, hy,
    res_act, act_add]

theorem clauses_of_qcqs {U : X.Opens} (hU : IsCompact (U : Set X))
    (hqs : IsQuasiSeparated (U : Set X)) : Clauses F α D U :=
  ⟨surj_of_qcqs F hF α D hlocal hU hqs, ker_of_isCompact F hF α D hlocal hU⟩

end AlgebraicGeometry.Scheme.AbelianSectionLocalization
