/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Tate.PrimePower
public import Nyll.AbelianVarieties.Tate.Basis
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Functor.OfSequence

/-! # Tate module functor and finite conditions -/

@[expose] public section

universe u v w z

namespace TateModule
variable (p : ℕ) [Fact p.Prime] {M : Type u} {N : Type v} [AddCommGroup M] [AddCommGroup N]

omit [Fact p.Prime] in
theorem levels {x y : TateModule p M} (h : ∀ n, proj p M n x = proj p M n y) : x = y :=
  Subtype.ext (funext h)

omit [Fact p.Prime] in
open CategoryTheory in
/-- Stable finite-level constraints admit a simultaneous solution. -/
theorem exists_satisfying (P : ℕ → M → Prop)
    (finite : ∀ n, Finite (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)))
    (solvable : ∀ n : ℕ, ∃ x : M, ((p ^ n : ℕ) : ℤ) • x = 0 ∧ P n x)
    (step : ∀ n x, P (n + 1) x → P n ((p : ℤ) • x)) :
    ∃ x : TateModule p M, ∀ n, P n (proj p M n x) := by
  let S (n : ℕ) := {a : Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ) // P n a.val}
  let down (n : ℕ) (a : S (n + 1)) : S n := ⟨mulP p M n a.val, step n _ a.property⟩
  let diagram : ℕᵒᵖ ⥤ Type u := Functor.ofOpSequence fun n => TypeCat.ofHom (down n)
  have : ∀ j : ℕᵒᵖ, Finite (diagram.obj j) := by
    intro j
    have := finite j.unop
    exact Finite.of_injective (fun a : S j.unop => a.val) Subtype.val_injective
  have : ∀ j : ℕᵒᵖ, Nonempty (diagram.obj j) := by
    intro j
    obtain ⟨m, killed, ok⟩ := solvable j.unop
    exact ⟨⟨⟨m, (Submodule.mem_torsionBy_iff _ _).mpr killed⟩, ok⟩⟩
  obtain ⟨family, natural⟩ := _root_.nonempty_sections_of_finite_inverse_system diagram
  let a (n : ℕ) : S n := family (Opposite.op n)
  have coherent (n : ℕ) : down n (a (n + 1)) = a n := by
    have eq := natural (homOfLE (Nat.le_succ n)).op
    have transition : diagram.map (homOfLE (Nat.le_succ n)).op = TypeCat.ofHom (down n) :=
      Functor.ofOpSequence_map_homOfLE_succ _ n
    rw [transition] at eq
    exact eq
  refine ⟨⟨fun n => (a n).val.val, fun n => ⟨?_, ?_⟩⟩, fun n => (a n).property⟩
  · exact (Submodule.mem_torsionBy_iff _ _).mp (a n).val.property
  · exact congrArg (fun b : S n => b.val.val) (coherent n)

/-- Postcompose the projections with an additive homomorphism. -/
def map (f : M →+ N) : TateModule p M →ₗ[ℤ_[p]] TateModule p N where
  toFun x := ⟨fun n => f (proj p M n x), fun n =>
    ⟨(map_zsmul f _ _).symm.trans ((congrArg f (torsion x n)).trans f.map_zero),
      (map_zsmul f _ _).symm.trans (congrArg f (compat x n))⟩⟩
  map_add' x y := levels p fun n => f.map_add (proj p M n x) (proj p M n y)
  map_smul' r x := levels p fun n => map_zsmul f ((r.appr n : ℕ) : ℤ) (proj p M n x)

@[simp] theorem map_apply (f : M →+ N) (x : TateModule p M) (n : ℕ) :
    ((map p f x : TateModule p N) : ℕ → N) n = f ((x : ℕ → M) n) :=
  rfl

theorem undo (e : M ≃+ N) (x : TateModule p M) :
    map p e.symm.toAddMonoidHom (map p e.toAddMonoidHom x) = x :=
  levels p fun n => e.symm_apply_apply (proj p M n x)

/-- The linear equivalence on Tate modules induced by an additive equivalence. -/
def congr (e : M ≃+ N) : TateModule p M ≃ₗ[ℤ_[p]] TateModule p N :=
  { map p e.toAddMonoidHom with
    invFun := map p e.symm.toAddMonoidHom
    left_inv := undo p e
    right_inv := undo p e.symm }

theorem map_surjective_of_surjective_on_torsion (f : M →+ N)
    (hfinite : ∀ n : ℕ, Finite (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)))
    (hlift : ∀ (n : ℕ) (y : N), ((p ^ n : ℕ) : ℤ) • y = 0 →
      ∃ x : M, ((p ^ n : ℕ) : ℤ) • x = 0 ∧ f x = y) :
    Function.Surjective (map p f) :=
  fun y => by
    obtain ⟨x, hx⟩ := exists_satisfying p (fun n m => f m = (y : ℕ → N) n) hfinite
      (fun n => hlift n _ (torsion y n))
      (fun n m hm => (map_zsmul f _ m).trans ((congrArg ((p : ℤ) • ·) hm).trans (compat y n)))
    exact ⟨x, levels p hx⟩

section Action
variable {p} {G : Type v} [Monoid G] [DistribMulAction G M]

variable (p M G) in
/-- The representation on the Tate module induced by the group action. -/
noncomputable def rep : G →* Module.End ℤ_[p] (TateModule p M) where
  toFun g := map p (DistribSMul.toAddMonoidHom M g)
  map_one' := LinearMap.ext fun x => levels p fun n => one_smul G (proj p M n x)
  map_mul' g h := LinearMap.ext fun x => levels p fun n => mul_smul g h (proj p M n x)

@[simp] theorem rep_apply (g : G) (x : TateModule p M) (n : ℕ) :
    ((rep p M G g x : TateModule p M) : ℕ → M) n = g • (x : ℕ → M) n :=
  rfl

theorem rep_eq_one_of_forall_torsionBy (g : G)
    (h : ∀ n : ℕ, ∀ m ∈ Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ), g • m = m) :
    rep p M G g = 1 :=
  LinearMap.ext fun x => levels p fun n => h n _ (proj_mem_torsionBy n x)

theorem rep_eq_one_iff_forall_torsionBy (r : ℕ)
    (hcard : ∀ n : ℕ,
      Nat.card (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r) (g : G) :
    rep p M G g = 1 ↔
      ∀ n : ℕ, ∀ m ∈ Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ), g • m = m :=
  by
    refine ⟨?_, rep_eq_one_of_forall_torsionBy g⟩
    intro acts n m hm
    obtain ⟨x, rfl⟩ := exists_proj_eq_of_mem_torsionBy p r hcard n m hm
    exact congrArg (fun T : Module.End ℤ_[p] (TateModule p M) => proj p M n (T x)) acts

end Action

theorem map_rep {G : Type w} {H : Type z} [Monoid G] [Monoid H]
    [DistribMulAction G M] [DistribMulAction H N]
    (f : M →+ N) (g : G) (h : H) (hf : ∀ m, f (g • m) = h • f m)
    (x : TateModule p M) :
    map p f (rep p M G g x) = rep p N H h (map p f x) :=
  levels p fun n => hf (proj p M n x)

private theorem fixed_transfer {G : Type w} {H : Type z} [Monoid G] [Monoid H]
    [DistribMulAction G M] [DistribMulAction H N]
    (e : M ≃+ N) (g : G) (h : H) (he : ∀ m, e (g • m) = h • e m)
    (fixed : rep p M G g = 1) : rep p N H h = 1 := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (congr p e).surjective y
  exact (map_rep p e.toAddMonoidHom g h he x).symm.trans
    (congrArg (fun T : Module.End ℤ_[p] (TateModule p M) => map p e.toAddMonoidHom (T x)) fixed)

theorem rep_eq_one_iff_of_equivariant {G : Type w} {H : Type z} [Monoid G] [Monoid H]
    [DistribMulAction G M] [DistribMulAction H N]
    (e : M ≃+ N) (g : G) (h : H) (he : ∀ m, e (g • m) = h • e m) :
    rep p M G g = 1 ↔ rep p N H h = 1 :=
  ⟨fixed_transfer p e g h he, fixed_transfer p e.symm h g (fun y => by
    apply e.injective
    rw [he, e.apply_symm_apply, e.apply_symm_apply])⟩

end TateModule
