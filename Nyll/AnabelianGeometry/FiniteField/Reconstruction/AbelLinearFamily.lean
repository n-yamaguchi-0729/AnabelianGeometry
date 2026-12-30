/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Finiteness.Basic
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelScalarCoordinates

/-! # Linear combinations with piecewise rational coefficients -/

@[expose] public section

namespace AlgebraicCurve.Constructible

variable {K A B I J V W : Type*} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- A finite expression in fixed vectors with piecewise rational coefficients. -/
inductive LinearFamily (x : I → A →ₐ[K] K) : (I → V) → Prop where
  /-- A fixed vector. -/
  | const (v : V) : LinearFamily x (fun _ => v)
  /-- A sum of two families. -/
  | add {f g : I → V} (hf : LinearFamily x f) (hg : LinearFamily x g) :
      LinearFamily x (fun i => f i + g i)
  /-- A scalar multiple of a family. -/
  | smul {f : I → V} {c : I → K} (hf : LinearFamily x f) (hc : Scalar x c) :
      LinearFamily x (fun i => c i • f i)

namespace LinearFamily

variable {x : I → A →ₐ[K] K} {y : J → B →ₐ[K] K} {f g : I → V}

theorem congr (hf : LinearFamily x f) (he : ∀ i, f i = g i) : LinearFamily x g :=
  funext he ▸ hf

theorem subst (hf : LinearFamily x f) {u : J → I} (hu : Coordinates y x u) :
    LinearFamily y (fun j => f (u j)) := by
  induction hf with
  | const v => exact const v
  | add _ _ ih ih' => exact ih.add ih'
  | smul _ hc ih => exact ih.smul (hc.subst hu)

theorem neg (hf : LinearFamily x f) : LinearFamily x (fun i => -f i) :=
  (hf.smul (Scalar.const x (-1))).congr fun _ => neg_one_smul K _

theorem sub (hf : LinearFamily x f) (hg : LinearFamily x g) :
    LinearFamily x (fun i => f i - g i) :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg _ _).symm

theorem map (hf : LinearFamily x f) (L : V →ₗ[K] W) :
    LinearFamily x (fun i => L (f i)) := by
  induction hf with
  | const v => exact const (L v)
  | add _ _ ih ih' => exact (ih.add ih').congr fun _ => (map_add L _ _).symm
  | smul _ hc ih => exact (ih.smul hc).congr fun _ => (map_smul L _ _).symm

theorem eval (hf : LinearFamily x f) (L : I → V →ₗ[K] K)
    (hL : ∀ v, Scalar x (fun i => L i v)) : Scalar x (fun i => L i (f i)) := by
  induction hf with
  | const v => exact hL v
  | add _ _ ih ih' => exact (ih.add ih').congr fun i => (map_add (L i) _ _).symm
  | smul _ hc ih =>
    refine (hc.mul ih).congr ?_
    intro i
    rw [map_smul, smul_eq_mul]

theorem coord (hf : LinearFamily x f) (L : V →ₗ[K] K) :
    Scalar x (fun i => L (f i)) :=
  hf.eval (fun _ => L) (fun v => Scalar.const x (L v))

theorem to_submodule {U : Submodule K V} {f : I → U}
    (h : LinearFamily x (fun i => (f i).val)) : LinearFamily x f := by
  obtain ⟨L, hL⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine (h.map L).congr ?_
  intro i
  exact DFunLike.congr_fun hL (f i)

theorem bounded (hf : LinearFamily x f) :
    ∃ U : Submodule K V, U.FG ∧ ∀ i, f i ∈ U := by
  induction hf with
  | const v =>
    exact ⟨_, Submodule.fg_span_singleton v, fun _ => Submodule.subset_span rfl⟩
  | add _ _ ih ih' =>
    obtain ⟨U, hu, hm⟩ := ih
    obtain ⟨U', hu', hm'⟩ := ih'
    exact ⟨_, hu.sup hu', fun i => Submodule.add_mem_sup (hm i) (hm' i)⟩
  | smul _ _ ih =>
    obtain ⟨U, hu, hm⟩ := ih
    exact ⟨_, hu, fun i => U.smul_mem _ (hm i)⟩

end LinearFamily

end AlgebraicCurve.Constructible
