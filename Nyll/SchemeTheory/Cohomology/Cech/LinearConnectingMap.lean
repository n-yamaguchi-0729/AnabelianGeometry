/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.SnakeLemma
public import Mathlib.LinearAlgebra.Quotient.Basic
public import StacksFrontier.Topology.Sheaves.Cohomology.CechKunneth.Kunneth

/-!
# Connecting maps for Čech cochains

Use two rows of the module snake lemma. The first row consists of cochains
in degree q and the second of cocycles in degree q+1. The vertical cokernel
on the left is then already cohomology. A boundary in the right column lifts
to a boundary in the middle, so the connecting map descends to the quotient.
-/

@[expose] public noncomputable section

namespace LinearCech

universe u

variable {R : Type u} [CommRing R]
  {A B C : ℕ → Type u} [∀ q, AddCommGroup (A q)] [∀ q, Module R (A q)]
  [∀ q, AddCommGroup (B q)] [∀ q, Module R (B q)]
  [∀ q, AddCommGroup (C q)] [∀ q, Module R (C q)]
  (a : ∀ q, A q →ₗ[R] A (q + 1)) (b : ∀ q, B q →ₗ[R] B (q + 1))
  (c : ∀ q, C q →ₗ[R] C (q + 1))

/-- Boundaries viewed as cycles in the next degree. -/
abbrev boundaries (q : ℕ) :=
  (LinearMap.range (a q)).comap (LinearMap.ker (a (q + 1))).subtype

/-- Cohomology in the next degree. -/
abbrev Next (q : ℕ) := ↥(LinearMap.ker (a (q + 1))) ⧸ boundaries a q

/-- The differential with codomain restricted to cycles. -/
def intoCycles (sq : ∀ q, a (q + 1) ∘ₗ a q = 0) (q : ℕ) :
    A q →ₗ[R] LinearMap.ker (a (q + 1)) :=
  (a q).codRestrict _ fun x => LinearMap.mem_ker.mpr (LinearMap.congr_fun (sq q) x)

theorem exact_in (sq : ∀ q, a (q + 1) ∘ₗ a q = 0) (q : ℕ) :
    Function.Exact (LinearMap.ker (a q)).subtype (intoCycles a sq q) := by
  intro x
  constructor
  · exact fun h => ⟨⟨x, LinearMap.mem_ker.mpr (congrArg Subtype.val h)⟩, rfl⟩
  · rintro ⟨z, rfl⟩
    exact Subtype.ext (LinearMap.mem_ker.mp z.property)

theorem exact_out (sq : ∀ q, a (q + 1) ∘ₗ a q = 0) (q : ℕ) :
    Function.Exact (intoCycles a sq q) (boundaries a q).mkQ := by
  apply LinearMap.exact_iff.mpr
  rw [Submodule.ker_mkQ]
  exact (LinearMap.range_codRestrict _ _ _).symm

variable (f : ∀ q, A q →ₗ[R] B q)
  (hf : ∀ q, f (q + 1) ∘ₗ a q = b q ∘ₗ f q)

/-- The induced map on cycles. -/
def cyclesMap (q : ℕ) : LinearMap.ker (a q) →ₗ[R] LinearMap.ker (b q) :=
  (f q).restrict fun x hx => LinearMap.mem_ker.mpr <| by
    rw [← LinearMap.comp_apply, ← hf, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]

/-- The induced map on next-degree cohomology. -/
def nextMap (q : ℕ) : Next a q →ₗ[R] Next b q :=
  Submodule.mapQ _ _ (cyclesMap a b f hf (q + 1)) fun x hx => by
    obtain ⟨y, hy⟩ := Submodule.mem_comap.mp hx
    refine Submodule.mem_comap.mpr ⟨f q y, ?_⟩
    rw [← LinearMap.comp_apply, ← hf, LinearMap.comp_apply, hy]
    rfl

theorem square (sa : ∀ q, a (q + 1) ∘ₗ a q = 0)
    (sb : ∀ q, b (q + 1) ∘ₗ b q = 0) (q : ℕ) :
    cyclesMap a b f hf (q + 1) ∘ₗ intoCycles a sa q = intoCycles b sb q ∘ₗ f q :=
  LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (hf q) x)

/-- A degreewise short exact sequence of cochain complexes. -/
structure Sequence where
  /-- The inclusion of the left complex. -/
  inc : ∀ q, A q →ₗ[R] B q
  /-- The projection to the right complex. -/
  proj : ∀ q, B q →ₗ[R] C q
  /-- The inclusion commutes with the differentials. -/
  inc_comm : ∀ q, inc (q + 1) ∘ₗ a q = b q ∘ₗ inc q
  /-- The projection commutes with the differentials. -/
  proj_comm : ∀ q, proj (q + 1) ∘ₗ b q = c q ∘ₗ proj q
  /-- The inclusion is injective in each degree. -/
  injective : ∀ q, Function.Injective (inc q)
  /-- The projection is surjective in each degree. -/
  surjective : ∀ q, Function.Surjective (proj q)
  /-- The rows are exact in the middle. -/
  row : ∀ q, Function.Exact (inc q) (proj q)
  /-- The left differential squares to zero. -/
  left_sq : ∀ q, a (q + 1) ∘ₗ a q = 0
  /-- The middle differential squares to zero. -/
  mid_sq : ∀ q, b (q + 1) ∘ₗ b q = 0
  /-- The right differential squares to zero. -/
  right_sq : ∀ q, c (q + 1) ∘ₗ c q = 0

namespace Sequence

variable {a b c} (S : Sequence a b c)

/-- Inclusion on cycles. -/
abbrev inclZ := cyclesMap a b S.inc S.inc_comm
/-- Projection on cycles. -/
abbrev projZ := cyclesMap b c S.proj S.proj_comm
/-- Inclusion on cohomology. -/
abbrev inclH := nextMap a b S.inc S.inc_comm
/-- Projection on cohomology. -/
abbrev projH := nextMap b c S.proj S.proj_comm

theorem injZ (q : ℕ) : Function.Injective (S.inclZ q) :=
  fun _ _ h => Subtype.ext (S.injective q (congrArg Subtype.val h))

theorem exactZ (q : ℕ) : Function.Exact (S.inclZ q) (S.projZ q) := by
  intro x
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (S.row q x.val).mp (congrArg Subtype.val h)
    refine ⟨⟨y, LinearMap.mem_ker.mpr (S.injective (q + 1) ?_)⟩, Subtype.ext hy⟩
    rw [← LinearMap.comp_apply, S.inc_comm, LinearMap.comp_apply, hy,
      LinearMap.mem_ker.mp x.property, map_zero]
  · rintro ⟨y, rfl⟩
    exact Subtype.ext ((S.row q _).mpr ⟨y.val, rfl⟩)

theorem middle (q : ℕ) : LinearMap.ker (S.projH q) ≤ LinearMap.range (S.inclH q) := by
  intro z hz
  obtain ⟨x, rfl⟩ := (boundaries b q).mkQ_surjective z
  have h : (boundaries c q).mkQ (S.projZ (q + 1) x) = 0 := LinearMap.mem_ker.mp hz
  obtain ⟨y, hy⟩ := (exact_out c S.right_sq q _).mp h
  obtain ⟨w, rfl⟩ := S.surjective q y
  have lift : S.projZ (q + 1) (x - intoCycles b S.mid_sq q w) = 0 := by
    rw [map_sub, sub_eq_zero, ← hy]
    exact (LinearMap.congr_fun (square b c S.proj S.proj_comm S.mid_sq S.right_sq q) w).symm
  obtain ⟨v, hv⟩ := (S.exactZ (q + 1) _).mp lift
  refine ⟨(boundaries a q).mkQ v, ?_⟩
  change (boundaries b q).mkQ (S.inclZ (q + 1) v) = _
  rw [hv, map_sub, (exact_out b S.mid_sq q _).mpr ⟨w, rfl⟩, sub_zero]

/-- The connecting map on cocycles before passing to the quotient. -/
def deltaZ (q : ℕ) : LinearMap.ker (c q) →ₗ[R] Next a q :=
  SnakeLemma.δ' (intoCycles a S.left_sq q) (intoCycles b S.mid_sq q) (intoCycles c S.right_sq q)
    (S.inc q) (S.proj q) (S.row q) (S.inclZ (q + 1)) (S.projZ (q + 1)) (S.exactZ (q + 1))
    (square a b S.inc S.inc_comm S.left_sq S.mid_sq q)
    (square b c S.proj S.proj_comm S.mid_sq S.right_sq q)
    _ (exact_in c S.right_sq q) _ (exact_out a S.left_sq q)
    (S.surjective q) (S.injZ (q + 1))

theorem before (q : ℕ) : Function.Exact (S.projZ q) (S.deltaZ q) :=
  SnakeLemma.exact_δ'_right (intoCycles a S.left_sq q) (intoCycles b S.mid_sq q)
    (intoCycles c S.right_sq q) (S.inc q) (S.proj q) (S.row q)
    (S.inclZ (q + 1)) (S.projZ (q + 1)) (S.exactZ (q + 1))
    (square a b S.inc S.inc_comm S.left_sq S.mid_sq q)
    (square b c S.proj S.proj_comm S.mid_sq S.right_sq q)
    _ (exact_in b S.mid_sq q) _ (exact_in c S.right_sq q) _ (exact_out a S.left_sq q)
    (S.surjective q) (S.injZ (q + 1)) (S.projZ q) (LinearMap.ext fun _ => rfl) Subtype.val_injective

theorem after (q : ℕ) : Function.Exact (S.deltaZ q) (S.inclH q) :=
  SnakeLemma.exact_δ'_left (intoCycles a S.left_sq q) (intoCycles b S.mid_sq q)
    (intoCycles c S.right_sq q) (S.inc q) (S.proj q) (S.row q)
    (S.inclZ (q + 1)) (S.projZ (q + 1)) (S.exactZ (q + 1))
    (square a b S.inc S.inc_comm S.left_sq S.mid_sq q)
    (square b c S.proj S.proj_comm S.mid_sq S.right_sq q)
    _ (exact_in c S.right_sq q) _ (exact_out a S.left_sq q) _ (exact_out b S.mid_sq q)
    (S.surjective q) (S.injZ (q + 1)) (S.inclH q) (LinearMap.ext fun _ => rfl)
    (boundaries a q).mkQ_surjective

/-- The connecting homomorphism in cohomology. -/
def delta (q : ℕ) : Next c q →ₗ[R] Next a (q + 1) :=
  (boundaries c q).liftQ (S.deltaZ (q + 1)) fun x hx => by
    obtain ⟨y, hy⟩ := Submodule.mem_comap.mp hx
    obtain ⟨w, rfl⟩ := S.surjective q y
    refine LinearMap.mem_ker.mpr ((S.before (q + 1) x).mpr
      ⟨intoCycles b S.mid_sq q w, Subtype.ext ?_⟩)
    exact (LinearMap.congr_fun (S.proj_comm q) w).trans hy

theorem before_delta (q : ℕ) :
    LinearMap.ker (S.delta q) ≤ LinearMap.range (S.projH q) := by
  intro z hz
  obtain ⟨x, rfl⟩ := (boundaries c q).mkQ_surjective z
  obtain ⟨y, hy⟩ := (S.before (q + 1) x).mp (LinearMap.mem_ker.mp hz)
  exact ⟨(boundaries b q).mkQ y, congrArg (boundaries c q).mkQ hy⟩

theorem after_delta (q : ℕ) :
    LinearMap.ker (S.inclH (q + 1)) ≤ LinearMap.range (S.delta q) := by
  intro z hz
  obtain ⟨x, hx⟩ := (S.after (q + 1) z).mp (LinearMap.mem_ker.mp hz)
  exact ⟨(boundaries c q).mkQ x, hx⟩

theorem exactH (q : ℕ) : Function.Exact (S.inclH q) (S.projH q) := by
  refine LinearMap.exact_iff.mpr (le_antisymm (S.middle q) ?_)
  rintro _ ⟨z, rfl⟩
  obtain ⟨x, rfl⟩ := (boundaries a q).mkQ_surjective z
  have hz : S.projZ (q + 1) (S.inclZ (q + 1) x) = 0 := (S.exactZ (q + 1) _).mpr ⟨x, rfl⟩
  exact LinearMap.mem_ker.mpr ((congrArg (boundaries c q).mkQ hz).trans (map_zero _))

theorem exactBefore (q : ℕ) : Function.Exact (S.projH q) (S.delta q) := by
  refine LinearMap.exact_iff.mpr (le_antisymm (S.before_delta q) ?_)
  rintro _ ⟨z, rfl⟩
  obtain ⟨x, rfl⟩ := (boundaries b q).mkQ_surjective z
  change S.deltaZ (q + 1) (S.projZ (q + 1) x) = 0
  exact (S.before (q + 1) _).mpr ⟨x, rfl⟩

theorem exactAfter (q : ℕ) : Function.Exact (S.delta q) (S.inclH (q + 1)) := by
  refine LinearMap.exact_iff.mpr (le_antisymm (S.after_delta q) ?_)
  rintro _ ⟨z, rfl⟩
  obtain ⟨x, rfl⟩ := (boundaries c q).mkQ_surjective z
  change S.inclH (q + 1) (S.deltaZ (q + 1) x) = 0
  exact (S.after (q + 1) _).mpr ⟨x, rfl⟩

end Sequence

end LinearCech
