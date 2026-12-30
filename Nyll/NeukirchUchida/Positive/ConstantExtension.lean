/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.StableOrder
public import Mathlib.FieldTheory.AlgebraicClosure

/-! # The geometric field remains finitely generated over its constants -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

variable {k K S : Type*} [Field k] [Field K] [Field S]
    [Algebra k K] [Algebra K S] [Algebra k S] [IsScalarTower k K S]

/-- Adjoin to the ground field all constants available in the chosen closure. -/
def constantExtension (k K S : Type*) [Field k] [Field K] [Field S]
    [Algebra K S] [Algebra k S] : IntermediateField K S :=
  adjoin K (algebraicClosure k S : Set S)

local notation "E" => constantExtension k K S

omit [Algebra k K] [IsScalarTower k K S] in
/-- Every root of unity in the ambient field lies in the extension of constants. -/
theorem root_mem_constantExtension {n : ℕ} (hn : 0 < n) {z : S} (hz : z ^ n = 1) :
    z ∈ constantExtension k K S :=
  subset_adjoin K _ (mem_algebraicClosure_iff.mpr
    (IsAlgebraic.of_pow hn (by rw [hz]; exact isAlgebraic_one)))

private theorem finite_generators {F : Type*} [Field F] [Algebra k F] [Algebra K F]
    [IsScalarTower k K F] {t : Set K} (ht : adjoin k t = ⊤)
    (C : IntermediateField k F) (x : K) :
    algebraMap K F x ∈ adjoin C (algebraMap K F '' t) := by
  have hx : x ∈ adjoin k t := ht.symm ▸ mem_top
  induction hx using adjoin_induction with
  | mem x hx => exact subset_adjoin _ _ ⟨x, hx, rfl⟩
  | algebraMap a =>
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k C F]
    exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- A finite generating set of the original field still generates after
extending the constant field. No separability assumption is required. -/
theorem finite_type_constantExtension [Algebra.EssFiniteType k K] :
    Algebra.EssFiniteType (algebraicClosure k E) E := by
  have : IsScalarTower k E S := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply k K E, ← IsScalarTower.algebraMap_apply K E S,
      ← IsScalarTower.algebraMap_apply k K S]
  obtain ⟨t, ht, he⟩ := fg_def.mp (fg_top k K)
  let R := algebraicClosure k E
  let D := adjoin R (algebraMap K E '' t)
  refine fg_top_iff.mp (fg_def.mpr ⟨_, ht.image (algebraMap K E), eq_top_iff.mpr ?_⟩)
  rintro ⟨x, hx⟩ -
  change (⟨x, hx⟩ : E) ∈ D
  change x ∈ adjoin K (algebraicClosure k S : Set S) at hx
  induction hx using adjoin_induction with
  | mem x hx =>
    let y : E := ⟨x, subset_adjoin K _ hx⟩
    have hy : y ∈ R := mem_algebraicClosure_iff.mpr
      ((isAlgebraic_algebraMap_iff (algebraMap E S).injective).mp
        (mem_algebraicClosure_iff.mp hx))
    exact D.algebraMap_mem ⟨y, hy⟩
  | algebraMap a => exact finite_generators he R a
  | add x y _ _ hx hy => exact add_mem hx hy
  | inv x _ hx => exact inv_mem hx
  | mul x y _ _ hx hy => exact mul_mem hx hy

end Nyll.NeukirchUchida.Positive
