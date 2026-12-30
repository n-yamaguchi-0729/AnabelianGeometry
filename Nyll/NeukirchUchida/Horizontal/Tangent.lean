/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Finiteness.Subalgebra
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Finiteness from a linearized system of quadratic equations

If a linear pencil is injective on each chosen parameter but singular on
the sums of distinct parameters, determinants after taking left inverses
give independent functions of uniformly bounded degree.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Module LinearMap

variable {k V T Y ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup T] [Module k T] [AddCommGroup Y] [Module k Y]

private theorem product_mem_pow {n : Type*} [Fintype n] {M : Submodule k (ι → k)}
    (f : n → ι → k) (hf : ∀ i, f i ∈ M) :
    ∏ i, f i ∈ M ^ Fintype.card n := by
  classical
  suffices h : ∀ s : Finset n, ∏ i ∈ s, f i ∈ M ^ s.card by
    exact h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, pow_zero, Finset.prod_empty, Submodule.mem_one]
    exact ⟨1, map_one _⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact Submodule.mul_mem_mul (hf i) ih

private theorem determinant_mem_pow {n : Type*} [Fintype n] [DecidableEq n]
    {M : Submodule k (ι → k)} (a : Matrix n n (ι → k)) (ha : ∀ i j, a i j ∈ M) :
    a.det ∈ M ^ Fintype.card n := by
  rw [Matrix.det_apply']
  refine Submodule.sum_mem _ fun σ _ ↦ ?_
  rw [← zsmul_eq_mul]
  exact (M ^ Fintype.card n).toAddSubgroup.zsmul_mem (product_mem_pow _ (fun i ↦ ha (σ i) i)) _

variable [FiniteDimensional k T] [FiniteDimensional k V]

private theorem determinant_space (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    [Module k T] [FiniteDimensional k T] [FiniteDimensional k V] (x : ι → T) :
    ∃ M : Submodule k (ι → k), M.FG ∧
      ∀ (A : T →ₗ[k] V →ₗ[k] V) (c : T), (fun j ↦ LinearMap.det (A (c + x j))) ∈ M := by
  classical
  let E : Dual k T →ₗ[k] (ι → k) :=
    ⟨⟨fun l j ↦ l (x j), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let W := E.range ⊔ (1 : Submodule k (ι → k))
  have hW : W.FG := (Submodule.fg_range E).sup (by
    rw [Submodule.one_eq_span]; exact Submodule.fg_span_singleton _)
  let b := Module.finBasis k V
  refine ⟨W ^ finrank k V, hW.pow _, fun A c ↦ ?_⟩
  let m : Matrix (Fin (finrank k V)) (Fin (finrank k V)) (ι → k) :=
    Matrix.of fun p q j ↦ toMatrix b b (A (c + x j)) p q
  have hm (p q) : m p q ∈ W := by
    let l : Dual k T :=
      { toFun t := toMatrix b b (A t) p q
        map_add' _ _ := by simp only [map_add, Matrix.add_apply]
        map_smul' _ _ := by simp only [map_smul, RingHom.id_apply, Matrix.smul_apply] }
    refine Submodule.mem_sup.mpr ⟨E l, ⟨_, rfl⟩, algebraMap k (ι → k) (l c),
      Submodule.algebraMap_mem _, ?_⟩
    ext j
    change l (x j) + l c = l (c + x j)
    rw [map_add, add_comm]
  have he : (fun j ↦ LinearMap.det (A (c + x j))) = m.det := by
    ext j
    change LinearMap.det (A (c + x j)) = Pi.evalRingHom (fun _ ↦ k) j m.det
    rw [RingHom.map_det, ← det_toMatrix b]
    rfl
  rw [he]
  simpa only [Fintype.card_fin] using determinant_mem_pow m hm

/-- If a linear pencil is injective on all chosen parameters but singular
on the sum of any two distinct parameters, the family is finite. -/
theorem finite_of_bilinear [CharZero k] (x : ι → T) (B : T →ₗ[k] V →ₗ[k] Y)
    (hi : ∀ i, Function.Injective (B (x i)))
    (hp : ∀ i j, i ≠ j → ¬ Function.Injective (B (x i + x j))) : Finite ι := by
  classical
  choose L hL using fun i ↦ (B (x i)).exists_leftInverse_of_injective (ker_eq_bot.mpr (hi i))
  let A (i : ι) : T →ₗ[k] V →ₗ[k] V :=
    { toFun t := L i ∘ₗ B t
      map_add' _ _ := by rw [map_add, comp_add]
      map_smul' _ _ := by rw [map_smul, comp_smul]; rfl }
  obtain ⟨M, hM, h⟩ := determinant_space k V x
  have : Module.Finite k M := Module.Finite.iff_fg.mpr hM
  let d (i : ι) : M := ⟨_, h (A i) (x i)⟩
  have hd (i j : ι) (hne : i ≠ j) : (d i).val j = 0 := by
    apply det_eq_zero_iff_ker_ne_bot.mpr
    intro he
    exact hp i j hne fun _ _ heq ↦ ker_eq_bot.mp he (congrArg (L i) heq)
  have hd' (i : ι) : (d i).val i ≠ 0 := by
    apply mt det_eq_zero_iff_ker_ne_bot.mp
    apply not_not.mpr
    change ker (L i ∘ₗ B (x i + x i)) = ⊥
    rw [map_add, comp_add, hL, ← two_smul k]
    exact ker_eq_bot.mpr (fun a b hab ↦ smul_right_injective V (two_ne_zero (α := k)) hab)
  suffices LinearIndependent k d from this.finite
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hh := congrArg (fun u : M ↦ u.val i) hg
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hh
  rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji ↦ by rw [hd _ _ hji, mul_zero])] at hh
  exact (mul_eq_zero.mp hh).resolve_right (hd' i)

end Nyll.NeukirchUchida.Horizontal
