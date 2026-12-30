/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.SquareSystem
public import Nyll.NeukirchUchida.Horizontal.Tangent
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! # Finiteness of normalized rank-one matrices

Write the entries as `a xᵢ xⱼ`. Linearizing just the minors through one
nonzero diagonal entry already forces a variation to have the form
`a (xᵢ yⱼ + xⱼ yᵢ)`. The pole bound puts every `yⱼ` in the original
linear system. Normalization at the chosen points then forces them to vanish.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal.SquareSystem

open Module LinearMap

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
    {r : ℕ} {V : Submodule k F} {s : Finset (V →ₗ[k] k)} {a : F}

local notation "I" => Fin r
local notation "M" => Fin r → Fin r → V

private theorem variation [CharZero F] (q : I) (x : I → F) (h : I → I → F)
    (ha : a ≠ 0) (hq : x q ≠ 0)
    (hv : ∀ i j, a * x q * x q * h i j + a * x i * x j * h q q -
      (a * x q * x i * h q j + a * x q * x j * h q i) = 0) :
    ∃ y : I → F, ∀ i j, h i j = a * x i * y j + a * x j * y i := by
  refine ⟨fun i ↦ h q i / (a * x q) - x i * h q q / (2 * a * x q ^ 2), fun i j ↦ ?_⟩
  have he : x q * x q * h i j + x i * x j * h q q -
      (x q * x i * h q j + x q * x j * h q i) = 0 := by
    apply mul_left_cancel₀ ha
    rw [mul_zero]
    linear_combination hv i j
  field_simp
  linear_combination 2 * he

/-- Matrices with all entries vanishing at the selected points. -/
def vanishing (e : I → s) : Submodule k M where
  carrier := {H | ∀ t i j, (e t).val (H i j) = 0}
  zero_mem' _ _ _ := map_zero _
  add_mem' hx hy t i j := by rw [Pi.add_apply, Pi.add_apply, map_add, hx, hy, add_zero]
  smul_mem' c H h t i j := by rw [Pi.smul_apply, Pi.smul_apply, map_smul, h, smul_zero]

private def minor (q : I) (B H : M) (i j : I) : F :=
  (B q q).val * (H i j).val + (B i j).val * (H q q).val -
    ((B q i).val * (H q j).val + (B q j).val * (H q i).val)

private def derivative (q : I) (e : I → s) :
    M →ₗ[k] vanishing e →ₗ[k] (I → I → F) where
  toFun B :=
    { toFun H := minor q B H.val
      map_add' H H' := by
        ext i j
        simp only [minor, Submodule.coe_add, Pi.add_apply, mul_add]
        abel
      map_smul' c H := by
        ext i j
        simp only [minor, Submodule.coe_smul_of_tower, Pi.smul_apply, RingHom.id_apply,
          mul_smul_comm, smul_sub, smul_add] }
  map_add' B C := by
    ext H i j
    simp only [minor, Submodule.coe_add, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, Pi.add_apply, add_mul]
    abel
  map_smul' c B := by
    ext H i j
    simp only [minor, Submodule.coe_smul_of_tower, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, Pi.smul_apply, RingHom.id_apply, smul_mul_assoc, smul_sub, smul_add]

/-- Rank-one matrix of products of a basis. -/
noncomputable def gram (S : SquareSystem r V s a) (b : Basis I k S.W) : M :=
  fun i j ↦ ⟨_, S.mul (b i) (b j)⟩

variable [CharZero k] [CharZero F] (q : Fin r) (e : Fin r → s)
    (S : SquareSystem r V s a) (b : Basis (Fin r) k S.W)
    (hb : ∀ i (x y : S.W), (e i).val ⟨_, S.mul x y⟩ = b.coord i x * b.coord i y)

omit [CharZero F] in
include hb in
private theorem variation_zero (H : vanishing e) (y : I → S.W)
    (hy : ∀ i j, (H.val i j).val =
      a * (b i).val * (y j).val + a * (b j).val * (y i).val) :
    H = 0 := by
  have hh (t i j : I) : b.coord t (b i) * b.coord t (y j) +
      b.coord t (b j) * b.coord t (y i) = 0 := by
    rw [← hb, ← hb, ← map_add]
    have h : (⟨_, S.mul (b i) (y j)⟩ : V) + ⟨_, S.mul (b j) (y i)⟩ = H.val i j :=
      Subtype.ext (hy i j).symm
    rw [h]
    exact H.property t i j
  have hz (j) : y j = 0 := by
    rw [b.ext_elem_iff]
    intro t
    have h := hh t t j
    by_cases hj : j = t
    · subst j
      simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, one_mul] at h
      rw [← two_mul] at h
      rw [map_zero, zero_apply]
      exact (mul_eq_zero.mp h).resolve_left two_ne_zero
    · simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (Ne.symm hj), one_mul, zero_mul, add_zero] at h
      rw [map_zero, zero_apply]
      exact h
  apply Subtype.ext
  ext i j
  simp only [hy, hz, Submodule.coe_zero, mul_zero, add_zero, Pi.zero_apply]

include hb in
private theorem derivative_injective (ha : a ≠ 0) :
    Function.Injective (derivative q e (S.gram b)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro H hH
  have hq : (b q).val ≠ 0 := fun h ↦ b.ne_zero q (Subtype.ext h)
  obtain ⟨y, hy⟩ := variation q (fun i ↦ (b i).val) (fun i j ↦ (H.val i j).val) ha hq
    (fun i j ↦ congrFun (congrFun hH i) j)
  have hspan : Submodule.span k (Set.range fun i ↦ (b i).val) = S.W := by
    rw [show (fun i ↦ (b i).val) = S.W.subtype ∘ b from rfl, Set.range_comp,
      ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  have hm := S.tangent _ hspan y (fun i j ↦ (hy i j) ▸ (H.val i j).property)
  exact variation_zero e S b hb H (fun i ↦ ⟨y i, hm i⟩) hy

/-- A normalized matrix records all of its entries at the chosen points. -/
def Normalized (e : I → s) (B : M) : Prop :=
  ∃ (a : F) (_ : a ≠ 0) (S : SquareSystem r V s a) (b : Basis I k S.W),
    (∀ i (x y : S.W), (e i).val ⟨_, S.mul x y⟩ = b.coord i x * b.coord i y) ∧
    B = S.gram b

omit [CharZero k] [CharZero F] in
private theorem Normalized.at_point {e : I → s} {B : M}
    (h : Normalized e B) (t i j : I) :
    (e t).val (B i j) = (if i = t then 1 else 0) * (if j = t then 1 else 0) := by
  obtain ⟨_, _, _, b, hb, rfl⟩ := h
  unfold gram
  rw [hb]
  simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, eq_comm (a := t)]

omit [CharZero k] [CharZero F] in
private theorem Normalized.rank_one {e : I → s} {B : M}
    (h : Normalized e B) (i j : I) :
    (B q q).val * (B i j).val = (B q i).val * (B q j).val := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h
  dsimp only [gram]
  ring

omit [CharZero k] [CharZero F] in
private theorem singular {B C : M} (hB : Normalized e B) (hC : Normalized e C) (hne : B ≠ C) :
    ¬ Function.Injective (derivative q e (B + C)) := by
  let H : vanishing e := ⟨B - C, fun t i j ↦ by
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, hB.at_point, hC.at_point, sub_self]⟩
  have hz : derivative q e (B + C) H = 0 := by
    ext i j
    change minor q (B + C) (B - C) i j = 0
    simp only [minor, Pi.add_apply, Pi.sub_apply, Submodule.coe_add, Submodule.coe_sub]
    linear_combination 2 * hB.rank_one q i j - 2 * hC.rank_one q i j
  intro hi
  have he := hi (hz.trans (map_zero _).symm)
  exact hne (sub_eq_zero.mp (congrArg Subtype.val he))

theorem finite_normalized [FiniteDimensional k V] (hr : 0 < r) (e : I → s) :
    Set.Finite {B : M | Normalized e B} := by
  let q : I := ⟨0, hr⟩
  apply finite_of_bilinear (k := k) (V := ↥(vanishing e)) (Y := Fin r → Fin r → F)
    (fun B : {B : M // Normalized e B} ↦ B.val) (derivative q e)
  · rintro ⟨_, a, ha, S, b, hb, rfl⟩
    exact derivative_injective q e S b hb ha
  · intro B C hne
    exact singular q e B.property C.property (fun he ↦ hne (Subtype.ext he))

end Nyll.NeukirchUchida.Horizontal.SquareSystem
