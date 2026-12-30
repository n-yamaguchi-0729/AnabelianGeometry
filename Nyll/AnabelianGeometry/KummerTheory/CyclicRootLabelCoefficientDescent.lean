/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.Data.PNat.Basic

/-! # The original finite root labels over the same constant field -/

public section

noncomputable section

namespace AnabelianGeometry.KummerTheory

/-- If the original constant field contains the roots of unity and a single
root of the base label, every geometric root retains a unique label in that
same field. The map is the literal coefficient inclusion. -/
theorem exists_cyclicRootFiber_coefficientEquiv
    (k κ : Type) [Field k] [Field κ] [Algebra k κ]
    (n : ℕ+) [HasEnoughRootsOfUnity k (n : ℕ)] (b a : k) (ha : a ^ (n : ℕ) = b) :
    ∃ e : {x : k // x ^ (n : ℕ) = b} ≃ {x : κ // x ^ (n : ℕ) = algebraMap k κ b},
      ∀ x, (e x).val = algebraMap k κ x.val := by
  let ι := algebraMap k κ
  let f (x : {x : k // x ^ (n : ℕ) = b}) : {x : κ // x ^ (n : ℕ) = ι b} :=
    ⟨ι x.val, by rw [← map_pow, x.property]⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro x y h
    exact Subtype.ext (ι.injective (congrArg Subtype.val h))
  · intro r
    by_cases hzero : a = 0
    · have hb : b = 0 := by rw [← ha, hzero, zero_pow n.ne_zero]
      have hr : r.val ^ (n : ℕ) = 0 := by rw [r.property, hb, map_zero]
      have hz := (pow_eq_zero_iff n.ne_zero).mp hr
      exact ⟨⟨0, (zero_pow n.ne_zero).trans hb.symm⟩, Subtype.ext ((map_zero ι).trans hz.symm)⟩
    · let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
      have hb : b ≠ 0 := ha ▸ pow_ne_zero _ hzero
      have hιa : ι a ≠ 0 := (map_ne_zero ι).mpr hzero
      have hratio : (r.val / ι a) ^ (n : ℕ) = 1 := by
        rw [div_pow, r.property, ← map_pow, ha, div_self ((map_ne_zero ι).mpr hb)]
      obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k (n : ℕ)
      obtain ⟨j, -, hj⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one hratio
      have hval : ι (ζ ^ j * a) = r.val := by
        rw [map_mul, map_pow, hj, div_mul_cancel₀ _ hιa]
      have hp : (ζ ^ j * a) ^ (n : ℕ) = b := by
        apply ι.injective
        rw [map_pow, hval, r.property]
      exact ⟨⟨ζ ^ j * a, hp⟩, Subtype.ext hval⟩

/-- A geometric comparison of root fibers descends to the actual constant
labels and retains its exact evaluation after coefficient inclusion. -/
theorem exists_cyclicRootLabelEquiv_of_geometric
    (k κ : Type) [Field k] [Field κ] [Algebra k κ]
    (n : ℕ+) [HasEnoughRootsOfUnity k (n : ℕ)]
    (b₁ b₂ a₁ a₂ : k) (h₁ : a₁ ^ (n : ℕ) = b₁) (h₂ : a₂ ^ (n : ℕ) = b₂)
    (h : {x : κ // x ^ (n : ℕ) = algebraMap k κ b₁} ≃
      {x : κ // x ^ (n : ℕ) = algebraMap k κ b₂}) :
    ∃ e : {x : k // x ^ (n : ℕ) = b₁} ≃ {x : k // x ^ (n : ℕ) = b₂},
      ∀ x, algebraMap k κ (e x).val =
        (h ⟨algebraMap k κ x.val, by rw [← map_pow, x.property]⟩).val := by
  obtain ⟨e₁, he₁⟩ := exists_cyclicRootFiber_coefficientEquiv k κ n b₁ a₁ h₁
  obtain ⟨e₂, he₂⟩ := exists_cyclicRootFiber_coefficientEquiv k κ n b₂ a₂ h₂
  refine ⟨(e₁.trans h).trans e₂.symm, ?_⟩
  intro x
  change algebraMap k κ (e₂.symm (h (e₁ x))).val = _
  rw [← he₂, e₂.apply_symm_apply]
  exact congrArg (fun z => (h z).val) (Subtype.ext (he₁ x))

/-- Root-of-unity equivariance of the geometric comparison is retained on
the same descended root labels. -/
theorem exists_cyclicRootLabelEquiv_of_geometric_deck
    (k κ : Type) [Field k] [Field κ] [Algebra k κ]
    (n : ℕ+) [HasEnoughRootsOfUnity k (n : ℕ)]
    (b₁ b₂ a₁ a₂ : k) (h₁ : a₁ ^ (n : ℕ) = b₁) (h₂ : a₂ ^ (n : ℕ) = b₂)
    (u : ℕ)
    (h : {x : κ // x ^ (n : ℕ) = algebraMap k κ b₁} ≃
      {x : κ // x ^ (n : ℕ) = algebraMap k κ b₂})
    (hdeck : ∀ (ζ : rootsOfUnity (n : ℕ) κ)
      (x : {x : κ // x ^ (n : ℕ) = algebraMap k κ b₁})
      (hr : ((ζ.val : κ) * x.val) ^ (n : ℕ) = algebraMap k κ b₁),
      (h ⟨(ζ.val : κ) * x.val, hr⟩).val = (ζ.val : κ) ^ u * (h x).val) :
    ∃ e : {x : k // x ^ (n : ℕ) = b₁} ≃ {x : k // x ^ (n : ℕ) = b₂},
      (∀ x, algebraMap k κ (e x).val =
        (h ⟨algebraMap k κ x.val, by rw [← map_pow, x.property]⟩).val) ∧
      ∀ (ζ : k) (_ : ζ ^ (n : ℕ) = 1)
        (x : {x : k // x ^ (n : ℕ) = b₁}) (hr : (ζ * x.val) ^ (n : ℕ) = b₁),
        (e ⟨ζ * x.val, hr⟩).val = ζ ^ u * (e x).val := by
  obtain ⟨e, he⟩ := exists_cyclicRootLabelEquiv_of_geometric k κ n b₁ b₂ a₁ a₂ h₁ h₂ h
  refine ⟨e, he, ?_⟩
  intro ζ hζ x hr
  let ι := algebraMap k κ
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let η : rootsOfUnity (n : ℕ) κ := rootsOfUnity.mkOfPowEq (ι ζ) (by
    rw [← map_pow, hζ, map_one])
  let X : {x : κ // x ^ (n : ℕ) = ι b₁} := ⟨ι x.val, by rw [← map_pow, x.property]⟩
  have hη : (η.val : κ) = ι ζ := rfl
  have hX : ((η.val : κ) * X.val) ^ (n : ℕ) = ι b₁ := by
    change ((η.val : κ) * ι x.val) ^ (n : ℕ) = _
    rw [hη, ← map_mul, ← map_pow, hr]
  apply ι.injective
  rw [map_mul, map_pow, he, he]
  have hh := hdeck η X hX
  have hs : (⟨ι (ζ * x.val), by rw [← map_pow, hr]⟩ :
      {x : κ // x ^ (n : ℕ) = ι b₁}) = ⟨(η.val : κ) * X.val, hX⟩ := by
    apply Subtype.ext
    change ι (ζ * x.val) = (η.val : κ) * ι x.val
    rw [map_mul, hη]
  exact (congrArg (fun q => (h q).val) hs).trans (by simpa only [hη] using hh)

end AnabelianGeometry.KummerTheory
