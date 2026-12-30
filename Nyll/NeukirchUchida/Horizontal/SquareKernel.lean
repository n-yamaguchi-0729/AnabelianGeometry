/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Classes
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.Group.Pointwise.Set.Finite

/-!
# Descent of finite sets of square classes

The square classes killed by a finite extension are distinguished by the
signs of the action on square roots under its finitely many embeddings.
Consequently finiteness of any group of square classes can be checked
after finite extension.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open KummerMap
open scoped Pointwise

/-- Finiteness of the first image and control over the kernel suffice for
finiteness of the second image. -/
theorem finite_image_of_kernel {X Y Z : Type*} [Group X] [Group Y] [Group Z]
    (f : X →* Y) (g : X →* Z) {S : Set X} (hs : ∀ x ∈ S, ∀ y ∈ S, x / y ∈ S)
    (hf : (f '' S).Finite) (hk : (g '' {x | x ∈ S ∧ f x = 1}).Finite) :
    (g '' S).Finite := by
  have : Finite (f '' S) := Set.finite_coe_iff.mpr hf
  choose t ht he using fun y : f '' S ↦ y.property
  refine (hk.mul (Set.finite_range (g ∘ t))).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  let y : f '' S := ⟨f x, x, hx, rfl⟩
  refine ⟨g (x / t y), ⟨x / t y, ⟨hs x hx _ (ht y), ?_⟩, rfl⟩,
    g (t y), ⟨y, rfl⟩, by rw [map_div]; exact div_mul_cancel _ _⟩
  rw [map_div, he, show y.val = f x from rfl, div_self']

variable {K : Type*} [Field K] (F : Type*) [Field F] [Algebra K F]

/-- Take the square class after extending the field. -/
noncomputable def squareExtend : Kˣ →* Classes 2 F :=
  (classOf 2).comp (Units.map (algebraMap K F).toMonoidHom)

theorem squareExtend_eq_one_iff (x : Kˣ) :
    squareExtend F x = 1 ↔ ∃ t : F, t ^ 2 = algebraMap K F (x : K) := by
  rw [squareExtend, MonoidHom.comp_apply, classOf, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, (Units.val_pow_eq_pow_val t _).symm.trans (congrArg Units.val ht)⟩
  rintro ⟨t, ht⟩
  have h₀ : t ≠ 0 := fun he ↦ (map_ne_zero (algebraMap K F)).mpr x.ne_zero
    (by rw [← ht, he, zero_pow (by decide : 2 ≠ 0)])
  exact ⟨Units.mk0 t h₀, Units.ext ((Units.val_pow_eq_pow_val _ _).trans ht)⟩

theorem square_class_eq_iff (x y : Kˣ) :
    classOf 2 x = classOf 2 y ↔ ∃ t : K, t ^ 2 = (x : K) / (y : K) := by
  rw [← div_eq_one, ← map_div (classOf 2) x y]
  rw [← Units.val_div_eq_div_val]
  exact squareExtend_eq_one_iff K (x / y)

private theorem same_embedding_signs {A : Type*} [Field A] [Algebra K A] [Algebra F A]
    [IsScalarTower K F A] [IsGalois K A] {x y : Kˣ} {u v : F}
    (hu : u ^ 2 = algebraMap K F (x : K)) (hv : v ^ 2 = algebraMap K F (y : K))
    (he : ∀ f : F →ₐ[K] A, f u = algebraMap F A u ↔ f v = algebraMap F A v) :
    classOf 2 x = classOf 2 y := by
  let i := IsScalarTower.toAlgHom K F A
  have hu' : (i u) ^ 2 = algebraMap K A (x : K) := by rw [← map_pow, hu, i.commutes]
  have hv' : (i v) ^ 2 = algebraMap K A (y : K) := by rw [← map_pow, hv, i.commutes]
  have hf : i u / i v ∈ Set.range (algebraMap K A) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have h : σ (i u) = i u ↔ σ (i v) = i v := he (σ.toAlgHom.comp i)
    rw [map_div₀]
    by_cases h₀ : σ (i u) = i u
    · rw [h₀, h.mp h₀]
    have hu'' : σ (i u) = -i u := (sq_eq_sq_iff_eq_or_eq_neg.mp
      (show σ (i u) ^ 2 = i u ^ 2 by rw [← map_pow, hu', σ.commutes])).resolve_left h₀
    have hv'' : σ (i v) = -i v := (sq_eq_sq_iff_eq_or_eq_neg.mp
      (show σ (i v) ^ 2 = i v ^ 2 by rw [← map_pow, hv', σ.commutes])).resolve_left
      (mt h.mpr h₀)
    rw [hu'', hv'', neg_div_neg_eq]
  obtain ⟨a, ha⟩ := hf
  refine (square_class_eq_iff _ _).mpr ⟨a, (algebraMap K A).injective ?_⟩
  rw [map_pow, ha, div_pow, hu', hv', map_div₀]

/-- Only finitely many square classes die in a fixed finite extension. -/
theorem finite_square_kernel (K : Type*) [Field K] [CharZero K] [Algebra K F]
    [FiniteDimensional K F] :
    (classOf 2 '' {x : Kˣ | squareExtend F x = 1}).Finite := by
  classical
  let A := AlgebraicClosure F
  have : Algebra.IsAlgebraic K A := Algebra.IsAlgebraic.trans K F A
  let S := classOf 2 '' {x : Kˣ | squareExtend F x = 1}
  choose s hs he using fun x : S ↦ x.property
  choose t ht using fun x ↦ (squareExtend_eq_one_iff F (s x)).mp (hs x)
  let χ (x : S) (f : F →ₐ[K] A) := f (t x) = algebraMap F A (t x)
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective χ
  intro x y h
  apply Subtype.ext
  rw [← he, ← he]
  exact same_embedding_signs F (A := A) (ht x) (ht y) fun f ↦ iff_of_eq (congrFun h f)

end Nyll.NeukirchUchida.Horizontal
