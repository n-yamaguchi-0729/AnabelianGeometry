/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.FiniteSpan
public import Nyll.NeukirchUchida.Horizontal.Reconstruction

/-!
# Reconstruction from geometric representatives

Cofinal matching places and aligned constants automatically recover the
arithmetic part of all Kummer representatives. A single finite-dimensional
rational span for each system suffices, without any height conditions.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IntermediateField KummerMap

variable {Ω K L A B : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {i : Ω →+* A} {j : Ω →+* B}
    (h : Aligned φ i j) (H : OpenSubgroup Gal(A/K))

local notation "D" => imageFixedField φ H

/-- The systems induced by aligned constants are coherent. -/
theorem Aligned.coherent (x : Dˣ) (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (d : m ∣ n) :
    reduce d (kummerClasses φ H (compareRoots i j) (h.equivariant H) n hn x) =
      kummerClasses φ H (compareRoots i j) (h.equivariant H) m hm x := by
  let q := kummerClasses φ H (compareRoots i j) (h.equivariant H)
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  change reduce d (q n hn x) = q m hm x
  obtain ⟨y, hy⟩ := classOf_surjective n (q n hn x)
  rw [← hy, reduce_classOf]
  have hp := (((h.equivariant H n).equiv_apply_iff x y).mp hy.symm).cut d
  rw [cut_compareRoots] at hp
  exact ((h.equivariant H m).equiv_apply_iff x y).mpr hp |>.symm

variable [Algebra.EssFiniteType ℚ K]

/-- A lift up to constants at each finite level suffices for realization.
The constants themselves may vary freely with the exponent. -/
theorem Aligned.realization_of_geometric (𝓕 : Filter (Matched φ)) [𝓕.NeBot]
    (hK : ∀ x : K, ∀ᶠ P in 𝓕, algebraMap K A x ∈ P.U)
    (hL : ∀ y : L, ∀ᶠ P in 𝓕, algebraMap L B y ∈ P.W)
    (hg : ∀ (H : OpenSubgroup Gal(A/K)) (x : (imageFixedField φ H)ˣ),
      ∃ y : (fixedField H.toSubgroup)ˣ, ∀ n hn,
        ∃ c : (algebraicClosure ℚ (fixedField H.toSubgroup))ˣ,
          kummerClasses φ H (compareRoots i j) (h.equivariant H) n hn x =
            classOf n (Units.map (algebraMap _ (fixedField H.toSubgroup)).toMonoidHom c * y)) :
    ∃! E : B ≃+* A, ∀ (g : Gal(A/K)) (x : B), φ g x = E.symm (g (E x)) := by
  apply h.realization 𝓕 hK hL
  intro H x
  let D₀ := imageFixedField φ H
  let F₀ := fixedField H.toSubgroup
  obtain ⟨y, hy⟩ := hg H x
  obtain ⟨P, ⟨ha, ha'⟩, hb, hb'⟩ := (((eventually_integral_algebraic L hL ((x : D₀) : B)).and
    (eventually_integral_algebraic L hL (((x : D₀)⁻¹ : D₀) : B))).and
    ((eventually_integral_algebraic K hK ((y : F₀) : A)).and
      (eventually_integral_algebraic K hK (((y : F₀)⁻¹ : F₀) : A)))).exists
  obtain ⟨R, hV, hW, hc⟩ := h.compatible P.U P.W H (fun g hg _ ↦ P.decomp g hg)
  obtain ⟨z, hz⟩ := hc.descend x y (h.coherent H x) hy
    (by rw [hV]; exact ha) (by rw [hV]; exact ha')
    (by rw [hW]; exact hb) (by rw [hW]; exact hb')
  exact boundedLift_of_rep hz

/-- Characteristic-zero realization from horizontal decomposition groups
and representatives at each exponent in a fixed finite rational span. -/
theorem realization_iff_finiteSpan (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (j : Ω →+* B) :
    (∃! E : B ≃+* A, ∀ (g : Gal(A/K)) (x : B), φ g x = E.symm (g (E x))) ↔
      ∃ (i : Ω →+* A) (h : Aligned φ i j) (𝓕 : Filter (Matched φ)), 𝓕.NeBot ∧
        (∀ x : K, ∀ᶠ P in 𝓕, algebraMap K A x ∈ P.U) ∧
        (∀ y : L, ∀ᶠ P in 𝓕, algebraMap L B y ∈ P.W) ∧
        ∀ (H : OpenSubgroup Gal(A/K)) (x : (imageFixedField φ H)ˣ),
          ∃ s : Set (fixedField H.toSubgroup)ˣ, (Submodule.span ℚ (Units.val '' s)).FG ∧
            ∀ n : ℕ, [NeZero n] → ∃ y ∈ s,
              (h.equivariant H n).equiv (classOf n x) = classOf n y := by
  constructor
  · intro he
    obtain ⟨i, h, 𝓕, h𝓕, hK, hL, ha⟩ := (realization_iff_matched φ j).mp he
    refine ⟨i, h, 𝓕, h𝓕, hK, hL, fun H x ↦ ?_⟩
    obtain ⟨s, hs, _, hex⟩ := ha H x
    exact ⟨s, hs, hex⟩
  rintro ⟨i, h, 𝓕, h𝓕, hK, hL, ha⟩
  apply h.realization_of_geometric 𝓕 hK hL
  intro H x
  have : FiniteDimensional K (fixedField H.toSubgroup) :=
    finiteDimensional_fixedField_of_isOpen _ H.isOpen
  have : Algebra.EssFiniteType ℚ (fixedField H.toSubgroup) := Algebra.EssFiniteType.comp ℚ K _
  obtain ⟨s, hs, hex⟩ := ha H x
  apply exists_rep_mod_constants (h.coherent H x) hs
  intro n hn
  have : NeZero n := ⟨hn⟩
  exact hex n

end Nyll.NeukirchUchida.Horizontal
