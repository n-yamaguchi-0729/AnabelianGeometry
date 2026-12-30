/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Projection
public import Nyll.NeukirchUchida.Rigid.Vanish
public import Nyll.NeukirchUchida.Rigid.Transport

/-! # Arithmetic projections kill the geometric kernel -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing Nyll.NeukirchUchida.Cyclotomic

/-- Any open arithmetic projection killing pro-2 inertia at the selected
horizontal places factors through the action on the algebraic constants. -/
theorem le_arithmetic_kernel_of_inertia (K : Type*) {A Ω : Type*}
    [Field K] [Field A] [Algebra K A] [CharZero K] [Algebra.EssFiniteType ℚ K]
    [IsAlgClosure K A] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (i : Ω →+* A) (f : Gal(A/K) →* Gal(Ω/ℚ))
    (hf : Continuous f) (ho : IsOpen (Set.range f))
    (h : ∀ W : ValuationSubring A, CharZero (ResidueField W) →
      IsOpen ((W.decompositionSubgroup K).map (constantsAction K i) : Set Gal(Ω/ℚ)) →
      (∃ x : Kˣ, ∀ n : ℕ, 1 < n → ¬ ∃ a : Kˣ,
        x * a ^ n ∈ (W.comap (algebraMap K A)).unitGroup) →
      ∀ g ∈ W.inertiaSubgroup K, IsPElement 2 g.val → f g.val = 1) :
    (constantsAction K i).ker ≤ f.ker := by
  apply le_arithmetic_kernel_of_characters K i f hf ho
  intro U χ hc ha hχ W h₀ hD hx
  apply Rigid.vanish_of_inertia W U χ hc ha
  exact fun g hg hu hp ↦ hχ ⟨g.val, hu⟩ (h W h₀ hD hx g hg hp)

/-- The geometric kernel maps to the geometric kernel under an isomorphism
when the target fixes the fourth roots of unity. -/
theorem map_geometric_kernel {K A L B Ω : Type*} [Field K] [Field A] [Field L] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L]
    [Algebra.EssFiniteType ℚ K] [Algebra.EssFiniteType ℚ L]
    [IsAlgClosure K A] [IsAlgClosure L B] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (i : Ω →+* A) (j : Ω →+* B) (φ : Gal(A/K) ≃ₜ* Gal(B/L))
    (h₄ : ∀ g : Gal(B/L), Fixes g 4) :
    (constantsAction K i).ker ≤ ((constantsAction L j).comp φ.toMulEquiv.toMonoidHom).ker := by
  apply le_arithmetic_kernel_of_inertia K i _ ((constantsAction_continuous L j).comp φ.continuous)
  · have he : Set.range ((constantsAction L j).comp φ.toMulEquiv.toMonoidHom) =
        Set.range (constantsAction L j) :=
      by
        ext z
        constructor
        · rintro ⟨g, rfl⟩
          exact ⟨φ g, rfl⟩
        rintro ⟨g, rfl⟩
        obtain ⟨g, rfl⟩ := φ.surjective g
        exact ⟨g, rfl⟩
    rw [he]
    exact constantsAction_open L j
  rintro W h₀ hD ⟨x, hx⟩ g hg hp
  exact Rigid.inertia_kernel W i j φ hD (fun p h ↦ ⟨x, hx p h.one_lt⟩)
    (fun g _ ↦ h₄ (φ g)) hg hp

end Nyll.NeukirchUchida.Horizontal
