/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.RadicalKernel
public import Nyll.NeukirchUchida.Horizontal.RankCriterion

/-!
# One-sided integrality tests using inertia

When Kummer classes have finite multiplicative rank, testing integrality at
a finite set of elements on one side ensures integrality of a prescribed
element on the other side. Only the base inertia groups are needed.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing Filter KummerMap IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]

variable [CharZero K] [CharZero A] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

omit [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B] in
private theorem transport_base_unit (P : Matched φ)
    {x : Lˣ} {y : A} {n : ℕ} [NeZero n] {χ : rootsOfUnity n B ≃* rootsOfUnity n A}
    (hχ : Equivariant φ ⊤ χ) (h : KummerMap.Rel φ ⊤ χ (algebraMap L B x) y)
    (he : ∀ g : Gal(A/K), g y = y) (hy : P.U.valuation y = 1) :
    ∀ u : B, u ^ n = algebraMap L B x → ∀ g ∈ P.U.inertiaSubgroup K, φ g.val u = u := by
  have : CharZero (ResidueField P.U) := charZero_of_injective_algebraMap
    (algebraMap (ResidueField (P.U.comap (algebraMap K A))) (ResidueField P.U)).injective
  intro u hu g hg
  obtain ⟨v, hv, hp⟩ := h.of_root hχ ((map_ne_zero _).mpr x.ne_zero) hu
  have hv' : P.U.valuation v = 1 := by
    rw [← pow_eq_one_iff_of_nonneg zero_le (NeZero.ne n), ← map_pow, hv, hy]
  have hv₀ := P.U.valuation.ne_zero_iff.mp (hv'.trans_ne one_ne_zero)
  have hf := inertia_fixes_unit_radical K P.U hv' (n := n) fun g ↦ by
    rw [← map_pow, hv, he]
  obtain ⟨ζ, h₁, h₂⟩ := hp g.val trivial
  have hz : ζ = 1 := (map_eq_one_iff χ χ.injective).mp (rootsOfUnity.coe_injective
    (mul_right_cancel₀ hv₀ (h₂.symm.trans ((hf g hg).trans (one_mul _).symm))))
  rw [hz] at h₁
  exact h₁.trans (one_mul _)

variable {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {i : Ω →+* A} {j : Ω →+* B}

local notation "H" => (⊤ : OpenSubgroup Gal(A/K))
local notation "D" => imageFixedField φ H
local notation "F" => fixedField (⊤ : Subgroup Gal(A/K))

/-- A finite-rank condition at the base suffices to transfer eventual
integrality along a family detecting units by dyadic radicals. -/
theorem Aligned.transfer_integral (h : Aligned φ i j)
    (hr : ∀ x : Dˣ, FiniteRankReps (fun n hn ↦
      kummerClasses φ H (compareRoots i j) (h.equivariant H) n hn x))
    {ι : Type*} {𝓕 : Filter ι} (P : ι → Matched φ)
    (ht : ∀ a (x : Lˣ), FixedRadicals φ (P a).U ⊤ (algebraMap L B x) →
      algebraMap L B x ∈ (P a).W)
    (ha : ∀ x : A, ∀ᶠ a in 𝓕, x ∈ (P a).U) (b : B) : ∀ᶠ a in 𝓕, b ∈ (P a).W := by
  apply eventually_integral_algebraic L _ b
  intro z
  by_cases hz : z = 0
  · exact Eventually.of_forall fun a ↦ by rw [hz, map_zero]; exact (P a).W.zero_mem
  let x := Units.mk0 z hz
  let x' := Units.map (algebraMap L D).toMonoidHom x
  obtain ⟨M, ⟨s, hs⟩, hr⟩ := hr x'
  let f (a : Additive Fˣ) := ((a.toMul : F) : A)
  filter_upwards [(eventually_all_finite s.finite_toSet).mpr
    (fun y _ ↦ (ha (f y)).and (ha (f y)⁻¹))] with a hmem
  let U := (P a).U
  let V := U.comap (algebraMap F A)
  have hu : ∀ y ∈ M, V.valuation y.toMul = 1 := by
    rw [← hs]
    apply integral_span
    intro y hy
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀]
    exact hmem y hy
  apply ht a x
  intro m u hpow g hg _
  let n := 2 ^ m
  have : NeZero n := ⟨by unfold n; positivity⟩
  obtain ⟨y, c, he⟩ := hr n (NeZero.ne n)
  let r := algebraMap (algebraicClosure ℚ F) F
  let w := Units.map r.toMonoidHom c * y.val.toMul
  have hxy := ((h.equivariant H n).equiv_apply_iff x' w).mp he
  refine transport_base_unit (P a) (h.equivariant H n) hxy
    (fun g ↦ (mem_fixedField_iff _ _).mp (w : F).property g trivial) ?_ u hpow g hg
  suffices V.valuation (w : F) = 1 from
    (U.valuation_comap_isEquiv (algebraMap F A)).eq_one_iff_eq_one.mpr this
  change V.valuation (r c * y.val.toMul) = 1
  have : NumberField (ResidueField V) := numberField_at_level K U H
  rw [map_mul, hu _ y.property, mul_one]
  apply le_antisymm ((V.valuation_le_one_iff _).mpr (algebraic_mem r V c))
  rw [V.valuation.one_le_val_iff ((map_ne_zero _).mpr c.ne_zero), ← map_inv₀]
  exact (V.valuation_le_one_iff _).mpr (algebraic_mem r V _)

end Nyll.NeukirchUchida.Horizontal
