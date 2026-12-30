/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.FiniteRank
public import Nyll.NeukirchUchida.Horizontal.Slices

/-!
# Linear tests at each finite Galois level

Simultaneous integrality of generators and their inverses suffices for
the whole multiplicative group. The matched decomposition groups give the
residue comparison required in each test.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing KummerMap IntermediateField

variable {D K : Type*} [Field D] [Field K]

/-- Testing generators and their inverses suffices to test integrality on a subgroup. -/
theorem integral_span (W : ValuationSubring K) (s : Set (Additive Kˣ))
    (h : ∀ a ∈ s, (a.toMul : K) ∈ W ∧ (a.toMul : K)⁻¹ ∈ W) :
    ∀ a ∈ Submodule.span ℤ s, W.valuation (a.toMul : K) = 1 := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    exact le_antisymm ((W.valuation_le_one_iff _).mpr (h x hx).1)
      ((W.valuation.one_le_val_iff x.toMul.ne_zero).mpr
        ((W.valuation_le_one_iff _).mpr (h x hx).2))
  | zero => exact map_one W.valuation
  | add x y _ _ hx hy => rw [toMul_add, Units.val_mul, map_mul, hx, hy, one_mul]
  | smul n x _ hx => rw [toMul_zsmul, Units.val_zpow_eq_zpow_val, map_zpow₀, hx, one_zpow]

private theorem unitTest_of_integral
    {q : ∀ n : ℕ, n ≠ 0 → Dˣ →* Classes n K} (x : Dˣ)
    (M : Submodule ℤ (Additive Kˣ)) (y : M) (k : ℕ)
    (P : PlacePair D K) (h : P.Compatible q)
    (hx : (x : D) ∈ P.V) (hx' : (x : D)⁻¹ ∈ P.V)
    (hm : ∀ a ∈ M, P.W.valuation (a.toMul : K) = 1)
    (hk : (y.val.toMul : K) - 2 ^ k ∈ P.W.nonunits) :
    ∃ T : UnitTest q x M, residue T.P.W (T.b y) = 2 ^ k := by
  let a : P.V := ⟨x, hx⟩
  let b (z : M) : P.W := ⟨z.val.toMul, (P.W.valuation_le_one_iff _).mp (hm _ z.property).le⟩
  have hu := (residue_ne_zero_iff_isUnit _).mp (residue_ne_zero a x.ne_zero hx')
  have hv (z : M) : IsUnit (b z) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    apply residue_ne_zero _ z.val.toMul.ne_zero
    exact (P.W.valuation_le_one_iff _).mp (by
      change P.W.valuation (z.val.toMul : K)⁻¹ ≤ 1
      rw [map_inv₀, hm _ z.property, inv_one])
  refine ⟨⟨P, h, a, rfl, hu, b, fun _ ↦ rfl, hv⟩, ?_⟩
  change residue P.W (b y) = 2 ^ k
  rw [← sub_eq_zero, ← map_ofNat (residue P.W), ← map_pow, ← map_sub, residue_eq_zero_iff,
    ← ValuationSubring.coe_mem_nonunits_iff]
  change P.W.subtype (b y - 2 ^ k) ∈ P.W.nonunits
  rw [map_sub, map_pow, map_ofNat]
  exact hk

variable {Ω L A B : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    [CharZero K] [CharZero L] [CharZero A] [IsAlgClosure K A] [IsAlgClosure L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {i : Ω →+* A} {j : Ω →+* B}


/-- Every nonconstant direction in a finitely generated multiplicative
subgroup can be tested at a sequence of compatible specializations. -/
theorem HasSlices.unitTests (hs : HasSlices φ) (h : Aligned φ i j)
    (H : OpenSubgroup Gal(A/K)) (x : (imageFixedField φ H)ˣ)
    {M : Submodule ℤ (Additive (fixedField H.toSubgroup)ˣ)} (hM : M.FG) (y : M)
    (hy : Transcendental ℚ (y.val.toMul : fixedField H.toSubgroup)) :
    ∀ᶠ k : ℕ in atTop, ∃ T : UnitTest
      (kummerClasses φ H (compareRoots i j) (h.equivariant H)) x M,
      residue T.P.W (T.b y) = 2 ^ k := by
  let E := imageFixedField φ H
  obtain ⟨s, hs'⟩ := hM
  let f (a : Additive (fixedField H.toSubgroup)ˣ) := ((a.toMul : fixedField H.toSubgroup) : A)
  have ht : Transcendental ℚ (f y.val) :=
    (transcendental_algebraMap_iff (algebraMap (fixedField H.toSubgroup) A).injective).mpr hy
  have hset := (s.finite_toSet.image f).union (s.finite_toSet.image fun a ↦ (f a)⁻¹)
  filter_upwards [hs _ ht _ hset {((x : E) : B), ((x : E) : B)⁻¹} (by simp only [Set.finite_insert,
    Set.finite_singleton])] with k hk
  obtain ⟨P, ht, hF, hE⟩ := hk
  obtain ⟨R, hV, hW, hc⟩ := h.compatible P.U P.W H (fun g hg _ ↦ P.decomp g hg)
  apply unitTest_of_integral x M y k R hc
  · rw [hV]
    exact hE (Set.mem_insert _ _)
  · rw [hV, ValuationSubring.mem_comap, map_inv₀]
    exact hE (Set.mem_insert_of_mem _ rfl)
  · rw [← hs', hW]
    apply integral_span
    intro a ha
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀]
    exact ⟨hF (.inl ⟨_, ha, rfl⟩), hF (.inr ⟨_, ha, rfl⟩)⟩
  · rw [hW, nonunits_comap, map_sub, map_pow, map_ofNat]
    exact ht

end Nyll.NeukirchUchida.Horizontal
