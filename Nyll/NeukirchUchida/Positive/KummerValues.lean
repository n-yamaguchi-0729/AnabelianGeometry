/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.UnitTransport
public import Nyll.NeukirchUchida.Positive.KummerCoefficients
public import Nyll.NeukirchUchida.Positive.Rank.FullCorrespondence
public import Nyll.NeukirchUchida.KummerMap.CoefficientChange
public import Nyll.NeukirchUchida.Horizontal.LevelKummer

/-! # Kummer classes at matched valuations over the two perfections -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField KummerMap Horizontal Detection

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L] (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {U : ValuationSubring A} {W : ValuationSubring B}
    (hi : ∀ g, g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L)

local notation "P" => perfectClosure K A
local notation "Q" => perfectClosure L B
local notation "ψ" => onPerfections φ

variable (H : OpenSubgroup Gal(A/perfectClosure K A)) (n : ℕ) [NeZero n]

local notation "D" => imageFixedField ψ H
local notation "F" => fixedField H.toSubgroup
local notation "V" => U.comap (algebraMap F A)
local notation "T" => W.comap (algebraMap D B)

include k l hi

/-- The original inertia correspondence suffices at every finite extension of
the perfections. It need not be assumed again at each level. -/
theorem unitClasses_onPerfections {χ : rootsOfUnity n B ≃* rootsOfUnity n A}
    {x : Dˣ} {y : Fˣ} (h : Rel ψ H χ (x : D) (y : F)) :
    x ∈ unitRepresentatives T n ↔ y ∈ unitRepresentatives V n := by
  obtain ⟨p, hp, hK, hL⟩ := common_prime_of_iso k l φ
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : CharP B p := charP_of_injective_ringHom (algebraMap L B).injective p
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have := closure_perfection K A
  have := closure_perfection L B
  have : IsGalois F A := IsGalois.tower_top_of_isGalois P F A
  have : IsGalois D B := IsGalois.tower_top_of_isGalois Q D B
  have hI (g : Gal(A/F)) :
      g ∈ U.inertiaSubgroupIn F ↔ levelIso ψ H g ∈ W.inertiaSubgroupIn D := by
    have hg := hi ((openGroupEquiv H g).val.restrictScalars K)
    rw [mem_inertia_iff_difference, mem_inertia_iff_difference] at hg ⊢
    exact hg
  exact unitClasses_iff_of_rel (p := p) hI (x := x) (y := y) (rel_level_iff.mpr h)

/-- Kummer transport takes the entire subgroup of unit classes onto the
corresponding subgroup, for every compatible coefficient system. -/
theorem map_unitClasses_onPerfections (c : Coefficients ψ) :
    let : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    let : IsAlgClosed B := IsAlgClosure.isAlgClosed L
    let _ := closure_perfection K A
    let _ := closure_perfection L B
    (unitClasses T n).map (c.transport H n).toMonoidHom = unitClasses V n := by
  intro closedA closedB perfA perfB
  obtain ⟨p, hp, hK, hL⟩ := common_prime_of_iso k l φ
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : CharP B p := charP_of_injective_ringHom (algebraMap L B).injective p
  have : IsGalois F A := IsGalois.tower_top_of_isGalois P F A
  have : IsGalois D B := IsGalois.tower_top_of_isGalois Q D B
  have hI (g : Gal(A/F)) :
      g ∈ U.inertiaSubgroupIn F ↔ levelIso ψ H g ∈ W.inertiaSubgroupIn D := by
    have hg := hi ((openGroupEquiv H g).val.restrictScalars K)
    rw [mem_inertia_iff_difference, mem_inertia_iff_difference] at hg ⊢
    exact hg
  refine map_unitClasses_of_rel (p := p) (χ := c.roots n) hI (c.transport H n) ?_
  intro a b hab
  exact rel_level_iff.mpr ((((c.equivariant n).mono (le_top : H ≤ ⊤)).equiv_apply_iff a b).mp hab)

/-- Changing the two representatives leaves the divisibility test unchanged.
The two ordered value groups need not be identified. -/
theorem value_power_iff_onPerfections {χ : rootsOfUnity n B ≃* rootsOfUnity n A}
    {x : Dˣ} {y : Fˣ} (h : Rel ψ H χ (x : D) (y : F)) :
    (∃ a : (T).ValueGroup, a ^ n = (T).valuation x) ↔
      ∃ b : (V).ValueGroup, b ^ n = (V).valuation y := by
  rw [← classOf_mem_unitClasses_iff_value, ← classOf_mem_unitClasses_iff_value]
  exact unitClasses_onPerfections k l hi H n h

end Nyll.NeukirchUchida.Positive
