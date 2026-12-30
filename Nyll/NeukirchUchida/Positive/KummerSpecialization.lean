/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ResidueKummerLevel
public import Nyll.NeukirchUchida.Positive.Rank.FullCorrespondence

/-! # Specialization at every finite level over the perfections -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing KummerMap IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L] (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {U : ValuationSubring A} {W : ValuationSubring B}

local notation "P" => perfectClosure K A
local notation "Q" => perfectClosure L B
local notation "ψ" => onPerfections φ

variable (H : OpenSubgroup Gal(A/perfectClosure K A))

local notation "F" => fixedField H.toSubgroup
local notation "D" => imageFixedField ψ H
local notation "V" => U.comap (algebraMap F A)
local notation "T" => W.comap (algebraMap D B)

include k l in
/-- The correspondence of the original decomposition and inertia groups
determines specialization on every finite extension over the perfections.
The same ambient coefficient system works simultaneously for all such places. -/
theorem exists_residueKummer_onPerfections
    (hD : ∀ g, g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L)
    (hI : ∀ g, g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L)
    (c : Coefficients ψ) :
    ∃ e : ∀ n : ℕ, [NeZero n] → Classes n (ResidueField T) ≃* Classes n (ResidueField V),
      (∀ {m n : ℕ} [NeZero m] [NeZero n] (d : m ∣ n) x, reduce d (e n x) = e m (reduce d x)) ∧
      ∀ (n : ℕ) [NeZero n] (x : (T)ˣ) (y : (V)ˣ),
        Rel ψ H (c.roots n) (x.val : D) (y.val : F) →
          e n (classOf n (Units.map (residue T).toMonoidHom x)) =
            classOf n (Units.map (residue V).toMonoidHom y) := by
  obtain ⟨p, hp, hK, hL⟩ := common_prime_of_iso k l φ
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have := closure_perfection K A
  have := closure_perfection L B
  have : CharP P p := charP_of_injective_ringHom (algebraMap K P).injective p
  have : CharP Q p := charP_of_injective_ringHom (algebraMap L Q).injective p
  refine exists_residueKummer_atLevel p H (φ := ψ) (U := U) (W := W)
    (fun g _ ↦ hD (g.restrictScalars K)) (fun g _ ↦ ?_) c
  have hg := hI (g.restrictScalars K)
  rw [mem_inertia_iff_difference, mem_inertia_iff_difference] at hg ⊢
  exact hg

end Nyll.NeukirchUchida.Positive
