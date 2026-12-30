/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.KummerSpecialization
public import Nyll.NeukirchUchida.Positive.KummerValues
public import Nyll.NeukirchUchida.KummerMap.Specializes

/-! # Canonicity of specialization and preservation of principal unit classes -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing KummerMap IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L] (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {U : ValuationSubring A} {W : ValuationSubring B}
    (hD : ∀ g, g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L)
    (hI : ∀ g, g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L)

local notation "ψ" => onPerfections φ

variable (H : OpenSubgroup Gal(A/perfectClosure K A)) (c : Coefficients (onPerfections φ))

local notation "F" => fixedField H.toSubgroup
local notation "D" => imageFixedField ψ H
local notation "V" => U.comap (algebraMap F A)
local notation "T" => W.comap (algebraMap D B)

include k l hD hI

/-- The ambient transport determines the whole residue transport uniquely.
It is enough to specify the reduction square at each exponent. -/
theorem existsUnique_specialization_onPerfections :
    let : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    let : IsAlgClosed B := IsAlgClosure.isAlgClosed L
    let _ := closure_perfection K A
    let _ := closure_perfection L B
    ∃! r : ∀ n : ℕ, [NeZero n] → Classes n (ResidueField T) ≃* Classes n (ResidueField V),
      (∀ n : ℕ, [NeZero n] → Specializes T V n (c.transport H n) (r n)) ∧
      ∀ {m n : ℕ} [NeZero m] [NeZero n] (d : m ∣ n) x, reduce d (r n x) = r m (reduce d x) := by
  intro closedA closedB perfA perfB
  obtain ⟨r, hr, he⟩ := exists_residueKummer_onPerfections k l H hD hI c
  have hs (n : ℕ) [NeZero n] : Specializes T V n (c.transport H n) (r n) := by
    apply Specializes.of_units
    intro x y h
    exact he n x y ((((c.equivariant n).mono (le_top : H ≤ ⊤)).equiv_apply_iff _ _).mp h)
  refine ⟨r, ⟨hs, hr⟩, fun r' h ↦ ?_⟩
  funext n hn
  exact (h.1 n).unique (hs n) (map_unitClasses_onPerfections k l hI H n c).le

/-- Principal units correspond at every rank, without a choice of generators
of value groups or a bound on the residue transcendence degree. -/
theorem map_principalClasses_onPerfections (n : ℕ) [NeZero n] :
    let : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    let : IsAlgClosed B := IsAlgClosure.isAlgClosed L
    let _ := closure_perfection K A
    let _ := closure_perfection L B
    (principalClasses T n).map (c.transport H n).toMonoidHom = principalClasses V n := by
  intro closedA closedB perfA perfB
  obtain ⟨r, ⟨hs, -⟩, -⟩ := existsUnique_specialization_onPerfections k l hD hI H c
  exact (hs n).map_principalClasses (map_unitClasses_onPerfections k l hI H n c)

end Nyll.NeukirchUchida.Positive
