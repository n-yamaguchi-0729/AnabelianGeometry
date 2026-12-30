/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.PrimeSystems
public import Nyll.NeukirchUchida.Positive.KummerValues
public import Nyll.NeukirchUchida.Positive.Rank.DivisorMatch

/-! # Transporting an actual valuation unit into a system of unit classes -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField KummerMap

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {U : ValuationSubring A} {p d : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L] (M : DivisorMatch φ U p d)
    (c : Coefficients (onPerfections φ))

local notation "P" => perfectClosure K A
local notation "Q" => perfectClosure L B
local notation "ψ" => onPerfections φ

/-- At the original level over the perfections, one valuation unit on the
right gives unit representatives at every exponent on the left. -/
theorem DivisorMatch.baseSystem_units (x : (Q)ˣ)
    (hx : Units.map (algebraMap Q B).toMonoidHom x ∈ M.W.unitGroup) :
    let : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    let : IsAlgClosed B := IsAlgClosure.isAlgClosed L
    let _ := closure_perfection K A
    let _ := closure_perfection L B
    ∀ n hn, c.baseSystem p x n hn ∈ unitClasses (U.comap (algebraMap P A)) n := by
  intro closedA closedB perfA perfB
  have : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
  have : CharP L p := charP_of_injective_ringHom (algebraMap (ZMod p) L).injective p
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : CharP B p := charP_of_injective_ringHom (algebraMap L B).injective p
  have hI (g : Gal(A/P)) :
      g ∈ U.inertiaSubgroupIn P ↔ ψ g ∈ M.W.inertiaSubgroupIn Q := by
    have hg := M.inertia (g.restrictScalars K)
    rw [mem_inertia_iff_difference, mem_inertia_iff_difference] at hg ⊢
    exact hg
  have hx' : x ∈ (M.W.comap (algebraMap Q B)).unitGroup :=
    (M.W.valuation_comap_isEquiv (algebraMap Q B)).eq_one_iff_eq_one.mp hx
  intro n hn
  have := Coefficients.neZero_of_coprime p hn
  obtain ⟨y, hy⟩ := classOf_surjective n (c.baseSystem p x n hn)
  have hrel := ((c.equivariant n).baseEquiv_apply_iff x y).mp hy.symm
  rw [← hy]
  exact (unitClasses_iff_of_rel (p := p) hI (x := x) (y := y) hrel).mp ⟨x, hx', rfl⟩

variable [Infinite K] [Infinite L] [Algebra.EssFiniteType (ZMod p) K]
    [Algebra.EssFiniteType (ZMod p) L] (H : OpenSubgroup Gal(A/perfectClosure K A))

local notation "D" => imageFixedField ψ H
local notation "F" => fixedField H.toSubgroup

/-- The unit statement is uniform at every finite extension of the perfections. -/
theorem DivisorMatch.levelSystem_units (x : (D)ˣ)
    (hx : Units.map (algebraMap D B).toMonoidHom x ∈ M.W.unitGroup) :
    let : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    let : IsAlgClosed B := IsAlgClosure.isAlgClosed L
    let _ := closure_perfection K A
    let _ := closure_perfection L B
    ∀ n hn, c.levelSystem p H x n hn ∈ unitClasses (U.comap (algebraMap F A)) n := by
  intro closedA closedB perfA perfB
  have hx' : x ∈ (M.W.comap (algebraMap D B)).unitGroup :=
    (M.W.valuation_comap_isEquiv (algebraMap D B)).eq_one_iff_eq_one.mp hx
  intro n hn
  have := Coefficients.neZero_of_coprime p hn
  exact (map_unitClasses_onPerfections (ZMod p) (ZMod p) M.inertia H n c).le
    ⟨classOf n x, ⟨x, hx', rfl⟩, rfl⟩

end Nyll.NeukirchUchida.Positive
