/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.KummerReduction
public import Nyll.NeukirchUchida.KummerMap.ResidueTower

/-! # The entire specialization tower at a matched pair of valuations -/

public section

namespace Nyll.NeukirchUchida.Positive

open KummerMap

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L] (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {U : ValuationSubring A} {W : ValuationSubring B}

include k l in
/-- A single system of residue class equivalences specializes the field-level
equivalences at all levels. It commutes with both exponent reduction and
passage to any higher finite extension. -/
theorem existsUnique_residueTower_onPerfections
    (hD : ∀ g, g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L)
    (hI : ∀ g, g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L)
    (c : Coefficients (onPerfections φ)) :
    let : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    let : IsAlgClosed B := IsAlgClosure.isAlgClosed L
    let _ := closure_perfection K A
    let _ := closure_perfection L B
    ∃! r, c.IsResidueTower U W r := by
  intro closedA closedB perfA perfB
  exact c.existsUnique_residueTower U W
    (fun H ↦ existsUnique_specialization_onPerfections k l hD hI H c)
    (fun H n _ ↦ (map_unitClasses_onPerfections k l hI H n c).le)

end Nyll.NeukirchUchida.Positive
