/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Compact
public import Nyll.NeukirchUchida.Positive.Tame.PrincipalUnit
public import Nyll.NeukirchUchida.Positive.KummerDescent
public import Nyll.NeukirchUchida.Horizontal.ResidueExtension

/-! # Arbitrarily small corrections of a decomposition element -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic IsLocalRing
open RamificationTheory.HilbertRamification.ValuationSubring

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosed A]
    {p ℓ : ℕ} [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime] [CharP A p]
    {U : ValuationSubring A}

/-- At a finite level, congruence to a power can be achieved by a
correction in the same subgroup as the two inertia elements. -/
theorem level_conjugation (hne : ℓ ≠ p) (g : U.decompositionSubgroup K)
    (t : U.inertiaSubgroup K) (ht : IsPElement ℓ t.val.val)
    (H : OpenSubgroup Gal(A/K)) (htH : t.val.val ∈ H)
    (hgH : g.val * t.val.val * g.val⁻¹ ∈ H) (E : FiniteGaloisIntermediateField K A) :
    ∃ c : U.inertiaSubgroup K, c.val.val ∈ H ∧
      ∃ q : ℕ, levelD E U (c.val * g * t.val * (c.val * g)⁻¹) = levelD E U (t.val ^ q) := by
  let J := H.toSubgroup.comap
    ((U.decompositionSubgroup K).subtype.comp (U.inertiaSubgroup K).subtype)
  have : CharP (ResidueField U) p := residue_charP U
  have := Horizontal.isAlgClosed_residueField U
  obtain ⟨n, hn⟩ := levelI_order E U ht
  have := neZero_cast (ResidueField U)
    (((Nat.coprime_primes hp.out hℓ.out).mpr hne.symm).pow_right n)
  obtain ⟨q, -, hq⟩ := KummerAction.cyclotomic_exponent
    (residueAction K U g) (ℓ ^ n)
  obtain ⟨c, hc, he⟩ := level_correction_in hne g t J htH hgH E hn hq
  exact ⟨c, hc, q, he⟩

end Nyll.NeukirchUchida.Positive
