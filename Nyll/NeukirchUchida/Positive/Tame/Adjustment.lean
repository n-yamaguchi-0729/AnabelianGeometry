/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Restriction
public import Nyll.NeukirchUchida.Positive.Tame.Finite
import Mathlib.Algebra.CharP.Algebra

/-! # Correcting conjugation on each finite Galois subextension -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open RamificationTheory.HilbertRamification.ValuationSubring

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {U : ValuationSubring A}

open Nyll.NeukirchUchida.Cyclotomic

variable {p ℓ q : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [CharP (ResidueField U) p]

/-- On a finite level we can require the correcting element to lie
in any subgroup containing both elements to be compared. -/
theorem level_correction_in (hne : ℓ ≠ p) (g : U.decompositionSubgroup K)
    (t : U.inertiaSubgroup K) (J : Subgroup (U.inertiaSubgroup K))
    (ht : t ∈ J) (hg : MulAut.conjNormal g t ∈ J)
    (E : FiniteGaloisIntermediateField K A) {n : ℕ} (hn : levelI E U t ^ (ℓ ^ n) = 1)
    (h : ∀ z : ResidueField U, z ^ ℓ ^ n = 1 → residueAction K U g z = z ^ q) :
    ∃ c ∈ J, levelD E U (c.val * g * t.val * (c.val * g)⁻¹) = levelD E U (t.val ^ q) := by
  let W := U.comap (algebraMap E A)
  let f := ResidueField.map (U.comapHom (algebraMap E A))
  have : CharP (ResidueField W) p := f.charP f.injective p
  have hf (z : ResidueField W) (hz : z ^ ℓ ^ n = 1) :
      residueAction K W (levelD E U g) z = z ^ q := by
    apply f.injective
    rw [map_pow]
    exact (levelD_reduction E U g z).trans (h _ (by rw [← map_pow, hz, map_one]))
  have hc : MulAut.conjNormal (levelD E U g) (levelI E U t) ∈ J.map (levelI E U) := by
    refine ⟨MulAut.conjNormal g t, hg, Subtype.ext ?_⟩
    change levelD E U (g * t.val * g⁻¹) = levelD E U g * levelD E U t.val * (levelD E U g)⁻¹
    rw [map_mul, map_mul, map_inv]
  obtain ⟨_, ⟨c, hc', rfl⟩, he⟩ := finite_correction hne (levelD E U g) (levelI E U t)
    (J.map (levelI E U)) ⟨t, ht, rfl⟩ hc hn hf
  have hi := congrArg Subtype.val he
  change levelD E U c.val * (levelD E U g * levelD E U t.val * (levelD E U g)⁻¹) *
    (levelD E U c.val)⁻¹ = (levelD E U t.val) ^ q at hi
  refine ⟨c, hc', ?_⟩
  rw [map_mul, map_mul, map_inv, map_mul, map_pow, mul_inv_rev]
  simpa only [mul_assoc] using hi

/-- An inertia correction can be chosen upstairs so that the desired
conjugation law holds on any prescribed normal finite subextension. -/
theorem level_correction (hne : ℓ ≠ p) (g : U.decompositionSubgroup K)
    (t : U.inertiaSubgroup K) (ht : IsPElement ℓ t.val.val)
    (h : ∀ (n : ℕ) (z : ResidueField U), z ^ ℓ ^ n = 1 → residueAction K U g z = z ^ q)
    (E : FiniteGaloisIntermediateField K A) :
    ∃ c : U.inertiaSubgroup K, levelD E U (c.val * g * t.val * (c.val * g)⁻¹) =
      levelD E U (t.val ^ q) := by
  obtain ⟨n, hn⟩ := levelI_order E U ht
  obtain ⟨c, -, hc⟩ := level_correction_in hne g t ⊤ trivial trivial E hn (h n)
  exact ⟨c, hc⟩

end Nyll.NeukirchUchida.Positive
