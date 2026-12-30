/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Witnesses

/-!
# The cyclotomic character on a horizontal decomposition group

If the base value group is not p-divisible, a ramified radical reads off
the exponent at every layer of the p-cyclotomic tower. This gives agreement
under an arbitrary isomorphism on the common stabilizer of the p-th roots.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open IsLocalRing Horizontal Nyll.NeukirchUchida.Cyclotomic

variable {K A L B : Type*} [Field K] [Field A] [Field L] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]
    (U : ValuationSubring A) [CharZero (ResidueField U)]
    {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (i : Ω →+* A)
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) {p : ℕ}

local notation "D" => U.decompositionSubgroup K
local notation "I" => U.inertiaSubgroup K

omit [CharZero L] in
/-- A pro-p inertia element remains trivial on the full tower after transport,
provided it remains trivial on fourth roots in the case p = 2. -/
theorem inertia_fixes_image (hp : p.Prime)
    (ho : IsOpen ((D).map (constantsAction K i) : Set Gal(Ω/ℚ)))
    {t : U.decompositionSubgroup K} (ht : t ∈ I) (htp : IsPElement p t.val)
    (h₄ : p = 2 → Fixes (φ t.val) 4) (n : ℕ) : Fixes (φ t.val) (p ^ n) := by
  obtain ⟨s, -, -, -, he⟩ := power_conjugator U i hp ho
  obtain ⟨a, m, hc, ha⟩ := (he t ht).2
  exact (hc.map φ).fixes_tower hp ha ((htp.map φ).fixes_prime hp) h₄ n

/-- Compare the p-adic cyclotomic characters on the common bottom stabilizer.
For odd primes there is no condition at fourth roots. -/
theorem cyclotomic_agreement (hp : p.Prime)
    (ho : IsOpen ((D).map (constantsAction K i) : Set Gal(Ω/ℚ)))
    (x : Kˣ) (hx : ¬∃ a : Kˣ, x * a ^ p ∈ (U.comap (algebraMap K A)).unitGroup)
    (h₄ : p = 2 → ∀ t ∈ I, Fixes (φ t.val) 4)
    (g : Gal(A/K)) (hg : g ∈ D) (hs : Fixes g p) (hs' : Fixes (φ g) p) (n : ℕ) :
    ∃ a : ℕ, (∀ z : A, z ^ (p ^ n) = 1 → g z = z ^ a) ∧
      (∀ z : B, z ^ (p ^ n) = 1 → φ g z = z ^ a) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  cases n with
  | zero =>
    refine ⟨1, ?_, ?_⟩ <;> intro z hz <;> rw [pow_zero, pow_one] at hz <;>
      rw [hz, map_one, one_pow]
  | succ n =>
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K A x) hp.pos
    obtain ⟨t, ht, ht', hm⟩ := primary_inertia U hp (n := 1) x (u := u) (by rwa [pow_one])
      (by rwa [pow_one])
    have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨a, ha⟩ := root_exponent g (p ^ (n + 1))
    have hc := inertia_powerCongruence U ⟨g, hg⟩ t ht (pow_pos hp.pos _) ha
    exact ⟨a, hc.both φ hp hs hs' (fixes_inertia U ht)
      (inertia_fixes_image U i φ hp ho ht ht' (fun h ↦ h₄ h t ht) _)
      (by rw [hu, g.commutes]) (by rw [hu, t.val.commutes]) hm⟩

end Nyll.NeukirchUchida.Rigid
