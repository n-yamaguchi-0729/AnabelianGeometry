/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Agreement
public import Nyll.NeukirchUchida.Cyclotomic.NoScaling
public import Nyll.NeukirchUchida.Cyclotomic.Twist

/-! # Recognition of the bottom cyclotomic kernel at a horizontal place -/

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

theorem fixes_of_agreement (hp : p.Prime)
    (ho : IsOpen ((D).map (constantsAction K i) : Set Gal(Ω/ℚ)))
    (x : Kˣ) (hx : ¬∃ a : Kˣ, x * a ^ p ∈ (U.comap (algebraMap K A)).unitGroup)
    (h₄ : p = 2 → ∀ t ∈ I, Fixes (φ t.val) 4)
    {g : Gal(A/K)} (hg : g ∈ D) (hs : Fixes g p) (hs' : Fixes (φ g) p)
    {n : ℕ} (h : Fixes (φ g) (p ^ n)) : Fixes g (p ^ n) := by
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot B (p ^ n)
  obtain ⟨a, ha, hb⟩ := cyclotomic_agreement U i φ hp ho x hx h₄ g hg hs hs' n
  have he : ζ ^ a = ζ ^ 1 := by rw [← hb ζ hζ.pow_eq_one, h _ hζ.pow_eq_one, pow_one]
  have hm := (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, pow_pos hp.pos n, hζ.pow_eq_one⟩).pow_eq_pow_iff_modEq.mp he
  rw [← hζ.eq_orderOf] at hm
  intro z hz
  rw [ha z hz, pow_eq_pow_of_modEq hm hz, pow_one]

/-- Transport of an odd prime cyclotomic kernel follows from one genuinely
ramified class and an open image on the absolute constants. -/
theorem fixes_bottom (hp : p.Prime) (hp' : p ≠ 2)
    (ho : IsOpen ((D).map (constantsAction K i) : Set Gal(Ω/ℚ)))
    (x : Kˣ) (hx : ¬∃ a : Kˣ, x * a ^ p ∈ (U.comap (algebraMap K A)).unitGroup)
    {g : Gal(A/K)} (hg : g ∈ D) (hs : Fixes (φ g) p) : Fixes g p := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨s, ht, htp, -, hn⟩ := exists_conjugator i hp
    (RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup_isClosed K U) ho
  refine remove_torsion φ hp ht htp hn ?_ hg hs
  clear g hg hs
  intro g hg hs hn
  let ρ := (g ^ (p - 1)) ^ (p ^ 2)
  have hρ : ρ ∈ D := (D).pow_mem ((D).pow_mem hg _) _
  have hr := fixes_pred_pow g hp
  have hr' : Fixes ρ p := hr.pow _
  have hr'' : Fixes (φ ρ) p := by
    unfold ρ
    rw [map_pow, map_pow]
    exact (hs.pow _).pow _
  have hn' : ∃ n, ¬ Fixes (φ ρ) (p ^ n) := by
    by_contra! he
    obtain ⟨n, hn⟩ := hn
    exact hn (Fixes.of_bounded_period hp hr (fun h ↦ (hp' h).elim) 2
      (fun m ↦ fixes_of_agreement U i φ hp ho x hx (fun h ↦ (hp' h).elim) hρ hr' hr'' (he m)) n)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K A x) hp.pos
  obtain ⟨t, ht, ht', hm⟩ := primary_inertia U hp (n := 1) x (u := u) (by rwa [pow_one])
    (by rwa [pow_one])
  have hf := inertia_fixes_image U i φ hp ho ht ht' (fun h ↦ (hp' h).elim)
  obtain ⟨v, hv, hv', hvn⟩ := transfer_moved φ hr' (fixes_inertia U ht) hr''
    ((ht'.map φ).fixes_prime hp) (u := u) (by rw [hu, ρ.commutes]) (by rw [hu, t.val.commutes]) hm
  obtain ⟨a, ha⟩ := root_exponent g p
  obtain ⟨b, hb⟩ := root_exponent g⁻¹ p
  have hc := (inertia_powerCongruence U ⟨g, hg⟩ t ht hp.pos ha).map φ
  have hc' := (inertia_powerCongruence U ⟨g⁻¹, (D).inv_mem hg⟩ t ht hp.pos hb).map φ
  rw [map_inv] at hc'
  have hcρ := (inertia_powerCongruence U ⟨ρ, hρ⟩ t ht (pow_pos hp.pos 2)
    (a := 1) (fun z hz ↦ (hr.pow_prime_power hp.ne_zero 2 _ hz).trans (pow_one z).symm)).map φ
  have hcmm : Commute (φ g) (φ ρ) := (((Commute.refl g).pow_right _).pow_right _).map φ
  have he := hc.trivial_of_commuting hc' hcmm hcρ (hp.odd_of_ne_two hp') hf hs hr''
    hn' hv hv' hvn
  intro z hz
  rw [ha z hz, pow_eq_pow_of_modEq he hz, pow_one]

end Nyll.NeukirchUchida.Rigid
