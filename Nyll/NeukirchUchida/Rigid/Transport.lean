/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.VerticalWitness
public import Nyll.NeukirchUchida.Rigid.Arithmetic
public import Nyll.NeukirchUchida.Rigid.Bottom

/-!
# Transport of horizontal decomposition groups

A ramified class for each prime rules out a vertical arithmetic image.
Consequently pro-2 inertia acts trivially on the target constants, and
the transported decomposition group preserves a horizontal rank-one place.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open IsLocalRing Horizontal Nyll.NeukirchUchida.Cyclotomic NumberField MulAction
open scoped Pointwise

variable {K A L B : Type*} [Field K] [Field A] [Field L] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]
    (U : ValuationSubring A) [CharZero (ResidueField U)]
    {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (i : Ω →+* A) (j : Ω →+* B)
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "D" => U.decompositionSubgroup K
local notation "I" => U.inertiaSubgroup K

variable (ho : IsOpen ((U.decompositionSubgroup K).map (constantsAction K i) : Set Gal(Ω/ℚ)))
    (hv : ∀ p : ℕ, p.Prime → ∃ x : Kˣ, ¬ ∃ a : Kˣ, x * a ^ p ∈ (U.comap (algebraMap K A)).unitGroup)

include ho hv

/-- The transported decomposition group does not stabilize a prime on the constants. -/
theorem not_vertical (P : Ideal (𝓞 Ω)) (hP : P.IsPrime) (hn : P.under ℤ ≠ ⊥) :
    ¬∀ g ∈ D, constantsAction L j (φ g) ∈ stabilizer Gal(Ω/ℚ) P := by
  intro he
  obtain ⟨p, hp, h₂, g, hg, hn, hf⟩ := vertical_witness i j φ D ho P hn he 2
  obtain ⟨x, hx⟩ := hv p hp
  exact hn (fixes_bottom U i φ hp h₂.ne' ho x hx hg hf)

variable (h₄ : ∀ g ∈ U.decompositionSubgroup K, Fixes (φ g) 4)

include h₄

/-- Every pro-2 element of horizontal inertia is trivial on the target constants. -/
theorem inertia_kernel {t : U.decompositionSubgroup K} (ht : t ∈ I) (hp : IsPElement 2 t.val) :
    constantsAction L j (φ t.val) = 1 := by
  let f : Gal(A/K) →ₜ* Gal(Ω/ℚ) :=
    ⟨(constantsAction L j).comp φ.toMulEquiv.toMonoidHom,
      (constantsAction_continuous L j).comp φ.continuous⟩
  have hf (g) (hg : g ∈ D) : Fixes (f g) 4 := (fixes_constants_iff j).mpr (h₄ g hg)
  obtain ⟨s, hs, -, h⟩ := power_pair_of_inertia U i ho ht hp
  by_contra hn
  obtain ⟨P, hP, hn', he⟩ := h.arithmetic f (hf s hs) (hf _ t.property) hn
  exact not_vertical U i j φ ho hv P hP hn' fun g hg ↦ he g (inertia_normalized U ht g hg)

include j in
/-- A transported horizontal decomposition group preserves a rank-one
valuation of residue characteristic zero. -/
theorem horizontal_image [FinTrdeg ℚ L] :
    ∃ V : ValuationSubring B, IsCoatom V ∧ CharZero (ResidueField V) ∧
      ∀ g ∈ D, φ g ∈ V.decompositionSubgroup L := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  obtain ⟨x, hx⟩ := hv 2 Nat.prime_two
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K A x) Nat.prime_two.pos
  obtain ⟨t, ht, hm, -, s, hs, -, h⟩ := exists_power_pair U i ho (n := 1) x (u := u)
    (by rwa [pow_one]) (by rwa [pow_one])
  have hn : φ t.val ≠ 1 := fun e ↦ hm (congrArg (fun g : Gal(A/K) ↦ g u)
    (φ.injective (e.trans (map_one φ).symm)))
  exact h.horizontal ⟨φ.toMulEquiv.toMonoidHom, φ.continuous⟩ (h₄ _ hs) (h₄ _ t.property)
    hn j D (inertia_normalized U ht) (not_vertical U i j φ ho hv)

end Nyll.NeukirchUchida.Rigid
