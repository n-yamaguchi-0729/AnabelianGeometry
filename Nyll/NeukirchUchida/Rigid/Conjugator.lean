/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Primary
public import Nyll.NeukirchUchida.Horizontal.ArithmeticRestriction
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# A pro-p conjugator acting nontrivially on the p-power roots of unity

The cyclotomic degrees are unbounded. Consequently any closed subgroup
with open image on the algebraic constants has a pro-p element acting
nontrivially on the tower, even after fixing fourth roots.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open IntermediateField Horizontal Nyll.NeukirchUchida.Cyclotomic

variable {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {p : ℕ}

/-- Every open arithmetic subgroup moves a root of p-power order. -/
theorem moved_root (hp : p.Prime) (U : OpenSubgroup Gal(Ω/ℚ)) :
    ∃ (g : Gal(Ω/ℚ)), g ∈ U ∧ ∃ (n : ℕ) (z : Ω), z ^ (p ^ n) = 1 ∧ g z ≠ z := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  let E := fixedField U.toSubgroup
  have : FiniteDimensional ℚ E := finiteDimensional_fixedField_of_isOpen _ U.isOpen
  let d := Module.finrank ℚ E
  let m := p ^ (d + 1)
  have hm : 0 < m := pow_pos hp.pos _
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω m
  by_contra! hn
  have he : z ∈ E := (mem_fixedField_iff _ _).mpr fun g hg ↦ hn g hg (d + 1) z hz.pow_eq_one
  have hp' : IsPrimitiveRoot (⟨z, he⟩ : E) m :=
    IsPrimitiveRoot.of_map_of_injective (f := E.val) hz E.val.injective
  have hb := hp'.lcm_totient_le_finrank (K := ℚ) hp'
    (Polynomial.cyclotomic.irreducible_rat (Nat.lcm_pos hm hm))
  rw [Nat.lcm_self, show m = p ^ (d + 1) from rfl, Nat.totient_prime_pow_succ hp] at hb
  exact (Nat.lt_pow_self (n := d) hp.one_lt).not_ge
    ((Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.one_lt)).trans hb)

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [CharZero K]
    [IsAlgClosure K A] (i : Ω →+* A)

omit [IsAlgClosure K A] in
/-- The kernel of a cyclotomic character can be tested on the field of constants. -/
theorem fixes_constants_iff {g : Gal(A/K)} {n : ℕ} [NeZero n] :
    Fixes (constantsAction K i g) n ↔ Fixes g n := by
  constructor
  · intro h z hz
    obtain ⟨a, ha⟩ := (constantRoots i n).surjective (rootsOfUnity.mkOfPowEq z hz)
    have he : i a.val.val = z := congrArg (fun x : rootsOfUnity n A ↦ x.val.val) ha
    rw [← he, ← constantsAction_apply, h _ ((mem_rootsOfUnity' _ _).mp a.property)]
  · intro h z hz
    apply i.injective
    rw [constantsAction_apply, h _ (by rw [← map_pow, hz, map_one])]

/-- Extract a pro-p element acting nontrivially on the tower, which also
fixes the fourth roots. -/
theorem exists_conjugator (hp : p.Prime) {D : Subgroup Gal(A/K)}
    (hc : IsClosed (D : Set Gal(A/K)))
    (ho : IsOpen (D.map (constantsAction K i) : Set Gal(Ω/ℚ))) :
    ∃ s ∈ D, IsPElement p s ∧ Fixes s 4 ∧ ∃ n : ℕ, ¬Fixes s (p ^ n) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let H : OpenSubgroup Gal(Ω/ℚ) := ⟨D.map (constantsAction K i), ho⟩
  obtain ⟨_, ⟨⟨g, hg, rfl⟩, h₁, h₂⟩, n, z, hz, hn⟩ :=
    moved_root hp (H ⊓ (rootStabilizer ℚ Ω p ⊓ rootStabilizer ℚ Ω 4))
  have hf := (fixes_constants_iff i).mp (mem_rootStabilizer.mp h₁)
  have hf' := (fixes_constants_iff i).mp (mem_rootStabilizer.mp h₂)
  have hz' : i z ^ (p ^ n) = 1 := by rw [← map_pow, hz, map_one]
  have he : g (i z) ≠ i z := by rw [← constantsAction_apply]; exact i.injective.ne hn
  let J := D ⊓ (rootStabilizer K A 4).toSubgroup
  have hJ : IsClosed (J : Set Gal(A/K)) := hc.inter (rootStabilizer K A 4).isClosed
  obtain ⟨s, ⟨hs, hs'⟩, ht, hm⟩ := exists_primary_moving hp hJ
    (show g ∈ J from ⟨hg, mem_rootStabilizer.mpr hf'⟩) he (hf.pow_prime_power hp.ne_zero _ _ hz')
  exact ⟨s, hs, ht, mem_rootStabilizer.mp hs', n, fun h ↦ hm (h _ hz')⟩

/-- The action on each finite cyclotomic layer admits a common exponent. -/
theorem root_exponent (g : Gal(A/K)) (m : ℕ) [NeZero m] :
    ∃ a : ℕ, ∀ z : A, z ^ m = 1 → g z = z ^ a := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A m
  obtain ⟨a, -, _, he⟩ := hζ.isPrimitiveRoot_iff.mp (hζ.map_of_injective g.injective)
  refine ⟨a, fun z hz ↦ ?_⟩
  obtain ⟨j, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, ← he, pow_right_comm]

end Nyll.NeukirchUchida.Rigid
