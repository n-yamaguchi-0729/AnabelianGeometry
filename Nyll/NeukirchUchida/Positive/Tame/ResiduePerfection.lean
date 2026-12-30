/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.ConstantAction
public import Nyll.NeukirchUchida.Horizontal.ResidueExtension

/-! # Passage of the finite constant field through residue perfection -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField IsLocalRing

variable {k R S : Type*} [Field k] [Field R] [Field S]
    [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S]
    {p : ℕ} [Fact p.Prime] [CharP k p]

/-- A purely inseparable extension introduces no new algebraic
constants when the old field of constants is finite. -/
theorem finite_constants_of_powers [Finite (algebraicClosure k R)]
    (h : ∀ z : S, ∃ (n : ℕ) (y : R), algebraMap R S y = z ^ p ^ n) :
    Finite (algebraicClosure k S) := by
  have : CharP S p := charP_of_injective_ringHom (algebraMap k S).injective p
  let C := algebraicClosure k R
  have : CharP C p := charP_of_injective_ringHom (algebraMap k C).injective p
  let i := (algebraMap R S).comp (algebraMap C R)
  apply Set.finite_coe_iff.mpr
  apply (Set.finite_range i).subset
  intro x hx
  obtain ⟨n, y, hy⟩ := h x
  have hxa : IsAlgebraic k x := mem_algebraicClosure_iff.mp hx
  have hya : IsAlgebraic k y := (isAlgebraic_algebraMap_iff (A := S)
    (algebraMap R S).injective).mp (hy.symm ▸ hxa.pow (p ^ n))
  let a : C := ⟨y, mem_algebraicClosure_iff.mpr hya⟩
  obtain ⟨b, hb⟩ := (iterateFrobeniusEquiv C p n).surjective a
  refine ⟨b, ?_⟩
  apply iterateFrobenius_inj S p n
  rw [iterateFrobeniusEquiv_def] at hb
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, hb]
  exact hy

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [CharP K p]
    (U : ValuationSubring A)

open scoped Horizontal

local notation "P" => perfectClosure K A
local notation "W" => U.comap (algebraMap P A)
local notation "V" => ValuationSubring.comap W (algebraMap K P)

include p in
/-- Perfection of the ground field induces a purely inseparable
extension of the residue field at any valuation. -/
theorem residue_powers (z : ResidueField W) :
    ∃ (n : ℕ) (y : ResidueField V),
      algebraMap (ResidueField V) (ResidueField W) y = z ^ p ^ n := by
  obtain ⟨a, rfl⟩ := residue_surjective z
  obtain ⟨n, y, hy⟩ := (mem_perfectClosure_iff_pow_mem p).mp a.val.property
  have he : algebraMap K P y = a.val ^ p ^ n := Subtype.ext hy
  have hv : y ∈ V := by
    rw [ValuationSubring.mem_comap, he]
    exact (W).pow_mem a.property _
  refine ⟨n, residue V ⟨y, hv⟩, ?_⟩
  rw [Horizontal.residue_algebraMap, ← map_pow]
  exact congrArg (residue W) (Subtype.ext he)

end Nyll.NeukirchUchida.Positive
