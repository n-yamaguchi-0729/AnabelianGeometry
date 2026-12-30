/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.GeometricPowers
public import Nyll.NeukirchUchida.Positive.Rank.MatchSymmetry
public import Nyll.NeukirchUchida.Positive.GeometricTransport
public import Nyll.NeukirchUchida.Horizontal.GenericFamily
public import Mathlib.Algebra.Algebra.ZMod

/-! # Transporting periodicity to powers at a family of divisors -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing IntermediateField KummerMap
open scoped Horizontal
open Horizontal (GenericFamily unit_at_iff)

variable {ι K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    {U : ι → ValuationSubring A}
    [Algebra (ZMod p) A]

local notation "C" => constantExtension (ZMod p) K A
local notation "D" => constantExtension (ZMod p) L B

/-- If every fixed function on the opposite side has periodic
reduction almost everywhere, every Kummer class on the geometric
field is eventually trivial after reduction and perfection. -/
theorem powers_of_periodic {l : Filter ι} (P : ∀ i, DivisorMatch φ (U i) p d)
    (hd : Algebra.trdeg (ZMod p) K = ↑(d + 1))
    (hw : GenericFamily l (fun i ↦ (P i).W))
    (h : ∀ b : B, ∀ᶠ i in l, ¬ AperiodicResidue p (P i).W b)
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hne : ℓ ≠ p) (x : (C)ˣ) :
    ∀ᶠ i in l, ∀ hx : algebraMap C A x ∈ U i, IsUnit (⟨_, hx⟩ : U i) →
      ∃ z ∈ perfectClosure (ResidueField ((U i).comap (algebraMap C A))) (ResidueField (U i)),
        z ^ ℓ = residue (U i) ⟨_, hx⟩ := by
  let _ := ((algebraMap L B).comp (algebraMap (ZMod p) L)).toAlgebra
  have : IsScalarTower (ZMod p) L B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (ZMod p) K A := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  obtain ⟨f, hf⟩ := exists_geometric_transport φ.symm p ℓ hne
  obtain ⟨y, hy⟩ := classOf_surjective ℓ (f.symm (classOf ℓ x))
  have he : f (classOf ℓ y) = classOf ℓ x := by rw [hy, f.apply_symm_apply]
  let b := Units.map (algebraMap D B).toMonoidHom y
  filter_upwards [hw.units b, h b] with i hb hn
  intro hx ux
  have hy' : algebraMap D B y ∈ (P i).W := (unit_at_iff.mp hb).1
  have uy : IsUnit (⟨_, hy'⟩ : (P i).W) :=
    ((P i).W.valuation_eq_one_iff _).mpr (((P i).W.mem_unitGroup_iff _).mp hb)
  let a := residue (P i).W ⟨_, hy'⟩
  have h₀ : (P i).e a ≠ 0 := (map_ne_zero _).mpr ((residue_ne_zero_iff_isUnit _).mpr uy)
  have ha : ¬ Aperiodic p ((P i).e a) := by
    intro h'
    have h'' := h'.map (P i).e.symm
    rw [RingEquiv.symm_apply_apply] at h''
    exact hn ⟨hy', h''⟩
  obtain ⟨r, hr, hz⟩ := hf ((P i).symm hd)
  obtain ⟨z, hm, he'⟩ := hz y x he hy' hx uy ux
  exact geometric_root_of_ratio (U i) (geometric_value_mem (U i) (x : C) hx)
    ha h₀ hℓ.out.pos hr hm he'

end Nyll.NeukirchUchida.Positive
