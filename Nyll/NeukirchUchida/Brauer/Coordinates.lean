/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Brauer.Homogeneous
public import Nyll.NeukirchUchida.Brauer.Coefficients

/-! # Realizing degree-two classes in the Brauer group -/

@[expose] public section

open ClassFieldTheory.Brauer CategoryTheory TopRep ContinuousCohomology
open TopRep.TrivialDegreeTwoCocycles

namespace Nyll.NeukirchUchida.Detection

universe u
variable {K : Type u} [Field K] {p : ℕ} [NeZero p] {ζ : Kˣ}

local notation "Ω" => SeparableClosure K
local notation "Γ" => Gal(Ω/K)

/-- The Brauer class obtained by expressing a cocycle in powers of a primitive root. -/
def BrauerClass (hζ : IsPrimitiveRoot ζ p) (c : Γ → Γ → ZMod p) (x : Br K) : Prop :=
  ∃ z : cocycles (separableMuTopRep K p) 2, Represents (muEquiv hζ) c z ∧
    separableMuH2ToBr K p (π _ 2 z) = x

variable {hζ : IsPrimitiveRoot ζ p}
  {c : Gal(SeparableClosure K/K) → Gal(SeparableClosure K/K) → ZMod p} {x : Br K}

theorem Cocycle.brauer (hc : Cocycle c) (hζ : IsPrimitiveRoot ζ p) :
    ∃ x : Br K, BrauerClass hζ c x := by
  obtain ⟨z, hz⟩ := hc.exists_representative (muEquiv hζ) (mu_trivial hζ)
  exact ⟨_, z, hz, rfl⟩

variable [CharZero K]

local instance : LocallyCompactSpace Γ := by
  let : CompactSpace Γ := (InfiniteGalois.continuousMulEquivToLimit K Ω).symm.compactSpace
  let : T2Space Γ := krullTopology_t2
  exact LocallyCompactSpace.of_hasBasis
    (fun g ↦ isCompact_univ.isCompact_isClosed_basis_nhds (x := g) Filter.univ_mem)
    (fun _ _ h ↦ h.2.1)

theorem BrauerClass.zero_iff (h : BrauerClass hζ c x) : x = 0 ↔ Boundary c := by
  obtain ⟨z, hz, rfl⟩ := h
  have hi : Function.Injective (separableMuH2ToBr K p) :=
    separableMuH2ToBr_injective K ⟨p, NeZero.pos p⟩ (by
      exact_mod_cast (NeZero.ne p))
  rw [hz.boundary_iff (mu_trivial hζ)]
  exact map_eq_zero_iff _ hi

theorem cocycle_of_torsion (hζ : IsPrimitiveRoot ζ p) (hx : p • x = 0) :
    ∃ c : Γ → Γ → ZMod p, Cocycle c ∧ BrauerClass hζ c x := by
  have hn : (p : K) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  obtain ⟨y, rfl⟩ := (mem_range_separableMuH2ToBr_iff K ⟨p, NeZero.pos p⟩ hn x).mpr hx
  obtain ⟨z, rfl⟩ := π_surjective _ _ y
  obtain ⟨c, hc, hz⟩ := cocycle_of_cycle (muEquiv hζ) (mu_trivial hζ) z
  exact ⟨c, hc, z, hz, rfl⟩

end Nyll.NeukirchUchida.Detection
