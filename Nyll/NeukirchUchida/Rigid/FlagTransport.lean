/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Transport
public import Nyll.NeukirchUchida.Rigid.ResidueKernel
public import Nyll.NeukirchUchida.Rigid.UnitRadical

/-!
# Transport of horizontal pro-2 inertia

A minimal invariant refinement of the rank-one target receives the entire
pro-2 part of inertia. This controls all 2-power radicals of units.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open IsLocalRing Horizontal Nyll.NeukirchUchida.Cyclotomic

variable {K A L B : Type*} [Field K] [Field A] [Field L] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]
    [FinTrdeg ℚ L] (U : ValuationSubring A) [CharZero (ResidueField U)]
    {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (i : Ω →+* A) (j : Ω →+* B)
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "D" => U.decompositionSubgroup K
local notation "I" => U.inertiaSubgroup K

include j in
/-- A horizontal decomposition group, together with its pro-2 inertia, is
carried into the corresponding groups of a horizontal valuation. -/
theorem horizontal_inertia
    (ho : IsOpen ((D).map (constantsAction K i) : Set Gal(Ω/ℚ)))
    (hv : ∀ p : ℕ, p.Prime → ∃ x : Kˣ, ¬ ∃ a : Kˣ, x * a ^ p ∈ (U.comap (algebraMap K A)).unitGroup)
    (h₄ : ∀ g ∈ D, Fixes (φ g) 4) :
    ∃ V : ValuationSubring B, V ≠ ⊤ ∧ CharZero (ResidueField V) ∧
      (∀ g ∈ D, φ g ∈ V.decompositionSubgroup L) ∧
      ∀ t ∈ I, IsPElement 2 t.val → ∃ s ∈ V.inertiaSubgroup L, s.val = φ t.val := by
  let H := (D).map φ.toMulEquiv.toMonoidHom
  have hH (g) (hg : g ∈ D) : φ g ∈ H := ⟨g, hg, rfl⟩
  obtain ⟨W, hW, -, he⟩ := horizontal_image U i j φ ho hv h₄
  have hw : H ≤ W.decompositionSubgroup L := by
    rintro _ ⟨g, hg, rfl⟩
    exact he g hg
  obtain ⟨V, hV, hm⟩ := exists_minimal H W hw
  have hc : CharZero (ResidueField V) := by
    by_contra hz
    obtain ⟨P, hp, hn, hh⟩ := exists_center (K := L) j V hz
    exact not_vertical U i j φ ho hv P hp hn fun g hg ↦ hh _ _
      (fun x ↦ (constantsAction_apply L j (φ g) x).symm) (hm.1 (hH g hg))
  refine ⟨V, ne_top_of_le_ne_top hW.1 hV, hc, fun g hg ↦ hm.1 (hH g hg), ?_⟩
  intro t ht hp
  obtain ⟨s, hs, -, h⟩ := power_pair_of_inertia U i ho ht hp
  let f : Gal(A/K) →ₜ* Gal(B/L) := ⟨φ.toMulEquiv.toMonoidHom, φ.continuous⟩
  refine ⟨_, (h.map f).inertia j (hH _ hs) (hH _ t.property)
    (h₄ _ hs) (h₄ _ t.property) ?_ hm, rfl⟩
  rintro _ ⟨g, hg, rfl⟩
  exact map_conjugate f (inertia_normalized U ht g hg)

end Nyll.NeukirchUchida.Rigid
