/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.MatchedAction
public import Nyll.NeukirchUchida.Local.Upper
public import Nyll.ValuedFieldTheory.Ramification.LocalField.AbsoluteUpper

/-! # Preservation of the full upper ramification filtration -/

@[expose] public section

namespace Nyll.NeukirchUchida.Local

open RamificationTheory.LocalField GaloisLevel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

local notation "S" => SeparableClosure K
local notation "T" => SeparableClosure L
local notation "U" => separableLocalUpperRamificationGroup

/-- Preserve the absolute upper filtration at all real indices, with its
original numbering. The groups are the full absolute Galois groups. -/
def PreservesUpper (φ : Gal(S/K) ≃ₜ* Gal(T/L)) : Prop :=
  ∀ (t : ℝ) (g : Gal(S/K)), g ∈ U K t ↔ φ g ∈ U L t

variable {φ : Gal(SeparableClosure K/K) ≃ₜ* Gal(SeparableClosure L/L)}

/-- Inverting an isomorphism preserves the condition. -/
theorem PreservesUpper.symm (h : PreservesUpper φ) : PreservesUpper φ.symm := by
  intro t g
  rw [h, φ.apply_symm_apply]

/-- The absolute upper groups have exactly the prescribed images. -/
theorem PreservesUpper.map (h : PreservesUpper φ) (t : ℝ) :
    (U K t).map φ.toMulEquiv.toMonoidHom = U L t := by
  ext g
  rw [Subgroup.mem_map_equiv]
  exact (h.symm t g).symm

variable {E : FiniteGaloisIntermediateField K (SeparableClosure K)}
    {F : FiniteGaloisIntermediateField L (SeparableClosure L)}

/-- Preservation on the full groups entails equality of the images at
every pair of corresponding finite Galois levels. -/
theorem PreservesUpper.map_finite (h : PreservesUpper φ) (m : Matches φ E F) (t : ℝ) :
    (localUpperRamificationGroup K E t).map m.equiv.toMonoidHom =
      localUpperRamificationGroup L F t := by
  rw [← separableLocalUpperRamificationGroup_map_restrict K t E,
    ← separableLocalUpperRamificationGroup_map_restrict L t F, ← h.map,
    Subgroup.map_map, Subgroup.map_map]
  exact congrArg (fun f ↦ (U K t).map f) (MonoidHom.ext m.equiv_restrict)

/-- Conversely, the filtration condition can be checked on finite quotients.
No compatibility data beyond the given isomorphism is required. -/
theorem preservesUpper_iff_finite :
    PreservesUpper φ ↔ ∀ {E : FiniteGaloisIntermediateField K S}
      {F : FiniteGaloisIntermediateField L T} (m : Matches φ E F) (t : ℝ),
        (localUpperRamificationGroup K E t).map m.equiv.toMonoidHom =
          localUpperRamificationGroup L F t := by
  refine ⟨fun h _ _ ↦ h.map_finite, fun h t g ↦ ?_⟩
  rw [mem_separableLocalUpperRamificationGroup_iff,
    mem_separableLocalUpperRamificationGroup_iff]
  constructor
  · intro hg F
    obtain ⟨E, m⟩ := exists_match φ.symm F
    rw [← h m.symm t]
    exact ⟨_, hg E, m.symm.equiv_restrict g⟩
  intro hg E
  obtain ⟨F, m⟩ := exists_match φ E
  have hf := hg F
  rw [← h m t, Subgroup.mem_map_equiv, ← m.equiv_restrict g,
    m.equiv.symm_apply_apply] at hf
  exact hf

/-- Any actual realization preserves upper ramification. No topological
or valuative compatibility of the field isomorphism is postulated. -/
theorem preservesUpper_of_realization (e : T ≃+* S)
    (he : ∀ (g : Gal(S/K)) (x : T), φ g x = e.symm (g (e x))) : PreservesUpper φ := by
  rw [preservesUpper_iff_finite]
  intro E F m t
  exact map_upper (m.restrict e he) m.equiv (m.restrict_apply e he) t

end Nyll.NeukirchUchida.Local
