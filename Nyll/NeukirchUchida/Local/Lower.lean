/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Valuation
public import Nyll.ValuedFieldTheory.Ramification.LocalField.Core
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionTopology
public import Nyll.ValuedFieldTheory.Valuation.LocalRingEquiv

/-! # Lower ramification under a change of local base field -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher

variable {K L E F : Type*} [Field K] [Field L] [Field E] [Field F]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K E] [Algebra L F] [FiniteDimensional K E] [FiniteDimensional L F]
    [IsGalois K E] [IsGalois L F]

local notation "𝒱" => chosenLocalExtensionCompleteDVF K E
local notation "𝒲" => chosenLocalExtensionCompleteDVF L F

/-- An isomorphism of the fields upstairs identifies the chosen valuation
rings, even over unrelated local bases. -/
theorem extension_integral_iff (e : F ≃+* E) (x : F) :
    e x ∈ (𝒱).valuation.valuationSubring ↔ x ∈ (𝒲).valuation.valuationSubring := by
  let := finiteExtensionSpectralNormedField K E
  let := finiteExtensionSpectralValuativeRel K E
  have := finiteExtensionSpectralIsNonarchimedeanLocalField K E
  let := finiteExtensionSpectralNormedField L F
  let := finiteExtensionSpectralValuativeRel L F
  have := finiteExtensionSpectralIsNonarchimedeanLocalField L F
  exact valuation_ring_iff (𝒱).valuation (𝒲).valuation e x

/-- An equivariant isomorphism on a pair of finite Galois extensions over
local fields preserves all real lower groups, including inertia. -/
theorem lower_iff (e : F ≃+* E) (g : Gal(E/K)) (h : Gal(F/L))
    (he : ∀ x : F, e (h x) = g (e x)) (t : ℝ) :
    g ∈ localLowerRamificationGroup K E t ↔ h ∈ localLowerRamificationGroup L F t := by
  let r : (𝒲).valuationSubring ≃+* (𝒱).valuationSubring :=
    { toFun := fun a ↦ ⟨e a, (extension_integral_iff (K := K) (L := L) e a).mpr a.property⟩
      invFun := fun b ↦ ⟨e.symm b,
        (extension_integral_iff (K := L) (L := K) e.symm b).mpr b.property⟩
      left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a)
      right_inv := fun b ↦ Subtype.ext (e.apply_symm_apply b)
      map_add' := fun x y ↦ Subtype.ext (map_add e (x : F) (y : F))
      map_mul' := fun x y ↦ Subtype.ext (map_mul e (x : F) (y : F)) }
  let g' := valuationSubringAutOfUniqueExtension
    (base := (localCompleteDVF K).toDVF) (target := (chosenLocalExtensionCompleteDVF K E).toDVF)
    (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K E) g
  let h' := valuationSubringAutOfUniqueExtension
    (base := (localCompleteDVF L).toDVF) (target := (chosenLocalExtensionCompleteDVF L F).toDVF)
    (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension L F) h
  have hd (x : (𝒲).valuationSubring) : r (h' x - x) = g' (r x) - r x := by
    apply Subtype.ext
    change e (h (x : F) - x) = g (e x) - e x
    rw [map_sub, he]
  have hu (x : (𝒲).valuationSubring) :=
    ValuationTheory.ringEquiv_mem_maximalIdeal_pow_iff r (realRamificationExponent t) (h' x - x)
  constructor
  · intro hg x
    apply (hu x).mp
    rw [hd]
    exact hg (r x)
  intro hh y
  obtain ⟨x, rfl⟩ := r.surjective y
  have ha := (hu x).mpr (hh x)
  rw [hd] at ha
  exact ha

end Nyll.NeukirchUchida.Local
