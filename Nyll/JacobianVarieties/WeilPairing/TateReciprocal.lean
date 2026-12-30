/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.JacobianVarieties.WeilPairing.TateCoordinates
public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.ReciprocalLatticeWeights

/-! # Reciprocity for the weighted Picard Tate action -/

public section

universe u v

open Function

namespace AlgebraicCurve.DivisorialWeilPairingData

variable {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]
    [HasPrincipalDivisors K F] {ℓ : ℕ} [Fact ℓ.Prime]
    (w : ∀ n : ℕ, DivisorialWeilPairingData K F (ℓ ^ n))
    (hw : ∀ n, Injective (w n).toHom)
    (hlift : ∀ (n : ℕ) (x : Pic0 K F), ((ℓ ^ n : ℕ) : ℤ) • x = 0 →
      ∃ t : TateModule ℓ (Pic0 K F), t.val n = x)

local notation "T" => TateModule ℓ (Pic0 K F)

include hw hlift

/-- Injectivity at each level and surjectivity of the Tate
projections give joint separation on the original integral module. -/
theorem tatePair_separating (x : T) (hx : ∀ n (y : T), (w n).tatePair x y = 1) :
    x = 0 := by
  apply TateModule.levels ℓ
  intro n
  have he : Pic0.tateCoordinate ℓ n x = 0 := by
    apply hw n
    rw [map_zero]
    apply Additive.toMul.injective
    ext c
    obtain ⟨t, ht⟩ := hlift n c.val (Pic0.mem_torsion.mp c.property)
    have hc : Pic0.tateCoordinate ℓ n t = c := Subtype.ext ht
    rw [← hc]
    exact congrArg Units.val (hx n t)
  exact congrArg Subtype.val he

/-- When the weighted inverse Frobenius has an integral
eigenvector, its reciprocal weight occurs over the same ring.
Finite-level values suffice even at the prime two. -/
theorem exists_reciprocal_tate_eigenvector [Module.Free ℤ_[ℓ] T] [Module.Finite ℤ_[ℓ] T]
    (g : SemilinearAut K F) (q : ℕ) (hg : ∀ c : K, SemilinearAut.baseAut g c = c ^ q)
    {r s : ℤ_[ℓ]} (hr : r ≠ 0) (hrs : r * s = (q : ℤ_[ℓ]))
    {x : T} (hx : x ≠ 0)
    (he : (q • TateModule.rep ℓ (Pic0 K F) (SemilinearAut K F) g⁻¹) x = r • x) :
    ∃ y : T, y ≠ 0 ∧ (q • TateModule.rep ℓ (Pic0 K F) (SemilinearAut K F) g⁻¹) y =
      s • y := by
  refine LinearMap.exists_reciprocal_eigenvector_of_pairings
    (C := fun _ : ℕ ↦ Kˣ) (fun n ↦ (w n).tatePair)
    (fun n ↦ (w n).tatePair_add) (fun n ↦ (w n).tatePair_smul)
    (tatePair_separating w hw hlift) _ hr ?_ hx he
  intro n u v
  rw [hrs, Nat.cast_smul_eq_nsmul]
  exact (w n).tatePair_weighted_inv u v g q hg

end AlgebraicCurve.DivisorialWeilPairingData
