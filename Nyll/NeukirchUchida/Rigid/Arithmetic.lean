/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Normalizer
public import Nyll.NeukirchUchida.Rigid.Vertical
public import Nyll.NeukirchUchida.Horizontal.ArithmeticRestriction

/-!
# Detecting a horizontal valuation through its arithmetic image

When the procyclic normalizer is not contained in any prime stabilizer on
the constants, the second generator dies on constants. Its normalizer in the
original Galois group lies in a rank-one decomposition group with residue
characteristic zero.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open Nyll.NeukirchUchida.Cyclotomic Horizontal NumberField MulAction IsLocalRing
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {s t : G}
    {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]

/-- If the conjugated pro-2 element survives in an arithmetic image, then
the entire normalizer fixes a prime of the algebraic integers. -/
theorem PowerPair.arithmetic (h : PowerPair s t) (f : G →ₜ* Gal(Ω/ℚ))
    (hs : Fixes (f s) 4) (ht : Fixes (f t) 4) (hn : f t ≠ 1) :
    ∃ P : Ideal (𝓞 Ω), P.IsPrime ∧ P.under ℤ ≠ ⊥ ∧ ∀ g : G,
      g * t * g⁻¹ ∈ (Subgroup.zpowers t).topologicalClosure → f g ∈ stabilizer Gal(Ω/ℚ) P := by
  obtain ⟨U, hu, he⟩ := h.image f hs ht hn
  obtain ⟨P, hp, hn', hP⟩ := arithmetic_center U hu.1
  exact ⟨P, hp, hn', fun g hg ↦ hP (he g hg)⟩

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [CharZero K] [IsAlgClosure K A]
    [FinTrdeg ℚ K]

/-- A normalizer whose action on constants is not local determines a horizontal
rank-one valuation. No hypothesis on the residue field beyond its characteristic
is needed or asserted. -/
theorem PowerPair.horizontal (h : PowerPair s t) (f : G →ₜ* Gal(A/K))
    (hs : Fixes (f s) 4) (ht : Fixes (f t) 4) (hn : f t ≠ 1) (i : Ω →+* A) (D : Subgroup G)
    (hd : ∀ g ∈ D, g * t * g⁻¹ ∈ (Subgroup.zpowers t).topologicalClosure)
    (ha : ∀ P : Ideal (𝓞 Ω), P.IsPrime → P.under ℤ ≠ ⊥ →
      ¬∀ g ∈ D, constantsAction K i (f g) ∈ stabilizer Gal(Ω/ℚ) P) :
    ∃ U : ValuationSubring A, IsCoatom U ∧ CharZero (ResidueField U) ∧
      ∀ g ∈ D, f g ∈ U.decompositionSubgroup K := by
  obtain ⟨U, hu, he⟩ := h.image f hs ht hn
  refine ⟨U, hu, ?_, fun g hg ↦ he g (hd g hg)⟩
  by_contra hz
  obtain ⟨P, hp, hn', hP⟩ := exists_center (K := K) i U hz
  exact ha P hp hn' (fun g hg ↦ hP _ _ (fun x ↦ (constantsAction_apply K i (f g) x).symm)
    (he g (hd g hg)))

end Nyll.NeukirchUchida.Rigid
