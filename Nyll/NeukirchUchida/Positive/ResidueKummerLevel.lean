/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ResidueKummerClasses
public import Nyll.NeukirchUchida.Horizontal.LevelKummer

/-! # Residue Kummer transport on finite extensions of a perfect ground field -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing KummerMap Horizontal IntermediateField Detection

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [PerfectField K] [PerfectField L]
    (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {U : ValuationSubring A} {W : ValuationSubring B}
    (H : OpenSubgroup Gal(A/K))

local notation "F" => fixedField H.toSubgroup
local notation "D" => imageFixedField φ H
local notation "V" => U.comap (algebraMap F A)
local notation "T" => W.comap (algebraMap D B)

include p in
/-- At a chosen level it suffices that decomposition and inertia correspond
inside that open subgroup. No information outside it enters the specialization. -/
theorem exists_residueKummer_atLevel
    (hD : ∀ g ∈ H, g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L)
    (hI : ∀ g ∈ H, g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L)
    (c : Coefficients φ) :
    ∃ e : ∀ n : ℕ, [NeZero n] → Classes n (ResidueField T) ≃* Classes n (ResidueField V),
      (∀ {m n : ℕ} [NeZero m] [NeZero n] (d : m ∣ n) x, reduce d (e n x) = e m (reduce d x)) ∧
      ∀ (n : ℕ) [NeZero n] (x : (T)ˣ) (y : (V)ˣ),
        Rel φ H (c.roots n) (x.val : D) (y.val : F) →
          e n (classOf n (Units.map (residue T).toMonoidHom x)) =
            classOf n (Units.map (residue V).toMonoidHom y) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have : IsAlgClosure F A := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) F⟩
  have : IsAlgClosure D B := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := L) D⟩
  have : PerfectField F := Algebra.IsAlgebraic.perfectField K
  have : PerfectField D := Algebra.IsAlgebraic.perfectField L
  have : CharP F p := charP_of_injective_ringHom (algebraMap K F).injective p
  have : CharP D p := charP_of_injective_ringHom (algebraMap L D).injective p
  have hd (g : Gal(A/F)) :
      g ∈ U.decompositionSubgroup F ↔ levelIso φ H g ∈ W.decompositionSubgroup D :=
    hD (openGroupEquiv H g).val (openGroupEquiv H g).property
  have hi (g : Gal(A/F)) :
      g ∈ U.inertiaSubgroupIn F ↔ levelIso φ H g ∈ W.inertiaSubgroupIn D := by
    have h := hI (openGroupEquiv H g).val (openGroupEquiv H g).property
    rw [mem_inertia_iff_difference, mem_inertia_iff_difference] at h ⊢
    exact h
  obtain ⟨e, he, hr⟩ := exists_residueKummer_equivalences p hd hi (c.level H)
  refine ⟨e, he, fun n _ x y h ↦ hr n x y ?_⟩
  exact rel_level_iff.mpr h

end Nyll.NeukirchUchida.Positive
