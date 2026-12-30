/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Upper
public import Nyll.NeukirchUchida.MatchedExtensions

/-! # Upper numbering after passage to subgroups at a finite level -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration
open GaloisLevel IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {D : FiniteGaloisIntermediateField K A} {C : FiniteGaloisIntermediateField L B}

/-- An upper numbering test with an arbitrary ambient Galois extension.
This form also applies to a separable closure originally chosen over a
smaller ground field. -/
def UpperAt (m : Matches φ D C) : Prop :=
  ∀ t : ℝ, (localUpperRamificationGroup K D t).map m.equiv.toMonoidHom =
    localUpperRamificationGroup L C t

/-- Lower membership can instead be checked directly on the restrictions
of ambient automorphisms. -/
theorem upperAt_iff_lower (m : Matches φ D C) :
    UpperAt m ↔ ∀ (s : ℝ) (g : Gal(A/K)),
      g.restrictNormal D ∈ localLowerRamificationGroup K D s ↔
        (φ g).restrictNormal C ∈ localLowerRamificationGroup L C s := by
  rw [UpperAt, upper_iff_lower]
  constructor
  · intro h s g
    rw [← h, Subgroup.mem_map_equiv]
    change _ ↔ m.equiv.symm (AlgEquiv.restrictNormalHom C (φ g)) ∈ _
    rw [← m.equiv_restrict, m.equiv.symm_apply_apply]
    rfl
  intro h s
  ext a
  obtain ⟨g, rfl⟩ := (AlgEquiv.restrictNormalHom_surjective (F := L) (K₁ := C) B) a
  obtain ⟨g, rfl⟩ := φ.surjective g
  rw [Subgroup.mem_map_equiv, ← m.equiv_restrict, m.equiv.symm_apply_apply]
  rw [m.equiv_restrict]
  exact h s g

variable {E : IntermediateField K A} {F : IntermediateField L B}
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (ψ : Gal(A/E) ≃ₜ* Gal(B/F))
    (hψ : ∀ (g : Gal(A/E)) (x : B), ψ g x = φ (g.restrictScalars K) x)

omit [IsGalois K A] in
private theorem lower_over (hE : E ≤ D.toIntermediateField)
    (s : ℝ) (g : Gal(A/E)) :
    g.restrictNormal (over hE) ∈ localLowerRamificationGroup E (over hE) s ↔
      (g.restrictScalars K).restrictNormal D ∈ localLowerRamificationGroup K D s := by
  apply lower_iff (K := E) (L := K) (E := over hE) (F := D) (RingEquiv.refl D)
  intro x
  apply Subtype.ext
  exact ((g.restrictScalars K).restrictNormal_commutes D x).trans
    (g.restrictNormal_commutes (over hE) x).symm

include hψ in
/-- The upper numbering is inherited by a subgroup. Pass to lower
numbering first, where the membership test is independent of the base. -/
theorem UpperAt.over {m : Matches φ D C} (h : UpperAt m)
    (hE : E ≤ D.toIntermediateField) (hF : F ≤ C.toIntermediateField) :
    UpperAt (m.over ψ hψ hE hF) := by
  rw [upperAt_iff_lower]
  intro s g
  have he : (ψ g).restrictScalars L = φ (g.restrictScalars K) :=
    AlgEquiv.ext (hψ g)
  rw [lower_over hE, lower_over hF, he]
  exact (upperAt_iff_lower m).mp h s (g.restrictScalars K)

end Nyll.NeukirchUchida.Local
