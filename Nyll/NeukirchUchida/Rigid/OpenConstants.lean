/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.ArithmeticRestriction
public import Nyll.NeukirchUchida.Horizontal.ResidueAction

/-!
# The arithmetic image of a horizontal decomposition group

Restriction to the constants commutes with reduction. Surjectivity of the
residue action therefore gives the full arithmetic image of the residue field.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open IsLocalRing Horizontal

variable {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (K : Type*) {A : Type*} [Field K] [CharZero K] [Field A] [Algebra K A]
    (i : Ω →+* A) (U : ValuationSubring A)

local notation "V" => U.comap (algebraMap K A)

variable [CharZero (ResidueField U)]
    [CharZero (ResidueField (U.comap (algebraMap K A)))]

/-- Reduction and restriction of the action commute on the constants. -/
theorem constantsAction_residue (g : U.decompositionSubgroup K) :
    constantsAction K i g.val =
      constantsAction (ResidueField V) (constantReduction i U) (residueAction K U g) := by
  ext x
  apply (constantReduction i U).injective
  rw [constantsAction_apply (ResidueField V)]
  exact congrArg (residue U) (Subtype.ext (constantsAction_apply K i g.val x))

variable [IsGalois K A]

/-- The projection of the decomposition group coincides with the image of the
corresponding projection for the residue Galois group. -/
theorem constantsAction_image :
    (U.decompositionSubgroup K).map (constantsAction K i) =
      (constantsAction (ResidueField V) (constantReduction i U)).range := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨residueAction K U ⟨g, hg⟩, (constantsAction_residue K i U ⟨g, hg⟩).symm⟩
  · rintro _ ⟨s, rfl⟩
    obtain ⟨g, rfl⟩ := residueAction_surjective K U s
    exact ⟨g.val, g.property, constantsAction_residue K i U g⟩

/-- A finitely generated residue field gives an open image on constants. -/
theorem open_image [Algebra.EssFiniteType ℚ (ResidueField V)] :
    IsOpen ((U.decompositionSubgroup K).map (constantsAction K i) : Set Gal(Ω/ℚ)) := by
  have := normal_residueField K U
  have : IsGalois (ResidueField V) (ResidueField U) := IsGalois.mk
  rw [constantsAction_image]
  exact constantsAction_open (ResidueField V) (constantReduction i U)

end Nyll.NeukirchUchida.Rigid
