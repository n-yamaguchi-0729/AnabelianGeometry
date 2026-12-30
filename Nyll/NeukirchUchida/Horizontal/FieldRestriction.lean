/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.DivisorCriterion
public import Nyll.NeukirchUchida.Horizontal.AlignedPlaces
public import Nyll.NeukirchUchida.Horizontal.Slices

/-! # Number field residues under finite changes of ground field -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing IntermediateField ValuationSubring

variable (K : Type*) {A : Type*} [Field K] [Field A] [Algebra K A]
    [CharZero K] [Algebra.EssFiniteType ℚ K] [Algebra.IsAlgebraic K A]

/-- Any embedding of the finitely generated base in its algebraic closure
factors through a finite extension of the original base. -/
theorem finite_image [CharZero A] (f : K →+* A) :
    ∃ E : IntermediateField K A, FiniteDimensional K E ∧ ∀ x, f x ∈ E := by
  let D := f.toRatAlgHom.fieldRange
  have hfg : Algebra.EssFiniteType ℚ D :=
    Algebra.EssFiniteType.of_surjective f.toRatAlgHom.equivFieldRange.toAlgHom
      f.toRatAlgHom.equivFieldRange.surjective
  refine ⟨adjoin K (D : Set A), ?_, fun x ↦ subset_adjoin K _ ⟨x, rfl⟩⟩
  generalize D = E at hfg ⊢
  obtain ⟨s, rfl⟩ := essFiniteType_iff.mp hfg
  rw [adjoin_adjoin_right]
  exact finiteDimensional_adjoin (fun x _ ↦ Algebra.IsIntegral.isIntegral x)

/-- The number field condition on the restriction persists under a
change of coordinates of the ambient algebraic closure. -/
theorem numberField_comap [CharZero A] (S : ValuationSubring A)
    [NumberField (ResidueField (S.comap (algebraMap K A)))] (f : K →+* A) :
    NumberField (ResidueField (S.comap f)) := by
  obtain ⟨E, hf, he⟩ := finite_image K f
  let T := S.comap (algebraMap E A)
  let V := T.comap (algebraMap K E)
  have : NumberField (ResidueField V) := by
    unfold V T
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq K E A]
    exact inferInstance
  have := (Rigid.residue_finrank T K).1
  have : CharZero (ResidueField T) := charZero_of_injective_algebraMap
    (algebraMap (ResidueField V) (ResidueField T)).injective
  have : NumberField (ResidueField T) :=
    { to_finiteDimensional := Module.Finite.trans (ResidueField V) _ }
  let g : K →+* E := f.codRestrict E he
  have := T.isLocalHom_comapHom g
  have h := numberField_of_map (ResidueField.map (T.comapHom g))
  exact h

/-- Choose one place on an algebraic extension, keeping a finite list
integral and obtaining number field residue downstairs. -/
theorem exists_integral_prolongation {s : Set A} (hs : s.Finite) :
    ∃ S : ValuationSubring A, NumberField (ResidueField (S.comap (algebraMap K A))) ∧ s ⊆ S := by
  let E := adjoin K s
  have : Finite s := hs
  have : FiniteDimensional K E := inferInstanceAs (FiniteDimensional K (adjoin K s))
  obtain ⟨_, _, _⟩ := finiteExtension_trdeg K E
  obtain ⟨V, hv, h⟩ := exists_integral_numberField _
    (hs.preimage (Subtype.val_injective (p := fun x ↦ x ∈ E)).injOn)
  obtain ⟨S, rfl⟩ := prolong (A := A) V
  let W := S.comap (algebraMap E A)
  have h₀ := numberField_of_map (ResidueField.map (W.comapHom (algebraMap K E)))
  unfold W at h₀
  rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq K E A] at h₀
  exact ⟨S, h₀, fun x hx ↦ h (show (⟨x, subset_adjoin K _ hx⟩ : E) ∈
    (Subtype.val : E → A) ⁻¹' s from hx)⟩

end Nyll.NeukirchUchida.Horizontal
