/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.PlaceEven
public import Nyll.NeukirchUchida.Horizontal.CharacterRadical
public import Nyll.NeukirchUchida.Horizontal.Decomposition
public import Nyll.NeukirchUchida.Horizontal.InertiaCriterion
public import Nyll.NeukirchUchida.Horizontal.Prolongation
public import Nyll.NeukirchUchida.Rigid.OpenConstants

/-!
# Unramified radicals from the inertia criterion

A discrete coarsening on a finite extension restricts to a discrete
coarsening on the original field. At any prolongation of the valuation,
restriction of the decomposition group contains the image for that finite
extension. These two facts allow testing the inertia criterion at every
open level.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing IntermediateField

variable {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {K A : Type*} [Field K] [CharZero K] [Field A] [Algebra K A]
    (i : Ω →+* A) (U : OpenSubgroup Gal(A/K))

/-- Triviality on horizontal inertia at valuations with open image on
constants and a value indivisible by every integer greater than one. -/
def VanishesOnFlags (χ : U → ZMod 2) : Prop :=
  ∀ W : ValuationSubring A, CharZero (ResidueField W) →
    IsOpen ((W.decompositionSubgroup K).map (constantsAction K i) : Set Gal(Ω/ℚ)) →
    (∃ x : Kˣ, ∀ n : ℕ, 1 < n → ¬ ∃ a : Kˣ,
      x * a ^ n ∈ (W.comap (algebraMap K A)).unitGroup) →
    ∀ g ∈ W.inertiaSubgroup K, ∀ hg : g.val ∈ U, χ ⟨g.val, hg⟩ = 0

variable {i} [IsAlgClosure K A]

local notation "D" => fixedField U.toSubgroup

private theorem flag_open (W : ValuationSubring A) [CharZero (ResidueField W)]
    [CharZero (ResidueField (W.comap (algebraMap D A)))]
    [Algebra.EssFiniteType ℚ (ResidueField (W.comap (algebraMap D A)))] :
    IsOpen ((W.decompositionSubgroup K).map (constantsAction K i) : Set Gal(Ω/ℚ)) := by
  refine Subgroup.isOpen_mono ?_ (Rigid.open_image D i W)
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨g.restrictScalars K, hg, ?_⟩
  ext x
  apply i.injective
  rw [constantsAction_apply, constantsAction_apply]
  rfl

private theorem flag_even {χ : U → ZMod 2} (h : VanishesOnFlags i U χ)
    (x : Dˣ) {y : A} (hy : y ^ 2 = algebraMap D A (x : D))
    (hf : ∀ g : U, χ g = 0 ↔ g.val y = y) : FlagEven x := by
  intro V h₀ hfg hv
  obtain ⟨W, rfl⟩ := prolong (A := A) V
  obtain ⟨v, hv⟩ := hv
  have : CharZero (ResidueField W) :=
    charZero_of_injective_ringHom (ResidueField.map (W.comapHom (algebraMap D A))).injective
  have hle : W.comap (algebraMap K A) ≤ (v.restrict K).toValuationSubring := by
    rw [AlgebraicCurve.Place.restrict_toValuationSubring, IsScalarTower.algebraMap_eq K D A,
      ← ValuationSubring.comap_comap]
    exact fun _ h ↦ hv h
  apply unit_rep_of_inertia D W x hy
  intro g hg
  let t : W.decompositionSubgroup K := ⟨g.val.restrictScalars K, g.property⟩
  have ht : t ∈ W.inertiaSubgroup K := by
    rw [← residueAction_ker, MonoidHom.mem_ker, AlgEquiv.ext_iff] at hg ⊢
    exact hg
  exact (hf ⟨t.val, restrict_mem U g.val⟩).mp (h W inferInstance (flag_open U (i := i) W)
    (indivisible_of_refinement _ _ hle) t ht _)

/-- A quadratic character vanishing on horizontal inertia comes from a
radical whose square class has even value at all the chosen valuations. -/
theorem flag_radical [CharZero A] (χ : U → ZMod 2)
    (hc : Continuous χ) (ha : ∀ g t, χ (g * t) = χ g + χ t)
    (h : VanishesOnFlags i U χ) :
    ∃ x : Dˣ, FlagEven x ∧ ∃ y : A, y ≠ 0 ∧ y ^ 2 = algebraMap D A (x : D) ∧
      ∀ g : U, χ g = 0 ↔ g.val y = y := by
  obtain ⟨y, hy, hfix, he⟩ := character_radical U χ hc ha
  let a : D := ⟨y ^ 2, (mem_fixedField_iff _ _).mpr fun g hg ↦ hfix ⟨g, hg⟩⟩
  let x := Units.mk0 a (fun h ↦ pow_ne_zero 2 hy (congrArg Subtype.val h))
  exact ⟨x, flag_even U h x (y := y) rfl he, y, hy, rfl, he⟩

end Nyll.NeukirchUchida.Horizontal
