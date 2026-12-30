/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import Nyll.NeukirchUchida.FixedField
public import Nyll.NeukirchUchida.Horizontal.ResidueQuotient
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Simultaneous good reduction through the Galois tower

The same family of extended valuations can be used at all finite levels.
Openness of reduction controls the residue degree, and only finitely many
coefficients of the minimal polynomial need to be tested for integrality.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing IntermediateField Polynomial

variable (K : Type*) {A : Type*} [Field K] [Field A] [Algebra K A] (U : ValuationSubring A)

local notation "V" => U.comap (algebraMap K A)

/-- In the Krull topology, reduction is an open quotient map. -/
theorem residueAction_open [IsGalois K A] :
    IsOpenQuotientMap (residueAction K U) := by
  have := compact_decomposition K U
  have := normal_residueField K U
  have : T2Space Gal(ResidueField U / ResidueField V) := krullTopology_t2
  exact MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (Topology.IsQuotientMap.of_surjective_continuous (residueAction_surjective K U)
      (residueAction_continuous K U))

/-- A number field residue at the base gives number field residues at
every finite level of the extension. -/
theorem numberField_at_level [IsGalois K A] [NumberField (ResidueField V)]
    (H : OpenSubgroup Gal(A/K)) :
    NumberField (ResidueField (U.comap (algebraMap (fixedField H.toSubgroup) A))) := by
  let F := fixedField H.toSubgroup
  let W := U.comap (algebraMap F A)
  let J := H.toSubgroup.comap (U.decompositionSubgroup K).subtype
  let C := J.map (residueAction K U)
  have hC : IsOpen (C : Set Gal(ResidueField U / ResidueField V)) :=
    (residueAction_open K U).isOpenMap _ (H.isOpen.preimage continuous_subtypeVal)
  have := normal_residueField K U
  have : IsGalois (ResidueField V) (ResidueField U) := IsGalois.mk
  have := finiteDimensional_fixedField_of_isOpen C hC
  have : NumberField (fixedField C) :=
    { to_finiteDimensional := Module.Finite.trans (ResidueField V) (fixedField C) }
  let f := algebraMap (ResidueField W) (ResidueField U)
  have hf (x) : f x ∈ fixedField C := by
    obtain ⟨a, rfl⟩ := residue_surjective x
    rw [mem_fixedField_iff]
    rintro _ ⟨g, hg, rfl⟩
    change residue U (g • U.comapHom _ a) = residue U (U.comapHom _ a)
    exact congrArg (residue U) (Subtype.ext
      ((mem_fixedField_iff _ _).mp (a : F).property g.val hg))
  let e := f.codRestrict (fixedField C) hf
  have := charZero_of_injective_algebraMap
    (algebraMap (ResidueField V) (ResidueField U)).injective
  have : CharZero (ResidueField W) := ⟨fun _ _ h ↦ Nat.cast_injective (R := ResidueField U)
    (by rw [← map_natCast f, ← map_natCast f, h])⟩
  exact { to_finiteDimensional :=
    FiniteDimensional.of_injective e.toRatAlgHom.toLinearMap e.injective }

/-- Integrality on the base eventually implies integrality of each algebraic
element in the whole extension, for any choice of prolongations. -/
theorem eventually_integral_algebraic [Algebra.IsAlgebraic K A]
    {ι : Type*} {F : Filter ι} {v : ι → ValuationSubring A}
    (h : ∀ x : K, ∀ᶠ i in F, algebraMap K A x ∈ v i) (y : A) :
    ∀ᶠ i in F, y ∈ v i := by
  let p := (minpoly K y).map (algebraMap K A)
  have hp : p.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral y)).map _
  have hy : p.eval y = 0 := (eval_map_algebraMap _ _).trans (minpoly.aeval K y)
  filter_upwards [(eventually_all_finite (Finsupp.finite_range (minpoly K y).coeff)).mpr
    (fun c _ ↦ h c)] with i hi
  have hl : p ∈ lifts (algebraMap (v i) A) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    unfold p
    rw [coeff_map]
    exact ⟨⟨_, hi _ (Set.mem_range_self n)⟩, rfl⟩
  obtain ⟨q, hq, _, hqm⟩ := lifts_and_degree_eq_and_monic hl hp
  have hq' : aeval y q = 0 := by rw [← eval_map_algebraMap, hq, hy]
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (show IsIntegral (v i) y from ⟨q, hqm, hq'⟩)
  exact hx ▸ (show algebraMap (v i) A x ∈ v i from x.property)

end Nyll.NeukirchUchida.Horizontal
