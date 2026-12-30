/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Constants
public import Nyll.NeukirchUchida.Horizontal.Decomposition

/-!
# Producing the comparison from constants and a subgroup inclusion

At places over number field residues, the entire action on geometric residues
is already determined by the action on the algebraic constants. It suffices
that the ambient isomorphism carry one decomposition group into the other.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing IntermediateField

variable {Ω K L A B : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    (U : ValuationSubring A) (W : ValuationSubring B)

private theorem constant_action [CharZero (ResidueField U)]
    (i : Ω →+* A) (g : U.decompositionSubgroup K)
    {x y : Ω} (h : g.val (i x) = i y) :
    residueAction K U g (constantReduction i U x) = constantReduction i U y := by
  change residue U (g • (⟨i x, constant_mem i U x⟩ : U)) =
    residue U ⟨i y, constant_mem i U y⟩
  exact congrArg (residue U) (Subtype.ext h)

/-- Residue extensions above a number field place are algebraic over the rationals. -/
theorem algebraic_over_rat (K : Type*) [Field K] [Algebra K A] [IsGalois K A]
    [NumberField (ResidueField (U.comap (algebraMap K A)))] [CharZero (ResidueField U)] :
    Algebra.IsAlgebraic ℚ (ResidueField U) := by
  have := normal_residueField K U
  exact Algebra.IsAlgebraic.trans ℚ (ResidueField (U.comap (algebraMap K A))) _

variable [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {i : Ω →+* A} {j : Ω →+* B} (H : OpenSubgroup Gal(A/K))

omit [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B] in
/-- At algebraic residues, agreement on the constants computes the residual action. -/
theorem Aligned.residue_commutes [CharZero (ResidueField U)] [CharZero (ResidueField W)]
    [Algebra.IsAlgebraic ℚ (ResidueField U)] [Algebra.IsAlgebraic ℚ (ResidueField W)]
    (h : Aligned φ i j) (g : U.decompositionSubgroup K) (t : W.decompositionSubgroup L)
    (ht : t.val = φ g.val) (z : ResidueField W) :
    compareConstants i j U W (residueAction L W t z) =
      residueAction K U g (compareConstants i j U W z) := by
  obtain ⟨x, rfl⟩ := (constantEquiv j W).surjective z
  obtain ⟨y, h₁, h₂⟩ := h g.val x
  rw [← ht] at h₂
  change compareConstants i j U W (residueAction L W t (constantReduction j W x)) =
    residueAction K U g (compareConstants i j U W (constantReduction j W x))
  rw [constant_action W j t h₂, compareConstants_apply, compareConstants_apply,
    constant_action U i g h₁]

omit [CharZero L] [IsAlgClosure L B] in
/-- An inclusion of decomposition groups matches a number field place to
another number field place as soon as the second residue is algebraic. -/
theorem Aligned.numberField_of_decomp
    [NumberField (ResidueField (U.comap (algebraMap K A)))]
    [CharZero (ResidueField W)] [Algebra.IsAlgebraic ℚ (ResidueField W)]
    (h : Aligned φ i j)
    (hd : ∀ g ∈ U.decompositionSubgroup K, φ g ∈ W.decompositionSubgroup L) :
    NumberField (ResidueField (W.comap (algebraMap L B))) := by
  let R := ResidueField (U.comap (algebraMap K A))
  let S := ResidueField (W.comap (algebraMap L B))
  let f := algebraMap R (ResidueField U)
  have := charZero_of_injective_algebraMap f.injective
  have := algebraic_over_rat U K
  have := normal_residueField K U
  have : IsGalois R (ResidueField U) := IsGalois.mk
  let p := (compareConstants i j U W).toRingHom.comp (algebraMap S (ResidueField W))
  have hf (x) : p x ∈ f.fieldRange := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    obtain ⟨g, rfl⟩ := residueAction_surjective K U σ
    let t : W.decompositionSubgroup L := ⟨φ g.val, hd _ g.property⟩
    change residueAction K U g (compareConstants i j U W (algebraMap S (ResidueField W) x)) =
      compareConstants i j U W (algebraMap S (ResidueField W) x)
    rw [← h.residue_commutes U W g t rfl, AlgEquiv.commutes]
  exact numberField_of_map
    (f.rangeRestrictFieldEquiv.symm.toRingHom.comp (p.codRestrict f.fieldRange hf))

local notation "D" => imageFixedField φ H
local notation "F" => fixedField H.toSubgroup
local notation "V" => U.comap (algebraMap F A)
local notation "T" => W.comap (algebraMap D B)

/-- A one-sided decomposition group inclusion and agreement on constants
give the required simultaneous comparison of power classes. Neither an
inertia comparison nor any residue-field map is assumed. -/
theorem Aligned.compatible [NumberField (ResidueField V)] [NumberField (ResidueField T)]
    (h : Aligned φ i j)
    (hD : ∀ g ∈ U.decompositionSubgroup K, g ∈ H → φ g ∈ W.decompositionSubgroup L) :
    ∃ P : PlacePair D F, P.V = T ∧ P.W = V ∧
      P.Compatible (kummerClasses φ H (compareRoots i j) (h.equivariant H)) := by
  have : CharZero (ResidueField U) :=
    charZero_of_injective_algebraMap (algebraMap (ResidueField V) (ResidueField U)).injective
  have : CharZero (ResidueField W) :=
    charZero_of_injective_algebraMap (algebraMap (ResidueField T) (ResidueField W)).injective
  have := algebraic_over_rat U F
  have := algebraic_over_rat W D
  have hex (g : U.decompositionSubgroup F) :
      ∃ t : W.decompositionSubgroup D, t.val.restrictScalars L = φ (g.val.restrictScalars K) := by
    let s := g.val.restrictScalars K
    have hs := restrict_mem H g.val
    have hfix : φ s ∈ (D).fixingSubgroup := by
      apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
      exact fun x hx ↦ (mem_fixedField_iff _ _).mp hx _ ⟨s, hs, rfl⟩
    let t := (D).fixingSubgroupEquiv ⟨φ s, hfix⟩
    exact ⟨⟨t, hD s g.property hs⟩, rfl⟩
  choose δ hδ using hex
  refine compatible_of_residueComparison φ H U W δ hδ (compareConstants i j U W).toRingHom
    ?_ _ (h.equivariant H) (compareConstants_root i j U W)
  intro g z
  exact h.residue_commutes U W ⟨g.val.restrictScalars K, g.property⟩
    ⟨(δ g).val.restrictScalars L, (δ g).property⟩ (hδ g) z

end Nyll.NeukirchUchida.Horizontal
