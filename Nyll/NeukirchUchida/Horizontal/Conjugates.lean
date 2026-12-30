/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.ResidueActionContinuity
public import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening
public import Nyll.ValuedFieldTheory.Valuation.Subring.Arithmetic.MemSubMemNonunits

/-!
# Residues via elements integral at every conjugate

For an arbitrary valuation on an infinite Galois extension, the ring of
elements integral at all conjugates of the valuation has the same residue
field at the selected place. Denominators are cleared on finite Galois
subextensions. There is no rank or residue characteristic assumption.
-/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing IntermediateField

variable (K : Type*) {A : Type*} [Field K] [Field A] [Algebra K A] (U : ValuationSubring A)

local notation "V" => U.comap (algebraMap K A)

/-- The intersection of the conjugates of a valuation ring. -/
def integralConjugates : Subring A where
  carrier := {x | ∀ g : Gal(A/K), g x ∈ U}
  zero_mem' g := by rw [map_zero]; exact U.zero_mem
  one_mem' g := by rw [map_one]; exact U.one_mem
  add_mem' ha hb g := by rw [map_add]; exact U.add_mem _ _ (ha g) (hb g)
  mul_mem' ha hb g := by rw [map_mul]; exact U.mul_mem _ _ (ha g) (hb g)
  neg_mem' ha g := by rw [map_neg]; exact U.neg_mem _ (ha g)

local notation "R" => integralConjugates K U

/-- Inclusion at the selected place. -/
def atPlace : R →+* U := Subring.inclusion (show R ≤ U.toSubring from fun _ hx ↦ hx 1)

/-- Reduction at the selected place. -/
def reduceConjugates : R →+* ResidueField U := (residue U).comp (atPlace K U)

local notation "r" => reduceConjugates K U

instance : Algebra V R := by
  let f := (algebraMap K A).comp (V).subtype
  exact (f.codRestrict R (fun x g ↦ by
    change g (algebraMap K A (x : K)) ∈ U
    rw [g.commutes]
    exact x.property)).toAlgebra

instance : MulSemiringAction Gal(A/K) R where
  smul g x := ⟨g x, fun t ↦ x.property (t * g)⟩
  smul_one g := Subtype.ext (map_one g)
  smul_zero g := Subtype.ext (map_zero g)
  smul_mul g x y := Subtype.ext (map_mul g (x : A) (y : A))
  smul_add g x y := Subtype.ext (map_add g (x : A) (y : A))
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : SMulCommClass Gal(A/K) V R where
  smul_comm g a x := by
    apply Subtype.ext
    change g (algebraMap K A (a : K) * (x : A)) = algebraMap K A (a : K) * g (x : A)
    rw [map_mul, g.commutes]

instance : (RingHom.ker r).LiesOver (maximalIdeal V) := by
  constructor
  apply Ideal.ext
  intro a
  rw [← residue_eq_zero_iff]
  change residue V a = 0 ↔ ResidueField.map (U.comapHom (algebraMap K A)) (residue V a) = 0
  exact (map_eq_zero _).symm

variable [IsGalois K A]

instance : Algebra.IsInvariant V R Gal(A/K) where
  isInvariant x hx := by
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (x : A)).mpr
      (fun g ↦ congrArg Subtype.val (hx g))
    exact ⟨⟨y, show algebraMap K A y ∈ U from hy.symm ▸ (atPlace K U x).property⟩, Subtype.ext hy⟩

instance [TopologicalSpace R] [DiscreteTopology R] : ContinuousSMul Gal(A/K) R := by
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro x
  let E := IntermediateField.adjoin K {(x : A)}
  have : FiniteDimensional K E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  refine Subgroup.isOpen_mono ?_ E.fixingSubgroup_isOpen
  intro g hg
  exact Subtype.ext ((mem_fixingSubgroup_iff E g).mp hg (x : A)
    (subset_adjoin K _ (Set.mem_singleton _)))

instance : Algebra.IsIntegral V R := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  exact Algebra.IsInvariant.isIntegral_of_profinite (G := Gal(A/K))

instance : (RingHom.ker r).IsMaximal := by
  have := RingHom.ker_isPrime r
  exact Ideal.IsMaximal.of_liesOver_isMaximal _ (maximalIdeal V)

/-- The selected valuation is a localization of the intersection of its
conjugates. A denominator need only clear the finitely many conjugates
on a Galois subextension containing the input. -/
theorem clear_conjugates (a : U) :
    ∃ b d : R, r d ≠ 0 ∧ atPlace K U b = atPlace K U d * a := by
  let E := FiniteGaloisIntermediateField.adjoin K {(a : A)}
  let x : E := ⟨a, FiniteGaloisIntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩
  let i := algebraMap E A
  let W (g : Gal(E/K)) := U.comap (i.comp g.toRingEquiv.toRingHom)
  obtain ⟨t, ht, htx, hu⟩ := ValuationSubring.exists_mul_mem_forall W x
  have mem (z : E) (hz : ∀ g, z ∈ W g) : i z ∈ R := by
    intro g
    rw [← g.restrictNormal_commutes E]
    exact hz (g.restrictNormal E)
  refine ⟨⟨i (t * x), mem _ htx⟩, ⟨i t, mem _ ht⟩, ?_, Subtype.ext (map_mul i t x)⟩
  apply (residue_ne_zero_iff_isUnit _).mpr
  apply (U.valuation_eq_one_iff _).mpr
  exact (U.valuation_comap_isEquiv (i.comp (1 : Gal(E/K)).toRingEquiv.toRingHom)).eq_one_iff_eq_one
    |>.mpr (hu 1 a.property)

attribute [local instance] Ideal.Quotient.field

/-- Computing the residue field on the conjugation-stable subring. -/
def residueQuotientEquiv : (R ⧸ RingHom.ker r) ≃+* ResidueField U := by
  refine RingEquiv.ofBijective (r).kerLift ⟨(r).kerLift_injective, ?_⟩
  intro y
  obtain ⟨a, rfl⟩ := residue_surjective y
  obtain ⟨b, d, hd, hb⟩ := clear_conjugates K U a
  refine ⟨Ideal.Quotient.mk _ b / Ideal.Quotient.mk _ d, ?_⟩
  rw [map_div₀, RingHom.kerLift_mk, RingHom.kerLift_mk, div_eq_iff hd, mul_comm]
  exact (congrArg (residue U) hb).trans (map_mul _ _ _)

end Nyll.NeukirchUchida.Horizontal
