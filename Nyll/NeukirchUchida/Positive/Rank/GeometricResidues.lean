/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.ResidueGroups
public import Nyll.NeukirchUchida.Positive.ConstantExtension
public import Nyll.NeukirchUchida.Positive.Curve.GeometricTorsion
public import Nyll.NeukirchUchida.Positive.Rank.RankBound

/-! # Geometric constants commute with reduction up to perfection -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing IntermediateField
open scoped Horizontal
open Horizontal (residueAction)

section Fields

variable {R Ω : Type*} [Field R] [Field Ω] [Algebra R Ω] [IsAlgClosure R Ω]
    (k : Type*) [Field k] [Algebra k Ω]

private theorem fixed_in_extension (M : Type*) [Field M] [Algebra R M] [Algebra M Ω]
    [IsScalarTower R M Ω] {x : Ω} (h : ∀ g : Gal(Ω/M), g x = x) :
    x ∈ perfectClosure M Ω := by
  have : IsAlgClosure M Ω :=
    ⟨IsAlgClosure.isAlgClosed R, Algebra.IsAlgebraic.tower_top (K := R) M⟩
  exact (mem_perfection_iff_fixed x).mpr h

local notation "C" => algebraicClosure k Ω
local notation "E" => adjoin C (Set.range (algebraMap R Ω))

/-- The perfected compositum consists of elements fixed by all
automorphisms over the base and the algebraic constants. -/
theorem mem_geometric_perfection {x : Ω}
    (h : ∀ g : Gal(Ω/R), (∀ y : C, g y = y) → g x = x) :
    x ∈ perfectClosure E Ω := by
  let i : R →+* E := (algebraMap R Ω).codRestrict E
    (fun a ↦ subset_adjoin C _ ⟨a, rfl⟩)
  let _ := i.toAlgebra
  have : IsScalarTower R E Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  apply fixed_in_extension (R := R) E
  intro g
  refine h (g.restrictScalars R) (fun y ↦ ?_)
  exact g.commutes (algebraMap C E y)

end Fields

variable {L B : Type*} [Field L] [Field B] [Algebra L B]
    (l : Type*) [Field l] [Finite l] [Algebra l B] (W : ValuationSubring B)

local notation "D" => constantExtension l L B
local notation "V" => W.comap (algebraMap L B)
local notation "T" => W.comap (algebraMap D B)
local notation "Ω" => ResidueField W
local notation "rL" => ResidueField V

/-- All elements of a field algebraic over a finite field are integral
at every valuation. -/
theorem integral_constant (x : algebraicClosure l B) : (x : B) ∈ W := by
  have := trivial_on_finite l W
  by_contra h
  have hn : (x : B) ≠ 0 := fun e ↦ h (e.symm ▸ W.zero_mem)
  exact Valuation.transcendental_of_ne_one l _ hn
    (fun he ↦ h ((W.valuation_le_one_iff _).mp he.le)) (mem_algebraicClosure_iff.mp x.property)

/-- The reduction embedding on the entire algebraic constant field. -/
@[expose] noncomputable def constantReduction : algebraicClosure l B →+* Ω :=
  (residue W).comp ((algebraMap (algebraicClosure l B) B).codRestrict W
    (fun x ↦ integral_constant l W x))

variable (k : Type*) [Field k] [Algebra k (ResidueField W)]

local notation "C" => algebraicClosure k Ω

/-- An embedding of the algebraic constants lands in the relative
constant field for every choice of coefficient field in the target. -/
theorem map_constant_mem {A Θ : Type*} [Field A] [Field Θ] [Algebra l A]
    (F : Type*) [Field F] [Algebra F Θ] (i : algebraicClosure l A →+* Θ)
    (a : algebraicClosure l A) : i a ∈ algebraicClosure F Θ := by
  have ha : a ∈ separableClosure l (algebraicClosure l A) := mem_separableClosure_iff.mpr
    (PerfectField.separable_of_irreducible
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral a)))
  rcases (mem_constants_iff l a).mp ha with rfl | ⟨n, hn, he⟩
  · rw [map_zero]
    exact (algebraicClosure F Θ).zero_mem
  exact mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hn
    (by rw [← map_pow, he, map_one]; exact isAlgebraic_one))

private theorem fixes_constant_extension (s : W.decompositionSubgroup L)
    (hs : ∀ y : C, residueAction L W s y = y) :
    s.val ∈ (D).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  change x ∈ adjoin L (algebraicClosure l B : Set B) at hx
  induction hx using adjoin_induction with
  | mem x hx =>
    have hx' : IsAlgebraic l (s.val x) := by
      have h : x ∈ separableClosure l B := mem_separableClosure_iff.mpr
        (PerfectField.separable_of_irreducible
          (minpoly.irreducible (mem_algebraicClosure_iff.mp hx).isIntegral))
      rcases (mem_constants_iff l x).mp h with rfl | ⟨n, hn, he⟩
      · rw [map_zero]
        exact isAlgebraic_zero
      exact IsAlgebraic.of_pow hn (by rw [← map_pow, he, map_one]; exact isAlgebraic_one)
    let a : algebraicClosure l B := ⟨x, hx⟩
    let b : algebraicClosure l B := ⟨s.val x, mem_algebraicClosure_iff.mpr hx'⟩
    have he : constantReduction l W b = constantReduction l W a :=
      hs ⟨_, map_constant_mem l k (constantReduction l W) a⟩
    exact congrArg Subtype.val ((constantReduction l W).injective he)
  | algebraMap a => exact s.val.commutes a
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]

variable [IsAlgClosure L B]

local notation "E" => adjoin C (Set.range (algebraMap rL Ω))

/-- Every element of the perfected residue of the geometric field
lies in the perfection of the compositum of the original residue with
the algebraic closure of the relative constants. -/
theorem geometric_residue_mem (p : ℕ) [Fact p.Prime] [CharP L p]
    {x : Ω} (hx : x ∈ perfectClosure (ResidueField T) Ω) :
    x ∈ perfectClosure E Ω := by
  have := (residue_perfection_galois L W p).1
  apply mem_geometric_perfection (R := rL) k
  intro g hg
  obtain ⟨s, rfl⟩ := absolute_residue_surjective L B W p g
  have hs := fixes_constant_extension l W k s hg
  let f : Gal(Ω/ResidueField T) := AlgEquiv.ofCommutes
    (e := (residueAction L W s).toRingEquiv) (by
      intro a
      obtain ⟨b, rfl⟩ := residue_surjective a
      rw [Horizontal.residue_algebraMap]
      change residue W (s • W.comapHom (algebraMap D B) b) = _
      exact congrArg (residue W)
        (Subtype.ext ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hs _ (b : D).property)))
  exact fixes_perfection f ⟨x, hx⟩

end Nyll.NeukirchUchida.Positive
