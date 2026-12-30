/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Nyll.NeukirchUchida.Horizontal.Refinement
public import Nyll.NeukirchUchida.Horizontal.ResidueKummer
public import Nyll.NeukirchUchida.KummerMap.Transport

/-!
# Algebraic constants at horizontal places

When the residue extension is algebraic over the rationals the algebraic
constants fill the whole extended residue field. Thus a single comparison
on constants can simultaneously supply the coefficient maps and the
residue maps at all such places.
-/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing KummerMap

variable {Ω A B : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] [Field A] [Field B]
    (i : Ω →+* A) (j : Ω →+* B) (U : ValuationSubring A) (W : ValuationSubring B)
    [CharZero (ResidueField U)] [CharZero (ResidueField W)]


omit [IsAlgClosure ℚ Ω] in
/-- Algebraic constants are integral at every horizontal place. -/
theorem algebraic_mem [Algebra.IsAlgebraic ℚ Ω] (x : Ω) : i x ∈ U := by
  have : CharZero A := charZero_of_injective_ringHom i.injective
  have := isTrivialOn_rat U
  by_cases hx : i x = 0
  · exact hx ▸ U.zero_mem
  apply (U.valuation_le_one_iff _).mp
  by_contra! h
  exact Valuation.transcendental_of_ne_one ℚ _ hx h.ne'
    ((isAlgebraic_algHom_iff i.toRatAlgHom i.injective).mpr
      (Algebra.IsAlgebraic.isAlgebraic x))

/-- Reduction is defined on the entire chosen algebraic closure of the rationals. -/
theorem constant_mem (x : Ω) : i x ∈ U := algebraic_mem i U x

/-- The value of an algebraic constant in the residue field. -/
def constantReduction : Ω →+* ResidueField U :=
  (residue U).comp (i.codRestrict U (constant_mem i U))

variable [Algebra.IsAlgebraic ℚ (ResidueField U)] [Algebra.IsAlgebraic ℚ (ResidueField W)]

/-- At a place with algebraic residue, reduction identifies the algebraic
closure of the rationals with the entire residue field. -/
def constantEquiv : Ω ≃+* ResidueField U := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  let f := constantReduction i U
  let : Algebra Ω (ResidueField U) := f.toAlgebra
  have : Algebra.IsIntegral Ω (ResidueField U) :=
    ⟨fun x ↦ (Algebra.IsIntegral.isIntegral (R := ℚ) x).tower_top⟩
  exact RingEquiv.ofBijective f IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- Compare two residue fields using their common algebraic constants. -/
def compareConstants : ResidueField W ≃+* ResidueField U :=
  (constantEquiv j W).symm.trans (constantEquiv i U)

theorem compareConstants_apply (x : Ω) :
    compareConstants i j U W (constantReduction j W x) = constantReduction i U x :=
  congrArg (constantEquiv i U) ((constantEquiv j W).symm_apply_apply x)

/-- All roots of unity come from the algebraic constants. -/
def constantRoots (n : ℕ) [NeZero n] : rootsOfUnity n Ω ≃* rootsOfUnity n A := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  refine rootsOfUnityEquivOfPrimitiveRoots i.injective ?_
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω n
  exact ⟨ζ, (mem_primitiveRoots (NeZero.pos n)).mpr hζ⟩

/-- Identifying roots through algebraic constants is independent of the
finite level and of the choice of valuation. -/
def compareRoots (n : ℕ) [NeZero n] : rootsOfUnity n B ≃* rootsOfUnity n A :=
  (constantRoots j n).symm.trans (constantRoots i n)

theorem compareConstants_root (n : ℕ) [NeZero n] (ζ : rootsOfUnity n B) :
    compareConstants i j U W (residue W (integralRoot W ζ)) =
      residue U (integralRoot U (compareRoots i j n ζ)) := by
  obtain ⟨x, rfl⟩ := (constantRoots j n).surjective ζ
  rw [compareRoots, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  exact compareConstants_apply i j U W x.val.val

variable {K L : Type*} [Field K] [Field L] [Algebra K A] [Algebra L B]

/-- The two arithmetic actions agree on the chosen copies of the algebraic
closure of the rationals. -/
def Aligned (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (i : Ω →+* A) (j : Ω →+* B) : Prop :=
  ∀ (g : Gal(A/K)) (x : Ω), ∃ y : Ω, g (i x) = i y ∧ φ g (j x) = j y

variable {i j} {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

/-- Agreement on constants supplies equivariant maps on all roots of unity. -/
theorem Aligned.equivariant (h : Aligned φ i j) (H : OpenSubgroup Gal(A/K))
    (n : ℕ) [NeZero n] : Equivariant φ H (compareRoots i j n) := by
  intro g _ ζ
  obtain ⟨x, rfl⟩ := (constantRoots j n).surjective ζ
  obtain ⟨y, hy, hy'⟩ := h g x.val.val
  let t := (constantRoots j n).symm (restrictRootsOfUnity (φ g) n (constantRoots j n x))
  have ht : t.val.val = y := by
    apply j.injective
    exact (congrArg (fun a : rootsOfUnity n B ↦ a.val.val)
      ((constantRoots j n).apply_symm_apply _)).trans hy'
  apply rootsOfUnity.coe_injective
  rw [compareRoots, MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  change i t.val.val = g (i x.val.val)
  rw [ht, hy]

end Nyll.NeukirchUchida.Horizontal
