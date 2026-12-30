/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.SeparableLevels
public import Nyll.NeukirchUchida.Positive.Curve.PlacesEquiv
public import Nyll.NeukirchUchida.Positive.Curve.PlaceTest

/-! # Invariance of the valuation test under the Galois actions -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open scoped Pointwise

local notation "Places" F:max => {V : ValuationSubring F // V ≠ ⊤}

private theorem move_place {K A : Type*} [Field K] [Field A] [Algebra K A]
    (g : Gal(A/K)) (U : ValuationSubring A) (x : A) :
    (x ∈ U ↔ g x ∈ g • U) ∧
      (x - 1 ∈ U.nonunits ↔ g x - 1 ∈ (g • U).nonunits) := by
  refine ⟨ValuationSubring.smul_mem_pointwise_smul_iff.symm, ?_⟩
  have h : g x - 1 = g (x - 1) := by rw [map_sub, map_one]
  rw [U.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, h, map_eq_zero, ← map_inv₀]
  exact or_congr Iff.rfl (not_congr ValuationSubring.smul_mem_pointwise_smul_iff.symm)

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra (RatFunc k) K] [Algebra (RatFunc l) L]
    [IsScalarTower k (RatFunc k) K] [IsScalarTower l (RatFunc l) L]
    [FunctionField k K] [FunctionField l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))


local notation "S" => separableClosure K A
local notation "T" => separableClosure L B

/-- The test on two individual elements upstairs. It makes sense before
one has constructed a map between the separable closures. -/
def curveTest (x : S) (y : T) : Prop :=
  ∀ u : Places A, ((x : A) ∈ u.val ↔ (y : B) ∈ (curveEquiv k l φ u).val) ∧
    ((x : A) - 1 ∈ u.val.nonunits ↔ (y : B) - 1 ∈ (curveEquiv k l φ u).val.nonunits)

/-- The test is invariant under the given pair of actions. -/
theorem curveTest_action (s : Gal(S/K)) (x : S) (y : T) (h : curveTest k l φ x y) :
    curveTest k l φ (s x) (onSeparables φ s y) := by
  obtain ⟨g, rfl⟩ := (separableGalois K A).surjective s
  rw [onSeparables_apply]
  intro u
  let v : Places A := ⟨g⁻¹ • u.val,
    (Rigid.smul_coatom (g⁻¹) (curve_coatom (K := K) k u.property)).1⟩
  have hv : u.val = g • v.val := (smul_inv_smul g u.val).symm
  have hx := move_place g v.val (x : A)
  have hy := move_place (φ g) (curveEquiv k l φ v).val (y : B)
  rw [← hv] at hx
  rw [← curveEquiv_smul k l φ v u g hv] at hy
  rw [separableGalois_apply, separableGalois_apply]
  exact ⟨hx.1.symm.trans ((h v).1.trans hy.1), hx.2.symm.trans ((h v).2.trans hy.2)⟩

end Nyll.NeukirchUchida.Positive
