/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.CoordinateReduction
public import Nyll.NeukirchUchida.Horizontal.Limit

/-! # Unit values at conjugate coordinates -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing Filter IntermediateField KummerMap
open scoped Matched

variable {K L A B Ω : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L] [CharZero A]
    [IsAlgClosure K A] [IsAlgClosure L B] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {i : Ω →+* A} {j : Ω →+* B} {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    (H : OpenSubgroup Gal(A/K))

local notation "F" => fixedField H.toSubgroup
local notation "D" => imageFixedField φ H

section

variable {M N C : Type*} [Field M] [Field N] [Field C]

private theorem push_value {p : ∀ n : ℕ, n ≠ 0 → Classes n M}
    (σ : M →+* N) (V : ValuationSubring N) {T : ValuationSubring M}
    (ht : T = V.comap σ) (f : ResidueField T →+* C) (e : ResidueField V →+* C)
    (h : ∀ (a : T) (b : V), σ a = b → e (residue V b) = f (residue T a))
    {z : ResidueField T} (hz : UnitValue p (RingHom.id M) T z) :
    ∃ w : ResidueField V, UnitValue p σ V w ∧ e w = f z := by
  subst T
  obtain ⟨a, rfl⟩ := residue_surjective z
  exact ⟨_, UnitValue.map σ V hz, h a (V.comapHom σ a) rfl⟩

end

omit [CharZero A] in
private theorem Aligned.reduced_value (h : Aligned φ i j) (Q : Matched φ) (x : Dˣ)
    (hx : x ∈ (Q.W.comap (algebraMap D B)).unitGroup) :
    ∃ z, UnitValue (fun n hn ↦ kummerClasses φ H (compareRoots i j) (h.equivariant H) n hn x)
        (RingHom.id F) (Q.U.comap (algebraMap F A)) z ∧
      subfieldValue i Q.U F z = specialize Q.W (constantValue j Q.W) (algebraMap D B x) := by
  let T := Q.W.comap (algebraMap D B)
  obtain ⟨τ, ht, hu⟩ := h.matched_unit_values Q H
  let a : T := ⟨x, (unit_at_iff.mp hx).1⟩
  have ha : IsUnit a := (T.valuation_eq_one_iff a).mpr ((T.mem_unitGroup_iff x).mp hx)
  refine ⟨_, hu x a rfl ha, ?_⟩
  rw [specialize_mem _ _ (show algebraMap D B x ∈ Q.W from a.property)]
  change (constantEquiv i Q.U).symm (algebraMap _ (ResidueField Q.U) (τ (residue T a))) = _
  rw [← ht]
  exact (constantEquiv i Q.U).symm_apply_apply _

/-- Each conjugate value is a unit evaluation over the common finite
field. Its image in the constants includes the action of the chosen
coordinate change. -/
theorem Aligned.coordinate_value (h : Aligned φ i j) (P Q : Matched φ)
    {E : Type*} [Field E] [Algebra E A] (σ : F →+* E) (g : Gal(A/ℚ))
    (he : ∀ x, algebraMap E A (σ x) = g (algebraMap F A x))
    (hq : Q.U = P.U.comap g.toRingEquiv.toRingHom)
    (x : Dˣ) (hx : x ∈ (Q.W.comap (algebraMap D B)).unitGroup) :
    ∃ z, UnitValue (fun n hn ↦ kummerClasses φ H (compareRoots i j) (h.equivariant H) n hn x)
        σ (P.U.comap (algebraMap E A)) z ∧
      subfieldValue i P.U E z = constantsAction ℚ i g
        (specialize Q.W (constantValue j Q.W) (algebraMap D B x)) := by
  obtain ⟨z, hz, hv⟩ := h.reduced_value H Q x hx
  rw [← hv]
  have ht : Q.U.comap (algebraMap F A) = (P.U.comap (algebraMap E A)).comap σ := by
    rw [hq, ValuationSubring.comap_comap, ValuationSubring.comap_comap]
    exact congrArg P.U.comap (RingHom.ext fun a ↦ (he a).symm)
  refine push_value σ _ ht ((constantsAction ℚ i g).toRingEquiv.toRingHom.comp
    (subfieldValue i Q.U F)) (subfieldValue i P.U E) ?_ hz
  intro a b hab
  exact constantValue_conjugate i P.U g Q.U hq (Q.U.comapHom (algebraMap F A) a)
    (P.U.comapHom (algebraMap E A) b) ((he a).symm.trans (congrArg (algebraMap E A) hab))

end Nyll.NeukirchUchida.Horizontal
