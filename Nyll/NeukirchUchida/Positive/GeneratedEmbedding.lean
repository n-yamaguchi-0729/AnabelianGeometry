/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.Field.Subfield.Basic

/-! # A field embedding from matching relations on generators -/

public section

namespace Nyll.NeukirchUchida.Positive

variable {A B κ : Type*} [Field A] [Field B]

/-- Testing vanishing on the subring of simultaneous evaluations
detects all relations between two tuples of field elements. If the
first tuple generates its field, the correspondence extends to an
embedding by taking fractions. -/
theorem embedding_of_relations (x : κ → B) (y : κ → A)
    (hgen : Subfield.closure (Set.range x) = ⊤)
    (h : ∀ z ∈ Subring.closure (Set.range fun i ↦ (x i, y i)), z.1 = 0 ↔ z.2 = 0) :
    ∃ e : B →+* A, ∀ i, e (x i) = y i := by
  let R := Subring.closure (Set.range fun i ↦ (x i, y i))
  let p := (RingHom.fst B A).comp R.subtype
  let q := (RingHom.snd B A).comp R.subtype
  have hrel (u v : R) : p u = p v ↔ q u = q v := by
    have h₀ : p (u - v) = 0 ↔ q (u - v) = 0 := h _ (u - v).property
    rwa [map_sub, map_sub, sub_eq_zero, sub_eq_zero] at h₀
  have hp : Function.Injective p := fun u v huv ↦ Subtype.ext (Prod.ext huv ((hrel u v).mp huv))
  have hq : Function.Injective q := fun u v huv ↦ hp ((hrel u v).mpr huv)
  let z : κ → R := fun i ↦ ⟨(x i, y i), Subring.subset_closure ⟨i, rfl⟩⟩
  have hle : Subring.closure (Set.range x) ≤ p.range := by
    apply Subring.closure_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨z i, rfl⟩
  let _ : Algebra R B := p.toAlgebra
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).mpr hp
  have : IsFractionRing R B := by
    apply IsFractionRing.of_field
    intro b
    have hb : b ∈ Subfield.closure (Set.range x) := by rw [hgen]; trivial
    obtain ⟨a, ha, c, hc, e⟩ := Subfield.mem_closure_iff.mp hb
    obtain ⟨u, hu⟩ := hle ha
    obtain ⟨v, hv⟩ := hle hc
    refine ⟨u, v, ?_⟩
    change b = p u / p v
    rw [hu, hv, e]
  exact ⟨IsFractionRing.lift hq, fun i ↦ IsFractionRing.lift_algebraMap (K := B) hq (z i)⟩

end Nyll.NeukirchUchida.Positive
