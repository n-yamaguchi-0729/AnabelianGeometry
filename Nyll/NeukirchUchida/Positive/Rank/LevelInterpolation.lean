/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.RestrictCoatom
public import Nyll.NeukirchUchida.Positive.ResidueInterpolation

/-! # Testing finite-level embeddings by individual residue lifts -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

variable {ι A B : Type*} [Field A] [Field B]
    (U : ι → ValuationSubring A) (W : ι → ValuationSubring B)
    (hu : ∀ i, IsCoatom (U i)) (hw : ∀ i, W i ≠ ⊤)
    (ha : ∀ s : Set A, s.Finite → ∃ i, s ⊆ U i)

include hu hw ha in
/-- A field embedding with prescribed valuation behavior and
pointwise constraints exists exactly when one can interpolate each
residue profile separately subject to the same constraints. -/
theorem embedding_iff_residue_lifts (P : B → A → Prop) :
    (∃ j : B →+* A, (∀ b, P b (j b)) ∧ ∀ i (x : B), x ∈ W i ↔ j x ∈ U i) ↔
      ∃ r : ∀ i, W i →+* ResidueField (U i),
        ∀ b : B, ∃ a : A, P b a ∧ ∀ i, ∀ ha : a ∈ U i,
          ∃ hb : b ∈ W i, r i ⟨b, hb⟩ = residue (U i) ⟨a, ha⟩ := by
  constructor
  · rintro ⟨j, hj, he⟩
    let f (i : ι) : W i →+* U i := (j.comp (W i).subtype).codRestrict (U i)
      (fun x ↦ (he i x).mp x.property)
    exact ⟨fun i ↦ (residue _).comp (f i),
      fun b ↦ ⟨j b, hj b, fun i h ↦ ⟨(he i b).mpr h, rfl⟩⟩⟩
  rintro ⟨r, hr⟩
  choose f hf h using hr
  obtain ⟨j, hj⟩ := ringHom_of_residue_lifts U W r ha f h
  refine ⟨j, fun b ↦ by rw [hj]; exact hf b, ?_⟩
  intro i x
  have he : (U i).comap j = W i :=
    comap_eq_of_integral (hu i) j (hw i) (fun b hb ↦ (h b i (hj b ▸ hb)).choose)
  rw [← he, ValuationSubring.mem_comap]

end Nyll.NeukirchUchida.Positive
