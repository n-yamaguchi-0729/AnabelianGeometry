/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.FiniteRealization

/-! # A cofinal collection of independent finite realizations -/

@[expose] public section

namespace Nyll.NeukirchUchida.GaloisLevel

open IntermediateField Filter

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]

/-- Above every finite Galois subextension some matched pair of levels
admits an equivariant field isomorphism. No transition maps are prescribed. -/
def CofinalRealization (φ : Gal(A/K) ≃ₜ* Gal(B/L)) : Prop :=
  ∀ D : FiniteGaloisIntermediateField K A, ∃ E : FiniteGaloisIntermediateField K A, D ≤ E ∧
    ∃ (F : FiniteGaloisIntermediateField L B) (m : Matches φ E F), RealizedAt m

variable {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

/-- A global realization supplies the finite data on every level. -/
theorem cofinal_of_realization (e : B ≃+* A)
    (he : ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x))) : CofinalRealization φ := by
  intro D
  obtain ⟨F, m⟩ := exists_match φ D
  exact ⟨D, le_rfl, F, m, realizedAt_of_realization e he m⟩

/-- Choose a single witness above a prescribed finite extension. -/
theorem CofinalRealization.witnessAbove (h : CofinalRealization φ)
    (D : FiniteGaloisIntermediateField K A) :
    ∃ E : FiniteGaloisIntermediateField K A, D ≤ E ∧ Nonempty (Witness φ E) := by
  obtain ⟨E, hE, F, m, e, he⟩ := h D
  exact ⟨E, hE, ⟨⟨F, m, e, he⟩⟩⟩

/-- Choose a net of isomorphisms on each open fixed field. The equations
for restriction and translation hold eventually, since any fixed pair is
covered by one common finite witness far enough along the net. -/
theorem CofinalRealization.family (h : CofinalRealization φ) :
    ∃ f : ∀ H : OpenSubgroup Gal(A/K), FiniteGaloisIntermediateField K A →
        imageFixedField φ H ≃+* fixedField H.toSubgroup,
      ∀ (H J : OpenSubgroup Gal(A/K)) (g : Gal(A/K))
        (x : imageFixedField φ H) (y : imageFixedField φ J),
        φ g x = y → ∀ᶠ i in atTop, g (f H i x) = (f J i y : A) := by
  classical
  choose E hE w' using h.witnessAbove
  let w := fun D ↦ Classical.choice (w' D)
  choose D hD using exists_level_le (K := K) (A := A)
  have hk (H : OpenSubgroup Gal(A/K)) (i) (hi : D H ≤ i) :
      (E i).fixingSubgroup ≤ H.toSubgroup :=
    (fixingSubgroup_le (show (D H).toIntermediateField ≤ (E i).toIntermediateField
      from hi.trans (hE i))).trans (hD H)
  let f (H : OpenSubgroup Gal(A/K)) (i : FiniteGaloisIntermediateField K A) :=
    if hi : D H ≤ i then (w i).restrict (hk H i hi)
    else (w (D H)).restrict (hk H (D H) le_rfl)
  refine ⟨f, fun H J g x y hxy ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (D H), eventually_ge_atTop (D J)] with i hi hj
  dsimp only [f]
  rw [dite_eq_left hi, dite_eq_left hj]
  exact (w i).restrict_apply _ _ g x y hxy

end Nyll.NeukirchUchida.GaloisLevel
