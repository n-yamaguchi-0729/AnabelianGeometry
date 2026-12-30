/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.CofinalRealization
public import Nyll.NeukirchUchida.Positive.Perfection

/-! # An approximation by maps of algebraic closures from finite Galois witnesses -/

public section

namespace Nyll.NeukirchUchida.Positive

open GaloisLevel IntermediateField Filter

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]
    [IsAlgClosure K A] [IsAlgClosure L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

private theorem extend_witness {E : FiniteGaloisIntermediateField K A}
    (w : Witness φ E) :
    ∃ e : B ≃+* A, ∀ x ∈ w.target.toIntermediateField, ∀ g : Gal(A/K),
      e (φ g x) = g (e x) := by
  let F := w.target
  have : IsAlgClosure E A :=
    ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) E⟩
  have : IsAlgClosure F B :=
    ⟨IsAlgClosure.isAlgClosed L, Algebra.IsAlgebraic.tower_top (K := L) F⟩
  let e := IsAlgClosure.equivOfEquiv B A w.iso
  have he (x : F) : e x = (w.iso x : A) := IsAlgClosure.equivOfEquiv_algebraMap B A w.iso x
  refine ⟨e, fun x hx g ↦ ?_⟩
  let u : F := ⟨x, hx⟩
  let v : F := w.matched.equiv (AlgEquiv.restrictNormalHom E.toIntermediateField g) u
  have hv : (v : B) = φ g x := w.matched.equiv_apply g u
  change e (φ g x) = g (e (u : B))
  rw [← hv, he, he, w.apply g u v hv.symm]

/-- On each element the full equivariance equation holds eventually,
simultaneously for all automorphisms. None of the chosen lifts is
required to intertwine the actions outside its finite level. -/
theorem approximate (h : CofinalRealization φ) :
    ∃ f : FiniteGaloisIntermediateField K A → B ≃+* A, ∀ x : B, ∀ᶠ i in atTop,
      ∀ g : Gal(A/K), f i (φ g x) = g (f i x) := by
  classical
  choose E hE w' using h.witnessAbove
  let w := fun D ↦ Classical.choice (w' D)
  choose f hf using fun D ↦ extend_witness (w D)
  refine ⟨f, fun x ↦ ?_⟩
  obtain ⟨J, hJ⟩ := exists_open_fixedField L ({x} : Set B)
  let H := J.comap φ.toMulEquiv.toMonoidHom (map_continuous φ)
  have hx : x ∈ imageFixedField φ H :=
    fixedField_le (Subgroup.map_comap_le _ _) (hJ (Set.mem_singleton _))
  obtain ⟨D, hD⟩ := exists_level_le H
  filter_upwards [eventually_ge_atTop D] with i hi
  have hk : (E i).fixingSubgroup ≤ H.toSubgroup :=
    (fixingSubgroup_le (show D.toIntermediateField ≤ (E i).toIntermediateField
      from hi.trans (hE i))).trans hD
  exact hf i x ((w i).contains hk hx)

end Nyll.NeukirchUchida.Positive
