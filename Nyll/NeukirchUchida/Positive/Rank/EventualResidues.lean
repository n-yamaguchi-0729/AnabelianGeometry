/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.Valuation.Subring.Residue.ResidueEmbedding
public import Nyll.NeukirchUchida.Positive.AperiodicResidue
public import Nyll.NeukirchUchida.Positive.Rank.GeometricResidues
public import Nyll.NeukirchUchida.Horizontal.GenericFamily
public import Nyll.NeukirchUchida.Horizontal.GermField
public import Nyll.NeukirchUchida.Horizontal.Powers
public import Nyll.NeukirchUchida.Positive.PrimeDimension

/-! # An isomorphism from simultaneous residue data -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing
open Horizontal (GenericFamily germMap specialize specialize_mem)

variable {ι K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    {l : Ultrafilter ι} {U : ι → ValuationSubring A} {W : ι → ValuationSubring B}

/-- Two fixed functions agreeing on a generic family are equal.
Only regularity of the reciprocal difference is needed. -/
theorem eq_of_eventual_reductions (hu : GenericFamily l.toFilter U) {x y : A}
    (h : ∀ᶠ i in l, ∃ hx : x ∈ U i, ∃ hy : y ∈ U i,
      residue (U i) ⟨x, hx⟩ = residue (U i) ⟨y, hy⟩) : x = y := by
  obtain ⟨i, ⟨hx, hy, he⟩, hz⟩ := (h.and (hu (x - y)⁻¹)).exists
  by_contra hn
  have hne := Horizontal.residue_ne_zero ((⟨x, hx⟩ : U i) - ⟨y, hy⟩) (sub_ne_zero.mpr hn) hz
  exact hne (by rw [map_sub, he, sub_self])

variable {p d : ℕ} [Fact p.Prime] [CharP B p] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]

/-- Eventual lifting of nonconstant residue functions alone gives
a single isomorphism of closures matching every specialization as
a germ. The same nonconstant anchor handles all periodic residues. -/
theorem equiv_of_eventual_residues
    (hK : Algebra.trdeg (ZMod p) K = d) (hL : Algebra.trdeg (ZMod p) L = d)
    (hu : GenericFamily l.toFilter U) (hw : GenericFamily l.toFilter W)
    (f : ∀ i, ResidueField (W i) →+* ResidueField (U i))
    (hr : ∃ b : B, ∀ᶠ i in l, AperiodicResidue p (W i) b)
    (h : ∀ b : B, (∀ᶠ i in l, AperiodicResidue p (W i) b) →
      ∃ a : A, ∀ᶠ i in l, ∃ hb : b ∈ W i, ∃ ha : a ∈ U i,
        residue (U i) ⟨a, ha⟩ = f i (residue (W i) ⟨b, hb⟩)) :
    ∃ e : B ≃+* A, ∀ b : B, ∀ᶠ i in l, ∃ hb : b ∈ W i, ∃ ha : e b ∈ U i,
      residue (U i) ⟨e b, ha⟩ = f i (residue (W i) ⟨b, hb⟩) := by
  let _ : Algebra (ZMod p) A := ((algebraMap K A).comp (algebraMap (ZMod p) K)).toAlgebra
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  choose r _ using fun i ↦ (U i).exists_residue_embedding (k := algebraicClosure (ZMod p) A)
    (integral_constant (ZMod p) (U i))
  let t (i : ι) := (r i).comp (residue (U i))
  let s (i : ι) := (r i).comp ((f i).comp (residue (W i)))
  let g := germMap l U t hu
  let j := germMap l W s hw
  have hv (b : B) (hb : ∀ᶠ i in l, AperiodicResidue p (W i) b) : j b ∈ g.fieldRange := by
    obtain ⟨a, he⟩ := h b hb
    refine ⟨a, Germ.coe_eq.mpr ?_⟩
    filter_upwards [he] with i hi
    obtain ⟨hb, ha, e⟩ := hi
    rw [specialize_mem _ _ ha, specialize_mem _ _ hb]
    exact congrArg (r i) e
  have hm (b : B) : j b ∈ g.fieldRange := by
    by_cases hb : ∀ᶠ i in l, AperiodicResidue p (W i) b
    · exact hv _ hb
    obtain ⟨c, hc⟩ := hr
    have hsum : ∀ᶠ i in l, AperiodicResidue p (W i) (c + b) := by
      filter_upwards [hc, hw b, Ultrafilter.eventually_not.mpr hb] with i hi hi' hi''
      exact hi.add_of_not hi' hi''
    simpa only [map_add, add_sub_cancel_left] using g.fieldRange.sub_mem (hv _ hsum) (hv _ hc)
  let e := g.rangeRestrictFieldEquiv.symm.toRingHom.comp (j.codRestrict g.fieldRange hm)
  have he (b : B) : g (e b) = j b := g.rangeRestrictFieldEquiv_apply_symm_apply ⟨j b, hm b⟩
  have hsur := surjective_equal_dimension (ZMod p) (ZMod p) hK hL e
  refine ⟨RingEquiv.ofBijective e ⟨e.injective, hsur⟩, fun b ↦ ?_⟩
  have ht : ∀ᶠ i in l, specialize (U i) (t i) (e b) = specialize (W i) (s i) b :=
    Germ.coe_eq.mp (he b)
  filter_upwards [ht, hw b, hu (e b)] with i hi hb ha
  rw [specialize_mem _ _ ha, specialize_mem _ _ hb] at hi
  exact ⟨hb, ha, (r i).injective hi⟩

end Nyll.NeukirchUchida.Positive
