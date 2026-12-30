/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.MovingGerms
public import Nyll.NeukirchUchida.Positive.AperiodicResidue

/-! # Detecting nonconstant residues in an ultrapower -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing
open Horizontal (GenericFamily germMap specialize specialize_mem)

variable {B k T ι : Type*} [Field B] [Field k] [Field T]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k]

/-- Eventual aperiodicity implies transcendence over the entire
ultrapower of the constants, for arbitrary residue embeddings. -/
theorem transcendental_of_aperiodic_germ {l : Ultrafilter ι} {W : ι → ValuationSubring B}
    (e : ∀ i, ResidueField (W i) →+* T) (j : ι → k →+* T)
    (hg : GenericFamily l.toFilter W) {b : B} (h : ∀ᶠ i in l, AperiodicResidue p (W i) b) :
    let _ := (Germ.familyMap l.toFilter j).toAlgebra
    Transcendental (Germ l.toFilter k)
      (germMap l W (fun i ↦ (e i).comp (residue (W i))) hg b) := by
  intro algGerm
  let y (_ : Unit) (i : ι) := specialize (W i) ((e i).comp (residue (W i))) b
  suffices hi : AlgebraicIndependent (Germ l.toFilter k)
      (fun s ↦ (Germ.ofFun (y s) : Germ l.toFilter T)) from hi.transcendental ()
  apply Germ.algebraicIndependent_of_degree l.toFilter j y ()
  intro m
  filter_upwards [h] with i hi
  obtain ⟨hb, ht⟩ := hi
  let _ := (j i).toAlgebra
  let _ : Algebra (ZMod p) T := ((j i).comp (algebraMap (ZMod p) k)).toAlgebra
  have : IsScalarTower (ZMod p) k T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have ha : AlgebraicIndependent (ZMod p) (fun s ↦ y s i) := by
    apply algebraicIndependent_unique_type_iff.mpr
    unfold y
    rw [specialize_mem _ _ hb]
    exact (ht.map_embedding (e i)).transcendental (ZMod p)
  exact fun f _ ↦ (algebraicIndependent_iff.mp (ha.extendScalars k)) f

end Nyll.NeukirchUchida.Positive
