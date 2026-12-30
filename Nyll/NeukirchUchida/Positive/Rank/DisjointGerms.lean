/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.MovingGerms
public import Nyll.NeukirchUchida.Positive.Rank.CoordinateSlices
public import Nyll.AlgebraicCurves.FunctionFields.Constants.BasisExtension

/-! # Linear disjointness from the ultrapower of the constants -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing AlgebraicCurve
open Horizontal (GenericFamily germMap specialize_mem)

variable {A K T J : Type*} [Field A] [Field K] [Field T]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) A] [Algebra (ZMod p) K]
    [IsAlgClosed A] [Algebra K A] [Algebra.IsAlgebraic K A]

local notation "C" => algebraicClosure (ZMod p) A
local notation "I" => ℕ × C

/-- All linear independence over algebraic constants survives
the simultaneous specialization into the common ultrapower, even
after extending scalars to the ultrapower of those constants.
The inclusion of coefficients may vary from place to place. -/
theorem linearIndependent_moving_germs {l : Ultrafilter I} {U : I → ValuationSubring A}
    (e : ∀ i, ResidueField (U i) →+* T)
    (hl : l.toFilter ≤ (atTop : Filter ℕ).curry cofinite)
    (hg : GenericFamily ((atTop : Filter ℕ).curry cofinite) U)
    {x : Fin (d + 1) → K} {t : K}
    (hd : Algebra.trdeg (ZMod p) K = ↑(d + 2))
    (hx : IsTranscendenceBasis (ZMod p) (Fin.cons t x : Fin (d + 2) → K))
    (h : ∀ i : I, IndependentAt p (U i) (algebraMap K A ∘ x) ∧
      algebraMap K A (t - x 0 ^ i.1) - (i.2 : A) ∈ (U i).nonunits)
    {b : J → A} (hb : LinearIndependent C b) :
    let _ := (Germ.familyMap l.toFilter
      (fun i ↦ (e i).comp (constantReduction (ZMod p) (U i)))).toAlgebra
    LinearIndependent (Germ l.toFilter C)
      (germMap l U (fun i ↦ (e i).comp (residue (U i))) (hg.mono hl) ∘ b) := by
  let X := Germ l.toFilter T
  let E := Germ l.toFilter C
  let j (i : I) := (e i).comp (constantReduction (ZMod p) (U i))
  let g := germMap l U (fun i ↦ (e i).comp (residue (U i))) (hg.mono hl)
  let _ : Algebra E X := (Germ.familyMap l.toFilter j).toAlgebra
  let _ : Algebra C X := (g.comp (algebraMap C A)).toAlgebra
  let _ : Algebra C E := ((Germ.coeRingHom l.toFilter).comp (Pi.constRingHom I C)).toAlgebra
  have tower := IsScalarTower.of_algebraMap_eq (R := ↥C) (S := E) (A := X) fun c ↦ by
    refine Germ.coe_eq.mpr (Eventually.of_forall ?_)
    intro i
    exact specialize_mem (U i) ((e i).comp (residue (U i)))
      (integral_constant (ZMod p) (U i) c)
  let f : A →ₐ[C] X := { toRingHom := g, commutes' := fun _ ↦ rfl }
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed (ZMod p)
  have hi := independent_moving_germs e j hl hg h
  exact linearIndependent_of_basisExtension (E := E) f (lifted_basis (A := A) hd hx) hi hb

end Nyll.NeukirchUchida.Positive
