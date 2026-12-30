/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.DivisorModel
public import Nyll.NeukirchUchida.Horizontal.ResidueExtension
import Nyll.NeukirchUchida.Rigid.GaussDegree
import Mathlib.Algebra.Algebra.ZMod

/-! # Residue fields of a norm projection at a divisorial place -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing Module
open scoped Horizontal

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [Algebra.IsAlgebraic K A]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra.EssFiniteType (ZMod p) K]
    {U : ValuationSubring A} (k R E : Type*) [Field k] [Finite k] [Field R] [Field E]
    [Algebra k R] [Algebra.EssFiniteType k R] [Algebra R E] [FiniteDimensional R E]
    [Algebra E A] [Algebra.IsAlgebraic E A]

local notation "V" => U.comap (algebraMap E A)
local notation "W" => ValuationSubring.comap V (algebraMap R E)

include k in
/-- Both residues used in specializing a norm projection are finitely
generated. This uses the common algebraic closure and makes no choice
of an embedding of the original field into the normal model. -/
theorem IsDivisorial.norm_residues (hU : IsDivisorial (ZMod p) (U.comap (algebraMap K A))) :
    ∃ _ : Algebra (ZMod p) (ResidueField W), Algebra.EssFiniteType (ZMod p) (ResidueField W) ∧
      ∃ _ : Algebra (ZMod p) (ResidueField V), Algebra.EssFiniteType (ZMod p) (ResidueField V) ∧
        FiniteDimensional (ResidueField W) (ResidueField V) ∧
        finrank (ResidueField W) (ResidueField V) ≤ finrank R E := by
  let _ : Algebra R A := Algebra.compHom A (algebraMap R E)
  have : IsScalarTower R E A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic R A := Algebra.IsAlgebraic.trans R E A
  have : CharP A p := charP_of_injective_ringHom
    ((algebraMap K A).comp (algebraMap (ZMod p) K)).injective p
  have : CharP R p := (algebraMap R A).charP (algebraMap R A).injective p
  have : CharP k p := (algebraMap k R).charP (algebraMap k R).injective p
  let _ : Algebra (ZMod p) k := ZMod.algebra _ _
  let _ : Algebra (ZMod p) R := Algebra.compHom R (algebraMap (ZMod p) k)
  have : IsScalarTower (ZMod p) k R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.EssFiniteType (ZMod p) R := Algebra.EssFiniteType.comp (ZMod p) k R
  have hw : IsDivisorial (ZMod p) W := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact (divisorial_iff_model R).mp hU
  obtain ⟨j, hj, -⟩ := hw.2
  obtain ⟨hf, hd⟩ := Rigid.residue_finrank V R
  let _ : Algebra (ZMod p) (ResidueField V) :=
    Algebra.compHom (ResidueField V) (algebraMap (ZMod p) (ResidueField W))
  have : IsScalarTower (ZMod p) (ResidueField W) (ResidueField V) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ⟨j, hj, inferInstance, Algebra.EssFiniteType.comp _ (ResidueField W) _, hf, hd⟩

end Nyll.NeukirchUchida.Positive
