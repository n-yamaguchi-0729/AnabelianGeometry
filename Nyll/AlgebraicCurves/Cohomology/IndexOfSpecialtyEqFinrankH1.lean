/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.MemAdeleSpaceIffMemRepartitions
import Nyll.AlgebraicCurves.Cohomology.LinearEquivAdeleSpaceQuotH1

/-!
The index of specialty is the dimension of first adelic cohomology.
The adelic and repartition models are identified by their common bounded families.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Proofs.IndexOfSpecialty_eq_finrank_H1

namespace AlgebraicCurve
open _root_.AlgebraicCurve
open _root_.AlgebraicCurve

open WithZero

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem adeleSpace_eq_restrictScalars_repartitions [HasPrincipalDivisors K F] :
    adeleSpace K F = (Subalgebra.toSubmodule (repartitions K F)).restrictScalars K := by
  exact SetLike.ext fun _ => mem_adeleSpace_iff_mem_repartitions

/-- Identify the adelic space with repartitions by their common underlying bounded families. -/
noncomputable def adeleSpaceEquivRepartitions [HasPrincipalDivisors K F] :
    ↥(adeleSpace K F) ≃ₗ[K] ↥(repartitions K F) :=
  LinearEquiv.ofEq _ _ adeleSpace_eq_restrictScalars_repartitions

end AlgebraicCurve

open _root_.AlgebraicCurves.Cohomology.Proofs in
open _root_.AlgebraicCurve IndexOfSpecialty_eq_finrank_H1.AlgebraicCurve
  Mem_adeleSpace_iff_mem_repartitions.AlgebraicCurve WithZero in
theorem _root_.AlgebraicCurve.indexOfSpecialty_eq_finrank_H1 {K F : Type*} [Field K] [Field F]
    [Algebra K F] [HasPrincipalDivisors K F] (D : Divisor K F) :
    indexOfSpecialty D = Module.finrank K (H1 D) := by
  obtain ⟨e, _⟩ := exists_linearEquiv_adeleSpaceQuot_H1 D
  exact (indexOfSpecialty_eq D).trans e.finrank_eq

end AlgebraicCurves.Cohomology.Proofs.IndexOfSpecialty_eq_finrank_H1
end ProofImplementation
