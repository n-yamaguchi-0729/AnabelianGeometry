/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Cohomology.MemAdeleSpaceIffMemRepartitions
import Nyll.AlgebraicCurves.Cohomology.LinearEquivAdeleSpaceQuotH1

/-!
Finite adelic first cohomology from a two-chart Cech system reaching the genus.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Proofs.Finite_H1_of_genusReached

open AlgebraicCurve in
theorem _root_.AlgebraicCurve.finite_H1_of_genusReached {K F : Type*} [Field K] [Field F] [Algebra
    K F] [IsCurveOver K F]
    [Nonempty (Place K F)] [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀) (D : Divisor K F) :
    Module.Finite K (H1 D) := by
  have : HasPrincipalDivisors K F := IsCurveOver.hasPrincipalDivisors
  have := (indexOfSpecialty_eq_of_genusReached h D).1
  obtain ⟨e, _⟩ := exists_linearEquiv_adeleSpaceQuot_H1 D
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

end AlgebraicCurves.Cohomology.Proofs.Finite_H1_of_genusReached
end ProofImplementation
