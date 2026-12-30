/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module



public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.OModulePresheafEulerChar
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.FlatCochainModules
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteModules
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.BaseChangeEquiv
public import Nyll.SchemeTheory.HomologicalAlgebra.ModuleProjectiveComplexQuasiIso
public import Nyll.SchemeTheory.HomologicalAlgebra.ModuleQuasiIsoBaseChange
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Foundations.Algebra.ModuleIsClosedSetOfLeFinrankCohomologyBaseChangeResidueField
public import Nyll.SchemeTheory.HomologicalAlgebra.FiniteDimensionalExactSequences

import Nyll.AlgebraicCurves.Cohomology.ModulePresheafProjectiveComplexBaseChangeQuasiIsoCech

/-!
# Closed jump loci of Čech cohomology

Use the projective model simultaneously over all residue fields. Its comparison
map already lands in the cochains of the fibre. The rank correction in positive
degrees is the dimension of the incoming image inside the cycles.
-/

public section

open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf)

section ProofImplementation

namespace AlgebraicGeometry.OModulePresheaf
universe u

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry
open _root_.TensorProduct

theorem isClosed_setOf_le_cechFinrank_baseChange_residueField_of_locallyTrivial
    {S : Type u} [CommRing S] [IsNoetherianRing S] {X : Scheme.{u}} (π : X ⟶ Spec (.of S))
    [IsProper π] [Flat π] (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (𝒰 : X.OrderedAffineCover) (i r : ℕ) :
    IsClosed {q : PrimeSpectrum S | r ≤
      (toOModulePresheaf
          (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap S q.asIdeal.ResidueField))
          ((Scheme.Modules.pullback
            (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap S
              q.asIdeal.ResidueField))).obj M)).cechFinrank
        (𝒰.baseChange π q.asIdeal.ResidueField) i} := by
  obtain ⟨K, groups, modules, finite, projective, δ, square, _, _, _, compare, valid⟩ :=
    exists_projective_complex_forall_baseChange_quasiIso_cech_of_locallyTrivial
      π M htriv 𝒰 (Fintype.card 𝒰.ι) (Nat.le_succ _)
  obtain ⟨zeroClosed, succClosed⟩ :=
    Module.isClosed_setOf_le_finrank_cohomology_baseChange_residueField_of_projective K δ square r
  let fibre (A : Type u) [CommRing A] [Algebra S A] :=
    toOModulePresheaf (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap S A))
      ((Scheme.Modules.pullback (Limits.pullback.fst π
        (Scheme.TwoAffineOpenCover.specMap S A))).obj M)
  have ranks (A : Type u) [Field A] [Algebra S A] :
      (fibre A).cechFinrank (𝒰.baseChange π A) 0 =
        Module.finrank A (LinearMap.ker ((δ 0).baseChange A)) ∧
      ∀ j, (fibre A).cechFinrank (𝒰.baseChange π A) (j + 1) +
        Module.finrank A ((LinearMap.range ((δ j).baseChange A)).comap
          (LinearMap.ker ((δ (j + 1)).baseChange A)).subtype) =
        Module.finrank A (LinearMap.ker ((δ (j + 1)).baseChange A)) := by
    obtain ⟨comm, _, inj₀, surj₀, inj, surj⟩ := valid A
    let U := 𝒰.baseChange π A
    let d := (fibre A).d U
    obtain ⟨h₀, h⟩ := LinearMap.finrank_ker_eq_and_finrank_add_finrank_eq_of_quasiIso
      (fun j => A ⊗[S] K j) (fun j => (δ j).baseChange A)
      ((fibre A).cochain U) d (compare A) (fun j => (comm j).symm) inj₀ surj₀ inj surj
    refine ⟨h₀, fun j => ?_⟩
    let B := (LinearMap.range (d j)).comap (LinearMap.ker (d (j + 1))).subtype
    exact h j _ B.mkQ B.mkQ_surjective (Submodule.ker_mkQ B)
  cases i with
  | zero =>
    convert zeroClosed using 1
    apply Set.ext
    intro q
    simp only [Set.mem_ofPred_eq]
    exact iff_of_eq (congrArg (fun n => r ≤ n) (ranks q.asIdeal.ResidueField).1)
  | succ j =>
    convert succClosed j using 1
    apply Set.ext
    intro q
    simp only [Set.mem_ofPred_eq]
    rw [← (ranks q.asIdeal.ResidueField).2 j]
    simp only [add_le_add_iff_right]
    rfl

end AlgebraicGeometry.OModulePresheaf
end ProofImplementation
