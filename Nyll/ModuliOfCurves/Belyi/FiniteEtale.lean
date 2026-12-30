/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Belyi.Presentation
public import Nyll.SchemeTheory.FiniteEtale.Basic
import StacksFrontier.RingTheory.Etale.ResidueFieldColimit

/-!
# Finite étale covers of the thrice punctured line from Belyi polynomials
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open Polynomial AlgebraicGeometry

variable {K : Type*} [Field K] {p : K[X]}

theorem finite_over (hp : p.natDegree ≠ 0) : (over p).Finite := by
  rw [← familyEquiv_base hp]
  have := (monic_family hp).finite_adjoinRoot
  exact (RingHom.Finite.of_surjective _ (familyEquiv hp).surjective).comp
    (RingHom.finite_algebraMap.2 inferInstance)

variable [IsAlgClosed K] [CharZero K]

theorem etale_over (h : IsBelyiPolynomial p) : (over p).Etale := by
  rw [← familyEquiv_base h.1]
  refine RingHom.Etale.respectsIso.1 _ _ (RingHom.etale_algebraMap.2 ?_)
  refine Stacks.Etale.ResidueFieldColimit.etale_adjoinRoot (monic_family h.1) ?_
  apply (isUnit_map_iff (familyEquiv h.1) _).mp
  change IsUnit (fromFamily h.1 (AdjoinRoot.mk _ _))
  rw [fromFamily, AdjoinRoot.lift_mk, family, derivative_equation,
    show (over p).comp (constants X) = constants p from RingHom.ext (over_constants p),
    eval_res]
  exact ((leading_unit h.1 (constants X)).map (over p)).mul (derivative_unit h)

theorem finiteEtale_over (h : IsBelyiPolynomial p) :
    IsFiniteEtale (Spec.map (CommRingCat.ofHom (over p))) := by
  rw [isFiniteEtale_iff, IsFinite.SpecMap_iff, HasRingHomProperty.Spec_iff (P := @Etale)]
  exact ⟨finite_over h.1, etale_over h⟩

end Nyll.ModuliOfCurves.Belyi
