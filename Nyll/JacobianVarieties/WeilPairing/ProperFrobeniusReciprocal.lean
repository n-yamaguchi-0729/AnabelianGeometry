/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.JacobianVarieties.WeilPairing.CurveTateReciprocal
public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.EigenvectorsBaseChange
public import Nyll.AlgebraicCurves.Models.Kummer.AdicH1TateFrobenius
public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel

/-! # Reciprocal Frobenius eigenvalues on the cohomology of a proper curve -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve EtaleCohomology EtaleCohomology.Classical

namespace AlgebraicCurve

variable (k K : Type) [Field k] [Fintype k] [Field K] [IsAlgClosed K]
    [Algebra k K] [Algebra.IsAlgebraic k K]
    (C : Scheme) [C.Over (Spec (.of k))]
    [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [GeometricallyIntegral (C ↘ Spec (.of k))]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k))

local notation "Y" => pullback (C ↘ Spec (CommRingCat.of k)) (specMap k K)
local notation "V" => rationalEllAdicCohomology ℓ Y 1
local notation "R" => finiteFieldFrobeniusRationalEllAdicCohomology k K C ℓ 1

include hℓ

/-- If an integral scalar occurs on rational H¹ and divides the
cardinality, the reciprocal scalar also occurs on rational H¹.
The pairing is obtained from divisor classes over the geometric
fibre, with no rational point over the finite field required. -/
theorem exists_reciprocal_proper_h1_eigenvector
    {r s : ℤ_[ℓ]} (hr : r ≠ 0) (hrs : r * s = (Fintype.card k : ℤ_[ℓ]))
    {x : V} (hx : x ≠ 0) (he : R x = (r : ℚ_[ℓ]) • x) :
    ∃ y : V, y ≠ 0 ∧ R y = (s : ℚ_[ℓ]) • y := by
  let c := C ↘ Spec (CommRingCat.of k)
  let cK := baseChange k c K
  have : IsIntegral Y := isIntegral_pullback_Spec_field (specMap k K)
  let F := (Y).functionField
  let : Algebra K F := (baseToFunctionField cK).toAlgebra
  have : IsCurveOver K F := (literalCurveModel_functionField_properties cK).1
  have : Algebra.EssFiniteType K F := (literalCurveModel_functionField_properties cK).2
  let M : CurveModel K F := literalCurveModel cK
  let e : M.C ≅ Y := Iso.refl _
  have h : e.hom ≫ pullback.snd c (specMap k K) = M.toBase := Category.id_comp _
  have hK : IsUnit (ℓ : K) := by
    simpa only [map_natCast] using hℓ.map (algebraMap k K)
  obtain ⟨ε⟩ := M.nonempty_rationalPoint
  obtain ⟨_, ⟨b⟩⟩ := M.exists_pic0_tateModule_basis ℓ hK
  have : Module.Free ℤ_[ℓ] (TateModule ℓ (Pic0 K F)) := Module.Free.of_basis b
  have : Module.Finite ℤ_[ℓ] (TateModule ℓ (Pic0 K F)) := Module.Finite.of_basis b
  let E := M.kummerTateRationalEllAdicH1BaseChangeEquiv C e ε.val ℓ hK
  let B := M.kummerPic0TateFrobenius C e h ℓ
  have hc (t : ℤ_[ℓ]) :
      (∃ z : V, z ≠ 0 ∧ R z = (t : ℚ_[ℓ]) • z) ↔
        ∃ z : TateModule ℓ (Pic0 K F), z ≠ 0 ∧ B z = t • z := by
    rw [← LinearMap.exists_eigenvector_baseChange_iff B t ℚ_[ℓ]]
    constructor
    · rintro ⟨z, hz, hz'⟩
      obtain ⟨u, rfl⟩ := E.surjective z
      refine ⟨u, E.map_ne_zero_iff.mp hz, E.injective ?_⟩
      refine (M.kummerTateRationalEllAdicH1BaseChangeEquiv_frobenius
        C e h ε.val ℓ hK u).symm.trans (hz'.trans ?_)
      exact (map_smul E (t : ℚ_[ℓ]) u).symm
    rintro ⟨u, hu, hu'⟩
    refine ⟨E u, E.map_ne_zero_iff.mpr hu, ?_⟩
    exact (M.kummerTateRationalEllAdicH1BaseChangeEquiv_frobenius
      C e h ε.val ℓ hK u).trans ((congrArg E hu').trans (map_smul E (t : ℚ_[ℓ]) u))
  obtain ⟨u, hu, hu'⟩ := (hc r).mp ⟨x, hx, he⟩
  let g := M.constantSemilinearAction c e h (FiniteField.frobeniusAlgEquivOfAlgebraic k K)
  exact (hc s).mpr (M.exists_reciprocal_pic0_tate_eigenvector ℓ hK
    g (Fintype.card k) (fun _ ↦ rfl) hr hrs hu hu')

end AlgebraicCurve
