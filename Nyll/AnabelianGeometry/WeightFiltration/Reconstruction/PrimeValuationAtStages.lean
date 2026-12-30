/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AffineParameterStage
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalParameterLiftAfterCoefficientChange

/-! # One prime-residue valuation for parameter algebras on distinct stages -/

public section

noncomputable section

open IsLocalRing
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- Move the equations to a common coefficient ring and restrict lifts
back to their original parameters over any local target ring. -/
private theorem exists_common_stage_parameters
    {E : Type} [Field E] {R S : Subalgebra ℤ E} (hRS : R ≤ S)
    {I : Type} (P : I → AffineParameterStage R) (hPS : ∀ i, (P i).coeff ≤ S) :
    ∃ (D : I → Type) (_ : ∀ i, CommRing (D i)) (_ : ∀ i, Algebra S (D i)),
      (∀ i, Algebra.FiniteType S (D i)) ∧
      (∀ i, Module.Finite E (E ⊗[S] D i)) ∧
      (∀ i, Algebra.Etale E (E ⊗[S] D i)) ∧
      ∀ (i : I) {A : Type} [CommRing A] [IsLocalRing A] (f : S →+* A),
        (∀ u : D i →+* ResidueField A, u.comp (algebraMap S (D i)) = (residue A).comp f →
          ∃ z : D i →+* A, z.comp (algebraMap S (D i)) = f ∧ (residue A).comp z = u) →
        (P i).LiftsAt (f.comp (Subalgebra.inclusion hRS).toRingHom) := by
  let : ∀ i, CommRing (P i).parameter := fun i => (P i).ring
  let : ∀ i, Algebra (P i).coeff (P i).parameter := fun i => (P i).algebra
  let : ∀ i, Algebra (P i).coeff S := fun i =>
    (Subalgebra.inclusion (hPS i)).toRingHom.toAlgebra
  have : ∀ i, IsScalarTower (P i).coeff S E := fun _ =>
    ⟨fun x y z => mul_assoc (x : E) (y : E) z⟩
  let D (i : I) := S ⊗[(P i).coeff] (P i).parameter
  let ring : ∀ i, CommRing (D i) := fun i =>
    inferInstanceAs (CommRing (S ⊗[(P i).coeff] (P i).parameter))
  let alg : ∀ i, Algebra S (D i) := fun i =>
    inferInstanceAs (Algebra S (S ⊗[(P i).coeff] (P i).parameter))
  refine ⟨D, ring, alg, fun i => ((P i).scalarExtension S).1,
    fun i => ((P i).scalarExtension S).2.1, fun i => ((P i).scalarExtension S).2.2, ?_⟩
  intro i A _ _ f hLift
  let γ := f.comp (algebraMap (P i).coeff S)
  refine ⟨γ, rfl, ?_⟩
  intro u hu
  exact exists_originalParameterPointLift_of_tensorPointLift f (residue A) u hu hLift

/-- Choose a common prime valuation for finitely many parameter stages,
inverting a given nonzero denominator in the initial coefficient ring.
The lifts at each stage restrict to the same original coefficient map. -/
theorem exists_primeValuation_lifting_parameterStages
    (k Ω : Type) [Field k] [CharZero k] [Field.FG k] [Field Ω] [Algebra k Ω]
    [IsSepClosure k Ω] [IsAlgClosed Ω] (E : FiniteGaloisIntermediateField k Ω)
    (R : Subalgebra ℤ E) (hR : R.FG)
    {I : Type} [Finite I] (P : I → AffineParameterStage R) (r : R) (hr : r ≠ 0)
    (bad : Finset ℕ) :
    ∃ (F : FiniteGaloisIntermediateField k Ω) (hEF : E ≤ F),
      let L := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
      ∃ (p : ℕ), p.Prime ∧ p ∉ bad ∧ ∃ v : Valuation L (WithZero (Multiplicative ℤ)),
        v.IsRankOneDiscrete ∧ Nonempty (ResidueField v.valuationSubring ≃+* ZMod p) ∧
        ∃ η : R →+* v.valuationSubring,
          v.valuationSubring.subtype.comp η = (algebraMap E L).comp R.val.toRingHom ∧
          IsUnit (η r) ∧ ∀ i, (P i).LiftsAt η := by
  obtain ⟨S, hRS, hS, hPS, hu⟩ := AffineParameterStage.exists_common_coefficients hR P r hr
  obtain ⟨D, ring, alg, hft, hfin, het, hrestrict⟩ := exists_common_stage_parameters hRS P hPS
  obtain ⟨F, hEF, p, hp, hpBad, v, hv, he, f, hf, hLift⟩ :=
    exists_finiteGalois_primeValuation_lifting_affineParameters k Ω E S hS D bad
  let j := (Subalgebra.inclusion hRS).toRingHom
  refine ⟨F, hEF, p, hp, hpBad, v, hv, he, f.comp j, ?_, hu.map f, ?_⟩
  · rw [← RingHom.comp_assoc, hf]
    rfl
  · exact fun i => hrestrict i f (hLift i _ (residue v.valuationSubring))

end AnabelianGeometry.WeightFiltration
