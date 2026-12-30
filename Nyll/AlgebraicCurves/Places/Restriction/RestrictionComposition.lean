/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps

import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexSmul

/-!
# Restriction in towers and commutative squares

Use transport of orders for isomorphisms and the common equivariance
lemmas for squares. For opposite inclusions, the image of a parameter
already realizes order one.
-/

@[expose] public section

open AlgebraicCurve

theorem _root_.AlgebraicCurve.Place.restrictAlong_algEquiv_eq_ofAlgAut_symm_smul
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (σ : F ≃ₐ[K] F) (hσ : σ.toAlgHom.toRingHom.IsIntegral) (v : Place K F) :
    v.restrictAlong σ.toAlgHom hσ = SemilinearAut.ofAlgAut σ.symm • v :=
  Place.ext (SetLike.ext fun x => by
    change σ x ∈ v.toValuationSubring ↔ x ∈ (σ.symm • v).toValuationSubring
    exact (AlgebraicCurves.Places.Proofs.Place_ramificationIndexAlong_smul.FibreSolG.mem_smul_iff
      σ.symm v x).symm)

theorem _root_.AlgebraicCurve.Place.restrictAlong_congrEquiv_and_existsUnique_iff
    {K E F F' : Type*} [Field K] [Field E] [Field F] [Field F'] [Algebra K E] [Algebra K F]
      [Algebra K F']
    (φ : E →ₐ[K] F) (hφ : φ.toRingHom.IsIntegral) (φ' : E →ₐ[K] F') (hφ' : φ'.toRingHom.IsIntegral)
    (e : F ≃+* F') (he : ∀ a : K, e (algebraMap K F a) = algebraMap K F' a)
    (hcomm : ∀ x : E, e (φ x) = φ' x) :
    (∀ w : Place K F, (Place.congrEquiv e he w).restrictAlong φ' hφ' = w.restrictAlong φ hφ) ∧
    (∀ s : Place K E, ∀ w' : Place K F', w'.restrictAlong φ' hφ' = s ↔
        ((Place.congrEquiv e he).symm w').restrictAlong φ hφ = s) ∧
    (∀ s : Place K E, (∃! w : Place K F, w.restrictAlong φ hφ = s) ↔
        (∃! w' : Place K F', w'.restrictAlong φ' hφ' = s)) := by
  let transport := Place.congrEquiv e he
  have natural (w : Place K F) :
      (transport w).restrictAlong φ' hφ' = w.restrictAlong φ hφ := by
    apply Place.ext
    apply ValuationSubring.ext
    intro x
    change φ' x ∈ (Place.congrRingEquiv e he w).toValuationSubring ↔ φ x ∈ w.toValuationSubring
    rw [Place.integral_iff_order, Place.integral_iff_order, ← hcomm, Place.ord_congrRingEquiv]
  refine ⟨natural, ?_, ?_⟩
  · intro s w
    obtain ⟨u, rfl⟩ := transport.surjective w
    change (transport u).restrictAlong φ' hφ' = s ↔
      (transport.symm (transport u)).restrictAlong φ hφ = s
    rw [transport.symm_apply_apply, natural]
  · intro s
    apply transport.existsUnique_congr
    intro w
    rw [natural]

namespace AlgebraicCurves.Places.Proofs.Place_restrictAlong_inclusion_of_le_of_le
namespace AlgebraicCurve.Place.ITransportSeam
open _root_.AlgebraicCurve

theorem restrictAlong_incl_incl {K E : Type*} [Field K] [Field E] [Algebra K E]
    {S T : IntermediateField K E} (h₁ : S ≤ T) (h₂ : T ≤ S)
    (hι₁ : (IntermediateField.inclusion h₁).toRingHom.IsIntegral) (hι₂ :
      (IntermediateField.inclusion h₂).toRingHom.IsIntegral)
    (W : Place K ↥S) :
    (W.restrictAlong (IntermediateField.inclusion h₂) hι₂).restrictAlong
      (IntermediateField.inclusion h₁) hι₁ = W :=
  Place.ext (SetLike.ext fun _ => Iff.rfl)

theorem ramificationIndexAlong_incl_eq_one {K E : Type*} [Field K] [Field E] [Algebra K E]
    {S T : IntermediateField K E} (h₁ : S ≤ T) (h₂ : T ≤ S)
    (hι₁ : (IntermediateField.inclusion h₁).toRingHom.IsIntegral) (_hι₂ :
      (IntermediateField.inclusion h₂).toRingHom.IsIntegral)
    (W' : Place K ↥T) : W'.ramificationIndexAlong (IntermediateField.inclusion h₁) = 1 := by
  obtain ⟨t, ord⟩ := W'.exists_ord_eq_one
  have eq := Place.ord_restrictAlong (IntermediateField.inclusion h₁) hι₁ W'
    (IntermediateField.inclusion h₂ t)
  rw [IntermediateField.inclusion_inclusion, IntermediateField.inclusion_self, AlgHom.id_apply,
    ord] at eq
  exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg _) eq.symm

end AlgebraicCurve.Place.ITransportSeam

private theorem ord_of_index_one {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] (φ : F →ₐ[K] E) (h : φ.toRingHom.IsIntegral)
    (w : Place K E) (e : w.ramificationIndexAlong φ = 1) (f : F) :
    (w.restrictAlong φ h).ord f = w.ord (φ f) := by
  rw [Place.ord_restrictAlong φ h, e, Nat.cast_one, one_mul]

open AlgebraicCurve.Place.ITransportSeam in
theorem _root_.AlgebraicCurve.Place.restrictAlong_inclusion_of_le_of_le
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    {S T : IntermediateField K E} (hST : S ≤ T) (hTS : T ≤ S)
    (h : (IntermediateField.inclusion hST).toRingHom.IsIntegral)
    (h' : (IntermediateField.inclusion hTS).toRingHom.IsIntegral) :
    (∀ w : Place K T, (w.restrictAlong (IntermediateField.inclusion hST) h).restrictAlong
      (IntermediateField.inclusion hTS) h' = w) ∧
    (∀ v : Place K S, (v.restrictAlong (IntermediateField.inclusion hTS) h').restrictAlong
      (IntermediateField.inclusion hST) h = v) ∧
    (∀ w : Place K T, w.ramificationIndexAlong
      (IntermediateField.inclusion hST : S →ₐ[K] T) = 1) ∧
    (∀ (w : Place K T) (f : S),
      (w.restrictAlong (IntermediateField.inclusion hST : S →ₐ[K] T) h).ord f =
        w.ord (IntermediateField.inclusion hST f)) := by
  have one := ramificationIndexAlong_incl_eq_one hST hTS h h'
  refine ⟨restrictAlong_incl_incl hTS hST h' h, restrictAlong_incl_incl hST hTS h h', one, ?_⟩
  exact fun w => ord_of_index_one (K := K) (F := ↥S) (E := ↥T)
    (IntermediateField.inclusion hST) h w (one w)

end AlgebraicCurves.Places.Proofs.Place_restrictAlong_inclusion_of_le_of_le

theorem _root_.AlgebraicCurve.Place.restrictAlong_restrictAlong {K F F' F'' : Type*} [Field K]
  [Field F] [Field F'] [Field F''] [Algebra K F] [Algebra K F'] [Algebra K F''] (φ : F →ₐ[K] F')
  (χ : F' →ₐ[K] F'') (hφ : φ.toRingHom.IsIntegral) (hχ : χ.toRingHom.IsIntegral) (hχφ : (χ.comp
  φ).toRingHom.IsIntegral) (W : Place K F'') : (W.restrictAlong χ hχ).restrictAlong φ hφ =
  W.restrictAlong (χ.comp φ) hχφ := by
  apply Place.ext
  exact SetLike.ext fun _ => Iff.rfl

theorem _root_.AlgebraicCurve.Place.restrict_ofAlgAut_smul {K F' M : Type*} [Field K] [Field F']
  [Field M]
    [Algebra K F'] [Algebra K M] [Algebra F' M] [IsScalarTower K F' M]
    [Algebra.IsIntegral F' M] (σ : M ≃ₐ[F'] M) (W : Place K M) :
    (SemilinearAut.ofAlgAut (σ.restrictScalars K) • W).restrict F' = W.restrict F' := by
  refine Place.ext (SetLike.ext fun x => ?_)
  rw [Place.mem_restrict_iff, Place.mem_restrict_iff, ← Place.galois_smul_eq σ W,
    Place.mem_galois_smul_iff, σ.symm.commutes]

theorem AlgebraicCurve.Place.restrict_restrict_eq_restrict
    {K F E M : Type*} [Field K] [Field F] [Field E] [Field M]
    [Algebra K F] [Algebra K E] [Algebra K M] [Algebra F E] [Algebra E M] [Algebra F M]
    [IsScalarTower K F E] [IsScalarTower K E M] [IsScalarTower K F M] [IsScalarTower F E M]
    [Algebra.IsIntegral F E] [Algebra.IsIntegral E M] [Algebra.IsIntegral F M]
    (w : AlgebraicCurve.Place K M) :
    (w.restrict E).restrict F = w.restrict F := by
  refine Place.ext (SetLike.ext fun x => ?_)
  change algebraMap E M (algebraMap F E x) ∈ w.toValuationSubring ↔
    algebraMap F M x ∈ w.toValuationSubring
  rw [← IsScalarTower.algebraMap_apply]
