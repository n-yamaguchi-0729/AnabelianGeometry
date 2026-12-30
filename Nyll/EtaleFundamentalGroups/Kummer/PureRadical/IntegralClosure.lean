/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameRamification.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import StacksFrontier.RingTheory.AdjoinRoot.FractionRing
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Nyll.EtaleFundamentalGroups.Kummer.PureRadical.IntermediateCoordinates

/-!
# The integral closure of a pure radical intermediate field

For a domain `A` with fraction field `K`, let `F = K(β)` and suppose that
`β ^ m = t`.  Once the monogenic root algebra
`A[X] / (X ^ m - t)` is known to be a normal domain, it is the integral
closure of `A` in `F`.  The theorem below produces the resulting canonical
algebra equivalence and records the image of the radical root.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open Polynomial

universe u v w

/-- The canonical map from a pure-radical root algebra to a field containing
the prescribed root. -/
def pureRadicalAdjoinRootToField
    {A : Type u} {K : Type v} {F : Type w}
    [CommRing A] [Field K] [Field F]
    [Algebra A K] [Algebra K F] [Algebra A F] [IsScalarTower A K F]
    {m : ℕ} (t : A) (β : F)
    (hβpow : β ^ m = algebraMap K F (algebraMap A K t)) :
    AdjoinRoot (X ^ m - C t) →ₐ[A] F := by
  apply AdjoinRoot.liftAlgHom (X ^ m - C t) (Algebra.ofId A F) β
  simp only [Algebra.toRingHom_ofId, eval₂_sub, eval₂_X_pow, hβpow, eval₂_C,
    IsScalarTower.algebraMap_apply A K F, sub_self]

@[simp]
theorem pureRadicalAdjoinRootToField_root
    {A : Type u} {K : Type v} {F : Type w}
    [CommRing A] [Field K] [Field F]
    [Algebra A K] [Algebra K F] [Algebra A F] [IsScalarTower A K F]
    {m : ℕ} (t : A) (β : F)
    (hβpow : β ^ m = algebraMap K F (algebraMap A K t)) :
    pureRadicalAdjoinRootToField t β hβpow
      (AdjoinRoot.root (X ^ m - C t)) = β := by
  simp only [pureRadicalAdjoinRootToField, AdjoinRoot.liftAlgHom_root]

/-- The canonical pure-radical root map makes the generated field its
fraction field.

The mapped polynomial is the minimal polynomial of the given generator.
Transport the Stacks fraction field comparison along the resulting
equivalence with the generated field. -/
theorem isFractionRing_adjoinRoot_of_pureRadical
    {A : Type u} {K : Type v} {F : Type w}
    [CommRing A] [IsDomain A]
    [Field K] [Field F]
    [Algebra A K] [IsFractionRing A K]
    [Algebra K F] [Algebra A F] [IsScalarTower A K F]
    [FiniteDimensional K F]
    {m : ℕ} (hm : 0 < m) (t : A) (β : F)
    (hdegree : Module.finrank K F = m)
    (hβpow : β ^ m = algebraMap K F (algebraMap A K t))
    (hgen : IntermediateField.adjoin K {β} = ⊤) :
    let φ := pureRadicalAdjoinRootToField t β hβpow
    letI : Algebra (AdjoinRoot (X ^ m - C t)) F :=
      φ.toRingHom.toAlgebra
    IsFractionRing (AdjoinRoot (X ^ m - C t)) F := by
  let p : A[X] := X ^ m - C t
  let R := AdjoinRoot p
  have hm0 : m ≠ 0 := hm.ne'
  have hpMonic : p.Monic := Polynomial.monic_X_pow_sub_C t hm0
  have hβintK : IsIntegral K β := IsIntegral.of_finite K β
  have hminDegree : (minpoly K β).natDegree = m := by
    have h := IntermediateField.adjoin.finrank hβintK
    rw [hgen] at h
    calc
      (minpoly K β).natDegree = Module.finrank K F := by
        simpa only [IntermediateField.finrank_top'] using h.symm
      _ = m := hdegree
  have hpMapRoot :
      Polynomial.aeval β (p.map (algebraMap A K)) = 0 := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, aeval_sub, map_pow, aeval_X,
      hβpow, aeval_C, sub_self, p]
  have hminDvd : minpoly K β ∣ p.map (algebraMap A K) :=
    minpoly.dvd K β hpMapRoot
  have hpMapEq : p.map (algebraMap A K) = minpoly K β := by
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic hβintK) (hpMonic.map (algebraMap A K)) hminDvd
    have hpMapDegree : (p.map (algebraMap A K)).natDegree = m := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, natDegree_sub_C,
        natDegree_pow, natDegree_X, mul_one, p]
    rw [hpMapDegree, hminDegree]
  let φ : R →ₐ[A] F :=
    pureRadicalAdjoinRootToField t β hβpow
  let : Algebra R F := φ.toRingHom.toAlgebra
  let : Fact (Irreducible (minpoly K β)) := ⟨minpoly.irreducible hβintK⟩
  let i := Stacks.AdjoinRootFraction.toMapAdjoinRoot K hpMapEq.symm
  let : Algebra R (AdjoinRoot (minpoly K β)) := i.toAlgebra
  let : IsDomain R := Stacks.AdjoinRootFraction.isDomain_of_ringEquiv K
    hpMapEq.symm (RingEquiv.refl R) hpMonic
  let : IsFractionRing R (AdjoinRoot (minpoly K β)) :=
    Stacks.AdjoinRootFraction.isFractionRing_adjoinRoot K hpMapEq.symm
      (RingEquiv.refl R) hpMonic (by apply RingHom.ext; intro z; rfl)
  let e : AdjoinRoot (minpoly K β) ≃ₐ[K] F :=
    (IntermediateField.adjoinRootEquivAdjoin K hβintK).trans
      ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)
  have heRoot : e (AdjoinRoot.root (minpoly K β)) = β := by
    simp only [e, AlgEquiv.trans_apply, IntermediateField.adjoinRootEquivAdjoin_apply_root,
      IntermediateField.equivOfEq_apply]
    rfl
  have hcomp : e.toRingEquiv.toRingHom.comp i = φ.toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro a
      change e (Stacks.AdjoinRootFraction.toMapAdjoinRoot K hpMapEq.symm
        (AdjoinRoot.of p a)) = φ (AdjoinRoot.of p a)
      rw [Stacks.AdjoinRootFraction.toMapAdjoinRoot_of, ← AdjoinRoot.algebraMap_eq,
        ← AdjoinRoot.algebraMap_eq, e.commutes, φ.commutes, IsScalarTower.algebraMap_apply A K F]
    · change e (Stacks.AdjoinRootFraction.toMapAdjoinRoot K hpMapEq.symm
        (AdjoinRoot.root p)) = φ (AdjoinRoot.root p)
      rw [Stacks.AdjoinRootFraction.toMapAdjoinRoot_root, heRoot]
      exact (pureRadicalAdjoinRootToField_root t β hβpow).symm
  let eR : AdjoinRoot (minpoly K β) ≃ₐ[R] F :=
    AlgEquiv.ofCommutes e.toRingEquiv (DFunLike.congr_fun hcomp)
  exact IsFractionRing.of_algEquiv eR

/-- A normal pure-radical root algebra is canonically the integral closure in
the generated fraction field.  The equivalence sends the radical root to the
prescribed field generator. -/
theorem exists_adjoinRoot_algEquiv_integralClosure_of_pureRadical
    {A : Type u} {K : Type v} {F : Type w}
    [CommRing A] [IsDomain A]
    [Field K] [Field F]
    [Algebra A K] [IsFractionRing A K]
    [Algebra K F] [Algebra A F] [IsScalarTower A K F]
    [FiniteDimensional K F]
    {m : ℕ} (hm : 0 < m) (t : A) (β : F)
    (hdegree : Module.finrank K F = m)
    (hβpow : β ^ m = algebraMap K F (algebraMap A K t))
    (hgen : IntermediateField.adjoin K {β} = ⊤)
    [IsIntegrallyClosed (AdjoinRoot (X ^ m - C t))] :
    ∃ e : AdjoinRoot (X ^ m - C t) ≃ₐ[A] integralClosure A F,
      algebraMap (integralClosure A F) F
        (e (AdjoinRoot.root (X ^ m - C t))) = β := by
  let p : A[X] := X ^ m - C t
  let R := AdjoinRoot p
  let φ : R →ₐ[A] F :=
    pureRadicalAdjoinRootToField t β hβpow
  let : Algebra R F := φ.toRingHom.toAlgebra
  let : IsFractionRing R F :=
    isFractionRing_adjoinRoot_of_pureRadical
      hm t β hdegree hβpow hgen
  let : IsDomain R := (IsFractionRing.injective R F).isDomain _
  let : IsScalarTower A R F :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  let : Module.Finite A R :=
    @AlgebraicGeometry.standardTamelyRamifiedAlgebra_finite A _ t _ ⟨hm.ne'⟩
  let : Algebra.IsIntegral A R := Algebra.IsIntegral.of_finite A R
  let e : R ≃ₐ[A] integralClosure A F :=
    IsIntegralClosure.equiv A R F (integralClosure A F)
  refine ⟨e, ?_⟩
  rw [IsIntegralClosure.algebraMap_equiv]
  change φ (AdjoinRoot.root p) = β
  exact pureRadicalAdjoinRootToField_root t β hβpow

end EtaleFundamentalGroups.Kummer
