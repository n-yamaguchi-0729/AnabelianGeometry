/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.NormTrace.OrdNormEqSumFiberOverSeparable
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.SchemeTheory.Divisors.PointIdealStalk
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Reading the order of a local equation in a valuation ring -/

@[expose] public section

open AlgebraicCurve CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme

/-- Transporting the ideal of a local generator along the stalk embedding
computes its order for any ideal sheaf with known stalk multiplicity. -/
theorem IdealSheafData.ord_of_stalk_power {K : Type u} [Field K] {X : Scheme.{u}}
    [IsIntegral X] [Algebra K X.functionField] (I : X.IdealSheafData)
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) {g : Γ(X, U)}
    (hg : I.ideal ⟨U, hU⟩ = Ideal.span {g}) {y : X} (hy : y ∈ U)
    (v : Place K X.functionField)
    (hv : (algebraMap (X.presheaf.stalk y) X.functionField).range = v.toValuationSubring.toSubring)
    (m : ℕ) (hm : I.stalkIdeal y = maximalIdeal (X.presheaf.stalk y) ^ m) :
    v.ord (algebraMap Γ(X, U) X.functionField g) = m := by
  let S := X.presheaf.stalk y
  let ι := algebraMap S X.functionField
  let e : S ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun _ _ h => IsFractionRing.injective S X.functionField (congrArg Subtype.val h),
      ι.rangeRestrict_surjective⟩
  let E : S ≃+* v.toValuationSubring := e.trans (RingEquiv.subringCongr hv)
  let a := E (X.presheaf.germ U y hy g)
  have coe : (a : X.functionField) = algebraMap Γ(X, U) X.functionField g :=
    X.algebraMap_germ_eq_germToFunctionField hy g
  rw [← coe]
  apply v.ord_coe_eq_of_span_singleton_eq_pow_maximalIdeal
  have image := congrArg (Ideal.map E.toRingHom) hm
  rw [I.stalkIdeal_eq_map_ideal y ⟨U, hU⟩ hy, hg, Ideal.map_span, Set.image_singleton,
    Ideal.map_span, Set.image_singleton, Ideal.map_pow] at image
  erw [map_ringEquiv_maximalIdeal E] at image
  exact image

/-- The local equation of a power of a section cuts out its specified
multiplicity at the marked point and is a unit elsewhere. -/
theorem Hom.ord_eq_of_ker_pow_ideal_eq_span
    {K : Type u} [Field K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsSeparated x]
    (P : Spec (CommRingCat.of K) ⟶ X) (hP : P ≫ x = 𝟙 _) (n : ℕ)
    (U : X.Opens) (hU : IsAffineOpen U) (g : Γ(X, U)) (hg : (P.ker ^ n).ideal ⟨U, hU⟩ =
        Ideal.span {g})
    (y : X) (hyU : y ∈ U) (_hy : IsClosed ({y} : Set X))
    (v : let := (AlgebraicCurve.baseToFunctionField x).toAlgebra
      AlgebraicCurve.Place K X.functionField)
    (hv : let := (AlgebraicCurve.baseToFunctionField x).toAlgebra
      (algebraMap (X.presheaf.stalk y) X.functionField).range = v.toValuationSubring.toSubring) :
    let := (AlgebraicCurve.baseToFunctionField x).toAlgebra
    let : Nonempty U := ⟨⟨y, hyU⟩⟩
    (P.base (IsLocalRing.closedPoint K) = y → v.ord (algebraMap Γ(X, U) X.functionField g) = n) ∧
      (P.base (IsLocalRing.closedPoint K) ≠ y → v.ord (algebraMap Γ(X,
        U) X.functionField g) = 0) := by
  intro fieldAlgebra nonempty
  have closed : IsClosedImmersion P := by
    have composite : IsClosedImmersion (P ≫ x) := by
      rw [hP]
      infer_instance
    exact IsClosedImmersion.of_comp P x
  have order := (P.ker ^ n).ord_of_stalk_power hU hg hyU v hv
  constructor
  · intro h
    apply order n
    rw [IdealSheafData.stalkIdeal_pow, ← h, P.ker_stalkIdeal_closedPoint]
  · intro h
    have away : y ∉ (P.ker.support : Set X) := by
      rw [Hom.support_ker, P.isClosedEmbedding.isClosed_range.closure_eq]
      rintro ⟨z, hz⟩
      exact h ((congrArg P.base (Subsingleton.elim _ z)).trans hz)
    have zero := order 0 (by
      rw [IdealSheafData.stalkIdeal_pow,
        P.ker.stalkIdeal_eq_top_of_notMem_support away, pow_zero,
        ← Ideal.one_eq_top, one_pow])
    exact zero.trans (Nat.cast_zero)

end AlgebraicGeometry.Scheme
