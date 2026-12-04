/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.DivisorArtinComparison
public import Nyll.AnabelianGeometry.FiniteField.RayClass.DivisorRayBaseChange
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FiniteConstantRayReindex

/-! # Artin transfer of modulus divisors over extended constants -/

@[expose] public section

noncomputable section

open AlgebraicCurve LocalClassFieldTheory
open scoped AlgebraicCurve.Place

namespace FunctionField.RayClass

section Artin

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    [HasPrincipalDivisors k K]

/-- Artin on a divisor away from the modulus, via the actual divisor quotient. -/
def divisorAwayArtin (m : Modulus k K) :
    m.divAway →+ Additive (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) :=
  ((rayClassAbsoluteArtin m).comp (divisorRayClassEquiv m).symm.toMonoidHom).toAdditive.comp
    (QuotientAddGroup.mk' (m.principal.addSubgroupOf m.divAway))

/-- Artin on the divisor of a single allowed place is its original Frobenius. -/
theorem divisorAwayArtin_awayPoint (m : Modulus k K) (v : Place k K) (hv : m v = 0) :
    divisorAwayArtin m (m.awayPoint v hv) = Additive.ofMul (arithmeticRayFrobenius m v hv) := by
  let x := RestrictedProduct.DiscreteValuation.chosenLocalOrderSection v.adicCompletion
      (v.heightOneSpectrum.valuedAdicCompletion_surjective K) 1
  have hx : (IdeleGroup.localOrder v x).toAdd = 1 :=
    RestrictedProduct.DiscreteValuation.localOrder_chosenLocalOrderSection _ _ 1
  apply Additive.toMul.injective
  change rayClassAbsoluteArtin m
    ((divisorRayClassEquiv m).symm
      (Multiplicative.ofAdd (QuotientAddGroup.mk (m.awayPoint v hv)))) = _
  rw [← divisorRayClassEquiv_placeIdele m v hv x hx, MulEquiv.symm_apply_apply]
  exact (rayClassAbsoluteArtin_mk m _).trans
    (arithmeticRayFrobenius_eq_artin_of_order_one m v hv x hx).symm

/-- The same Artin map, evaluated on a representative of degree zero, gives
the underlying element of the degree-zero Artin equivalence. -/
theorem divisorClassZeroArtinEquiv_mkZero (m : Modulus k K) (D : m.divAwayZero) :
    (divisorClassZeroArtinEquiv m (Multiplicative.ofAdd (m.mkZero D))).val =
      Additive.toMul (divisorAwayArtin m ⟨D.val, D.property.1⟩) := by
  let e := divisorRayClassDegreeZeroEquiv m
  let x := e.symm (Multiplicative.ofAdd (m.mkZero D))
  have hx := divisorRayClassDegreeZeroEquiv_include m x
  change m.includeZero (e x).toAdd = (divisorRayClassEquiv m x.val).toAdd at hx
  rw [e.apply_symm_apply] at hx
  change (QuotientAddGroup.mk (⟨D.val, D.property.1⟩ : m.divAway) : m.ClassGroup) =
    (divisorRayClassEquiv m x.val).toAdd at hx
  have h := congrArg Multiplicative.ofAdd hx
  change rayClassAbsoluteArtin m x.val =
    rayClassAbsoluteArtin m ((divisorRayClassEquiv m).symm
      (Multiplicative.ofAdd (QuotientAddGroup.mk (⟨D.val, D.property.1⟩ : m.divAway))))
  rw [h]
  exact congrArg (rayClassAbsoluteArtin m) ((divisorRayClassEquiv m).symm_apply_apply x.val).symm

end Artin

section Reindex

variable {a b L : Type*} [Field a] [Field b] [Field L] [Algebra a b] [Algebra a L] [Algebra b L]
    [IsScalarTower a b L] [Algebra.IsIntegral a b]
    (n : Modulus b L)

local notation "m₀" => modulusForgetConstants a b L n

/-- The same divisor away from a modulus, expressed using the larger constants. -/
def divisorAwayExtendConstants : (m₀).divAway →+ n.divAway :=
  ((FunctionField.divisorConstantEquiv a b L).toAddMonoidHom.domRestrict _).codRestrict _
    (fun E w hw => by
      change FunctionField.divisorConstantEquiv a b L E.val w = 0
      rw [FunctionField.divisorConstantEquiv_apply]
      exact E.property _ (by rwa [modulusForgetConstants_forgetConstants]))

private theorem divisorAwayExtendConstants_awayPoint (v : Place a L) (hv : (m₀) v = 0) :
    divisorAwayExtendConstants (a := a) n ((m₀).awayPoint v hv) =
      n.awayPoint (v.extendConstants b)
        ((modulusForgetConstants_apply a b L n v).symm.trans hv) := by
  apply Subtype.ext
  exact FunctionField.divisorConstantEquiv_single a b L v 1

variable [Finite a] [Finite b]
    [Algebra (RatFunc a) L] [IsScalarTower a (RatFunc a) L] [FunctionField a L]
    [Algebra (RatFunc b) L] [IsScalarTower b (RatFunc b) L] [FunctionField b L]
    [HasPrincipalDivisors a L] [HasPrincipalDivisors b L]

/-- Arithmetic Artin on arbitrary modulus divisors commutes with reindexing
the constants of the same function field. -/
theorem divisorAwayArtin_extendConstants (hn : ∀ v, n v ≤ 1) (E : (m₀).divAway) :
    (rayForgetConstantsEquiv a b L n hn) (Additive.toMul (divisorAwayArtin (m₀) E)) =
      Additive.toMul (divisorAwayArtin n (divisorAwayExtendConstants (a := a) n E)) := by
  let φ := (rayForgetConstantsEquiv a b L n hn).toMonoidHom.toAdditive.comp
    (divisorAwayArtin (m₀))
  let ψ := (divisorAwayArtin n).comp (divisorAwayExtendConstants (a := a) n)
  apply Additive.ofMul.injective
  change φ E = ψ E
  have hpoint (v : Place a L) (hv : (m₀) v = 0) :
      φ ((m₀).awayPoint v hv) = ψ ((m₀).awayPoint v hv) := by
    change Additive.ofMul ((rayForgetConstantsEquiv a b L n hn)
        (Additive.toMul (divisorAwayArtin (m₀) ((m₀).awayPoint v hv)))) =
      divisorAwayArtin n (divisorAwayExtendConstants (a := a) n ((m₀).awayPoint v hv))
    rw [divisorAwayArtin_awayPoint, divisorAwayExtendConstants_awayPoint,
      divisorAwayArtin_awayPoint]
    apply congrArg Additive.ofMul
    let w := v.extendConstants b
    have hw : n w = 0 := (modulusForgetConstants_apply a b L n v).symm.trans hv
    have he : w.forgetConstants (K := a) = v := Place.ext rfl
    have hF := rayForgetConstantsEquiv_arithmeticFrobenius a b L n hn w hw
    have heF {u v : Place a L} (h : u = v) (hu : (m₀) u = 0) (hv : (m₀) v = 0) :
        arithmeticRayFrobenius (m₀) u hu = arithmeticRayFrobenius (m₀) v hv := by
      subst v
      rfl
    exact (congrArg (rayForgetConstantsEquiv a b L n hn)
      (heF he ((modulusForgetConstants_forgetConstants a b L n w).trans hw) hv)).symm.trans hF
  obtain ⟨D, hD⟩ := E
  induction D using Finsupp.induction with
  | zero =>
    exact (φ.map_zero).trans ψ.map_zero.symm
  | single_add v z D hv hz ih =>
    have hw : (m₀) v = 0 := by
      by_contra h
      apply hz
      have hzero := hD v h
      rwa [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hv, add_zero]
        at hzero
    have htail : D ∈ (m₀).divAway := by
      intro w h
      have hne : w ≠ v := fun he => h (he ▸ hw)
      have ht := hD w h
      rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add] at ht
    let E' : (m₀).divAway := ⟨D, htail⟩
    have hsum : (⟨Finsupp.single v z + D, hD⟩ : (m₀).divAway) =
        z • (m₀).awayPoint v hw + E' := by
      apply Subtype.ext
      change Finsupp.single v z + D = z • Finsupp.single v 1 + D
      rw [Finsupp.smul_single', mul_one]
    rw [hsum, map_add, map_add, map_zsmul, map_zsmul, hpoint v hw, ih htail]

end Reindex

section Pullback

variable {a b K L : Type*} [Field a] [Field b] [Field K] [Field L] [Finite a] [Finite b]
    [Algebra a K] [Algebra a b] [Algebra a L] [Algebra b L] [Algebra K L]
    [IsScalarTower a b L] [IsScalarTower a K L] [Algebra.IsIntegral a b]
    [FiniteDimensional K L] [IsGalois K L]
    [Algebra (RatFunc a) K] [IsScalarTower a (RatFunc a) K] [FunctionField a K]
    [Algebra (RatFunc a) L] [IsScalarTower a (RatFunc a) L] [FunctionField a L]
    [Algebra (RatFunc b) L] [IsScalarTower b (RatFunc b) L] [FunctionField b L]
    [HasPrincipalDivisors a K] [HasPrincipalDivisors a L] [HasPrincipalDivisors b L]

private theorem divisorAwayArtin_congr {m n : Modulus a L} (h : m = n)
    (D : m.divAway) (E : n.divAway) (hE : E.val = D.val) :
    QuotientGroup.quotientMulEquivOfEq (congrArg artinRaySubgroup h)
      (Additive.toMul (divisorAwayArtin m D)) = Additive.toMul (divisorAwayArtin n E) := by
  subst n
  obtain rfl : E = D := Subtype.ext hE
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (artinRaySubgroup m)
    (Additive.toMul (divisorAwayArtin m E))
  rw [← hx]
  exact QuotientGroup.quotientMulEquivOfEq_mk _ x

/-- Pullback of a modulus divisor through a finite Galois extension, using
the extended constants in the target, realizes native Artin transfer. -/
theorem divisorAwayArtin_pullbackConstants (i : L →ₐ[K] SeparableClosure K)
    (m : Modulus a K) (n : Modulus b L) (hm : ∀ v, m v ≤ 1) (hn : ∀ w, n w ≤ 1)
    (hmod : modulusForgetConstants a b L n = reindexAlongPlaces L m) (D : m.divAway) :
    let hquot := (congrArg artinRaySubgroup hmod.symm).trans
      (artinRaySubgroup_modulusForgetConstants a b L n hn)
    ∃ E : n.divAway, E.val = Divisor.pullbackConstants b L D.val ∧
      QuotientGroup.quotientMulEquivOfEq hquot
        (nativeRayTransferOfEmbedding K L i a m hm (Additive.toMul (divisorAwayArtin m D))) =
        Additive.toMul (divisorAwayArtin n E) := by
  dsimp only
  let B := pullbackDivAway L m D
  let B₀ : (modulusForgetConstants a b L n).divAway := ⟨B.val, by
    rw [hmod]
    exact B.property⟩
  let E := divisorAwayExtendConstants (a := a) n B₀
  refine ⟨E, ?_, ?_⟩
  · ext w
    change FunctionField.divisorConstantEquiv a b L (Divisor.pullback L D.val) w =
      Divisor.pullbackConstants b L D.val w
    rw [FunctionField.divisorConstantEquiv_apply, Divisor.pullback_apply,
      Divisor.pullbackConstants_apply]
    rfl
  · have hB := divisorClassBaseChange_artin i m hm
      (Multiplicative.ofAdd (QuotientAddGroup.mk D))
    rw [divisorClassBaseChange_mk] at hB
    change Additive.toMul (divisorAwayArtin (reindexAlongPlaces L m) B) =
      nativeRayTransferOfEmbedding K L i a m hm (Additive.toMul (divisorAwayArtin m D)) at hB
    rw [← hB]
    have hcompose (x : localAbsoluteAbelianProfinite L ⧸
        artinRaySubgroup (reindexAlongPlaces L m)) :
        QuotientGroup.quotientMulEquivOfEq ((congrArg artinRaySubgroup hmod.symm).trans
          (artinRaySubgroup_modulusForgetConstants a b L n hn)) x =
        rayForgetConstantsEquiv a b L n hn
          (QuotientGroup.quotientMulEquivOfEq (congrArg artinRaySubgroup hmod.symm) x) := by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ x
      have h₁ := QuotientGroup.quotientMulEquivOfEq_mk (congrArg artinRaySubgroup hmod.symm) y
      have h₂ := QuotientGroup.quotientMulEquivOfEq_mk
        ((congrArg artinRaySubgroup hmod.symm).trans
          (artinRaySubgroup_modulusForgetConstants a b L n hn)) y
      exact h₂.trans ((congrArg (rayForgetConstantsEquiv a b L n hn) h₁).trans
        (rayForgetConstantsEquiv_mk a b L n hn y)).symm
    rw [hcompose, divisorAwayArtin_congr hmod.symm B B₀ rfl]
    exact divisorAwayArtin_extendConstants n hn B₀

end Pullback

end FunctionField.RayClass
