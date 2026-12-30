/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.RayDegreeZeroArtin
public import Nyll.AnabelianGeometry.FiniteField.RayClass.DivisorRayBaseChange
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorFrobeniusDetection
public import Nyll.JacobianVarieties.Generalized.ModulusClassAbel

/-! # Degree-zero modulus divisors and Frobenius differences -/

@[expose] public section

open AlgebraicCurve ClassFormation LocalClassFieldTheory

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
  [HasPrincipalDivisors k K]

/-- The degree-zero Artin map on the actual divisor class group with modulus. -/
noncomputable def divisorClassZeroArtinEquiv (m : Modulus k K) :
    Multiplicative m.ClassGroupZero ≃* (rayAbelianDegree m).ker :=
  (divisorRayClassDegreeZeroEquiv m).symm.trans (rayClassDegreeZeroArtinEquiv m)

/-- The actual ray class of an order-one idele away from the modulus is the
divisor class of its place. -/
theorem divisorRayClassEquiv_placeIdele (m : Modulus k K) (v : Place k K) (hv : m v = 0)
    (x : v.adicCompletionˣ) (hx : (IdeleGroup.localOrder v x).toAdd = 1) :
    divisorRayClassEquiv m (ideleToRayClass m (IdeleGroup.placeIdele v x)) =
      Multiplicative.ofAdd (QuotientAddGroup.mk (m.awayPoint v hv)) := by
  have hp : IdeleGroup.placeIdele v x ∈ boundaryCongruenceIdeles m := by
    intro w hw
    have hne : w ≠ v := fun h => hw (h.symm ▸ hv)
    change IdeleGroup.component w (IdeleGroup.placeIdele v x) ∈ localHigherUnitGroup w (m w)
    rw [IdeleGroup.component_placeIdele_of_ne _ _ _ hne]
    exact Subgroup.one_mem _
  rw [divisorRayClassEquiv_boundary m ⟨_, hp⟩]
  apply congrArg Multiplicative.ofAdd
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  change (IdeleGroup.divisor (IdeleGroup.placeIdele v x)).toAdd = Finsupp.single v 1
  rw [IdeleGroup.divisor_placeIdele, hx]
  rfl

/-- The Abel divisor of a degree-one point is the difference of its Artin
Frobenius and the Frobenius of the degree-one base point. -/
theorem divisorClassZeroArtinEquiv_abel (m : Modulus k K) (v w : Place k K)
    (hv : m v = 0) (hw : m w = 0) (hvdeg : v.deg = 1) (hwdeg : w.deg = 1) :
    (divisorClassZeroArtinEquiv m
        (Multiplicative.ofAdd (m.classAbel w hw hwdeg v))).val =
      arithmeticRayFrobenius m v hv / arithmeticRayFrobenius m w hw := by
  let u (z : Place k K) : z.adicCompletionˣ :=
    RestrictedProduct.DiscreteValuation.chosenLocalOrderSection z.adicCompletion
      (z.heightOneSpectrum.valuedAdicCompletion_surjective K) 1
  have hu (z : Place k K) : (IdeleGroup.localOrder z (u z)).toAdd = 1 :=
    RestrictedProduct.DiscreteValuation.localOrder_chosenLocalOrderSection _ _ 1
  let b (z : Place k K) := ideleToRayClass m (IdeleGroup.placeIdele z (u z))
  have hb (z : Place k K) : (degree m (b z)).toAdd = z.deg := by
    change (IdeleGroup.degree (IdeleGroup.placeIdele z (u z))).toAdd = z.deg
    rw [IdeleGroup.degree_placeIdele, hu, one_mul]
  have ha : b v / b w ∈ (degree m).ker := by
    change degree m (b v / b w) = 1
    apply Multiplicative.ext
    rw [map_div, toAdd_div, hb, hb, hvdeg, hwdeg]
    rfl
  let a : (degree m).ker := ⟨b v / b w, ha⟩
  have hclass :
      (divisorRayClassDegreeZeroEquiv m a).toAdd = m.classAbel w hw hwdeg v := by
    apply m.includeZero_injective
    rw [divisorRayClassDegreeZeroEquiv_include]
    change (divisorRayClassEquiv m (b v / b w)).toAdd = _
    rw [map_div, toAdd_div, divisorRayClassEquiv_placeIdele m v hv (u v) (hu v),
      divisorRayClassEquiv_placeIdele m w hw (u w) (hu w), toAdd_ofAdd, toAdd_ofAdd,
      m.classAbel_of_away w hw hwdeg v hv]
    let q := QuotientAddGroup.mk' (m.principal.addSubgroupOf m.divAway)
    let d := m.normalizeAway w hw hwdeg (m.awayPoint v hv)
    change q (m.awayPoint v hv) - q (m.awayPoint w hw) = q ⟨d.val, d.property.1⟩
    rw [← map_sub]
    apply congrArg q
    apply Subtype.ext
    change Finsupp.single v 1 - Finsupp.single w 1 =
      Finsupp.single v 1 - Divisor.degree (Finsupp.single v 1) • Finsupp.single w 1
    rw [Divisor.degree_single, hvdeg, Nat.cast_one, mul_one, one_zsmul]
  have hclass' :
      divisorRayClassDegreeZeroEquiv m a = Multiplicative.ofAdd (m.classAbel w hw hwdeg v) :=
    Multiplicative.ext hclass
  rw [← hclass']
  change (rayClassDegreeZeroArtinEquiv m
    ((divisorRayClassDegreeZeroEquiv m).symm (divisorRayClassDegreeZeroEquiv m a))).val = _
  rw [MulEquiv.symm_apply_apply]
  change rayClassAbsoluteArtin m (b v / b w) = _
  rw [map_div]
  have hF (z : Place k K) (hz : m z = 0) :
      rayClassAbsoluteArtin m (b z) = arithmeticRayFrobenius m z hz := by
    change rayClassAbsoluteArtin m
      (QuotientGroup.mk' (rayClassSubgroup m) (IdeleClassGroup.mk
        (IdeleGroup.placeIdele z (u z)))) = _
    rw [rayClassAbsoluteArtin_mk, arithmeticRayFrobenius_eq_artin_of_order_one m z hz (u z) (hu z)]
  rw [hF v hv, hF w hw]

section Transfer

variable {L : Type*} [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
  [FiniteDimensional K L] [IsGalois K L] [HasPrincipalDivisors k L]
  [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L]

/-- Injectivity of ray-class pullback implies injectivity of the arithmetic
transfer on each degree fibre. Differences of points of a fibre come from
actual degree-zero ray classes. -/
theorem nativeRayTransfer_injOn_degreeFiber
    (i : L →ₐ[K] SeparableClosure K) (m : Modulus k K) (hm : ∀ v, m v ≤ 1)
    (hinj : Function.Injective (rayClassBaseChange (L := L) m)) (z : ZHatMul) :
    Set.InjOn (nativeRayTransferOfEmbedding K L i k m hm)
      {x | rayAbelianDegree m x = z} := by
  intro a ha b hb hab
  have hdegree : a / b ∈ (rayAbelianDegree m).ker := by
    change rayAbelianDegree m a = z at ha
    change rayAbelianDegree m b = z at hb
    change rayAbelianDegree m (a / b) = 1
    rw [map_div, ha, hb, div_self']
  let δ : (rayAbelianDegree m).ker := ⟨a / b, hdegree⟩
  obtain ⟨d, hd⟩ := (rayClassDegreeZeroArtinEquiv m).surjective δ
  have hd' : rayClassAbsoluteArtin m d.val = a / b :=
    congrArg Subtype.val hd
  have h := rayClassBaseChange_artin i m hm d.val
  rw [hd', map_div, hab, div_self'] at h
  have hbchange : rayClassBaseChange (L := L) m d.val = 1 :=
    (injective_iff_map_eq_one _).mp (rayClassAbsoluteArtin_injective _) _ h
  have hone : d.val = 1 := (injective_iff_map_eq_one _).mp hinj _ hbchange
  rw [hone, map_one] at hd'
  exact div_eq_one.mp hd'.symm

/-- For a nonempty reduced modulus, arithmetic transfer through an
unramified finite Galois extension is injective on every degree fibre. -/
theorem nativeRayTransfer_injOn_degreeFiber_of_ne_zero [∀ v : Place k L, v.FiniteResidue]
    (i : L →ₐ[K] SeparableClosure K) (m : Modulus k K) (hm : ∀ v, m v ≤ 1)
    (hpos : m ≠ 0) (he : ∀ w : Place k L, w.ramificationIndex K = 1)
    (z : ZHatMul) :
    Set.InjOn (nativeRayTransferOfEmbedding K L i k m hm)
      {x | rayAbelianDegree m x = z} :=
  nativeRayTransfer_injOn_degreeFiber i m hm
    (rayClassBaseChange_injective_of_ne_zero m hpos he) z

/-- For an unramified extension whose Galois group acts as the full
Galois group of the extended constants, transfer is injective on each degree
fibre, including at empty modulus. -/
theorem nativeRayTransfer_injOn_degreeFiber_of_fullConstants
    [∀ v : Place k L, v.FiniteResidue]
    {b : Type*} [Field b] [Algebra k b] [Algebra b L] [IsScalarTower k b L]
    [FiniteDimensional k b] [HasPrincipalDivisors b L]
    (ρ : (L ≃ₐ[K] L) ≃* (b ≃ₐ[k] b))
    (hρ : ∀ (σ : L ≃ₐ[K] L) (c : b), σ (algebraMap b L c) = algebraMap b L (ρ σ c))
    (hC : ConstantsAreBase b L) (he : ∀ w : Place k L, w.ramificationIndex K = 1)
    (i : L →ₐ[K] SeparableClosure K) (m : Modulus k K) (hm : ∀ v, m v ≤ 1) (z : ZHatMul) :
    Set.InjOn (nativeRayTransferOfEmbedding K L i k m hm)
      {x | rayAbelianDegree m x = z} := by
  apply nativeRayTransfer_injOn_degreeFiber i m hm _ z
  by_cases h : m = 0
  · subst m
    exact rayClassBaseChange_zero_injective_of_fullConstants ρ hρ hC he
  · exact rayClassBaseChange_injective_of_ne_zero m h he

end Transfer

end FunctionField.RayClass
