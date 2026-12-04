/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.DivisorRayClassComparison
public import Nyll.AlgebraicCurves.Divisors.Principal.PrincipalHom
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayBaseChange
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Extension.GaloisDescent
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.EmbeddedArtinTransfer
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-! # Pullback of ray classes and their modulus divisors -/

@[expose] public section

noncomputable section

open AlgebraicCurve LocalClassFieldTheory
open scoped AlgebraicCurve.Place WithZero

namespace FunctionField.RayClass

variable {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L] [HasPrincipalDivisors k K] [HasPrincipalDivisors k L]

/-- Base change of ideles induces pullback of ray classes with reindexed modulus. -/
def rayClassBaseChange (m : Modulus k K) : RayClassGroup m →*
    RayClassGroup (reindexAlongPlaces L m) :=
  QuotientGroup.map (rayClassSubgroup m) (rayClassSubgroup (reindexAlongPlaces L m))
    (IdeleClassGroup.baseChange (k := k) (K := K) (L := L)) (by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨IdeleGroup.baseChange a, baseChange_mem_congruence m a ha,
        (IdeleClassGroup.baseChange_mk a).symm⟩)

theorem rayClassBaseChange_idele (m : Modulus k K) (a : IdeleGroup k K) :
    rayClassBaseChange (L := L) m (ideleToRayClass m a) =
      ideleToRayClass (reindexAlongPlaces L m) (IdeleGroup.baseChange a) := by
  change QuotientGroup.mk' (rayClassSubgroup (reindexAlongPlaces L m))
    (IdeleClassGroup.baseChange (L := L) (IdeleClassGroup.mk a)) = _
  rw [IdeleClassGroup.baseChange_mk]
  rfl

variable (L) in
/-- The usual ramification-weighted divisor pullback stays away from the
reindexed modulus. -/
def pullbackDivAway (m : Modulus k K) :
    m.divAway →+ (reindexAlongPlaces L m).divAway :=
  ((Divisor.pullback L).domRestrict m.divAway).codRestrict _ (by
    intro D w hw
    change Divisor.pullback L D.val w = 0
    rw [Divisor.pullback_apply, D.property (w.restrict K) hw, mul_zero])

omit [HasPrincipalDivisors k K] [HasPrincipalDivisors k L] in
private theorem boundaryCongruence_baseChange (m : Modulus k K)
    (a : boundaryCongruenceIdeles m) :
    IdeleGroup.baseChange (L := L) a.val ∈
      boundaryCongruenceIdeles (reindexAlongPlaces L m) := by
  intro w hw
  exact localBaseChange_mem_higherUnit w _ _ (a.property (w.restrict K) hw)

section Divisor

variable [Finite k]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L]

variable (L) in
/-- Pullback on the divisor class group with modulus. The representative
formula identifies this map with pullback of ordinary divisors. -/
def divisorClassBaseChange (m : Modulus k K) :
    Multiplicative m.ClassGroup →* Multiplicative (reindexAlongPlaces L m).ClassGroup :=
  (divisorRayClassEquiv (reindexAlongPlaces L m)).toMonoidHom.comp
    ((rayClassBaseChange m).comp (divisorRayClassEquiv m).symm.toMonoidHom)

theorem divisorClassBaseChange_mk (m : Modulus k K) (D : m.divAway) :
    divisorClassBaseChange L m (Multiplicative.ofAdd (QuotientAddGroup.mk D)) =
      Multiplicative.ofAdd (QuotientAddGroup.mk (pullbackDivAway L m D)) := by
  obtain ⟨a, ha⟩ := boundaryCongruenceDivisor_surjective m (Multiplicative.ofAdd D)
  let b : boundaryCongruenceIdeles (reindexAlongPlaces L m) :=
    ⟨IdeleGroup.baseChange a.val, boundaryCongruence_baseChange m a⟩
  have hclass : divisorRayClassEquiv m (ideleToRayClass m a.val) =
      Multiplicative.ofAdd (QuotientAddGroup.mk D) := by
    rw [divisorRayClassEquiv_boundary, ha]
    rfl
  rw [← hclass]
  change divisorRayClassEquiv (reindexAlongPlaces L m)
    (rayClassBaseChange m ((divisorRayClassEquiv m).symm
      (divisorRayClassEquiv m (ideleToRayClass m a.val)))) = _
  rw [MulEquiv.symm_apply_apply, rayClassBaseChange_idele]
  change divisorRayClassEquiv (reindexAlongPlaces L m)
    (ideleToRayClass (reindexAlongPlaces L m) b.val) = _
  rw [divisorRayClassEquiv_boundary]
  apply congrArg Multiplicative.ofAdd
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  change (IdeleGroup.divisor (IdeleGroup.baseChange a.val)).toAdd = Divisor.pullback L D.val
  rw [IdeleGroup.divisor_baseChange]
  change Divisor.pullback L (boundaryCongruenceDivisor m a).toAdd.val =
    Divisor.pullback L D.val
  exact congrArg (fun E : Multiplicative m.divAway => Divisor.pullback L E.toAdd.val) ha

/-- The original embedded Galois transfer commutes with ray class pullback. -/
theorem rayClassBaseChange_artin [IsGalois K L]
    (i : L →ₐ[K] SeparableClosure K) (m : Modulus k K) (hm : ∀ v, m v ≤ 1)
    (r : RayClassGroup m) :
    rayClassAbsoluteArtin (reindexAlongPlaces L m) (rayClassBaseChange (L := L) m r) =
    nativeRayTransferOfEmbedding K L i k m hm
      (rayClassAbsoluteArtin m r) := by
  obtain ⟨a, rfl⟩ := boundaryCongruence_rayClass_surjective m r
  change rayClassAbsoluteArtin (reindexAlongPlaces L m)
    (rayClassBaseChange (L := L) m (ideleToRayClass m a.val)) = _
  rw [rayClassBaseChange_idele]
  have h := restrictedProductAbsoluteArtin_baseChange_transferOfEmbedding K L i k m hm
    (ideleToRayRestrictedProduct m a.val)
  rw [restrictedRayBaseChange_idele, restrictedProductAbsoluteArtin_idele,
    restrictedProductAbsoluteArtin_idele] at h
  exact h

/-- The Artin image of the pullback of a divisor class is the transfer of its
Artin image. -/
theorem divisorClassBaseChange_artin [IsGalois K L]
    (i : L →ₐ[K] SeparableClosure K) (m : Modulus k K) (hm : ∀ v, m v ≤ 1)
    (D : Multiplicative m.ClassGroup) :
    rayClassAbsoluteArtin (reindexAlongPlaces L m) ((divisorRayClassEquiv
      (reindexAlongPlaces L m)).symm (divisorClassBaseChange L m D)) =
    nativeRayTransferOfEmbedding K L i k m hm
      (rayClassAbsoluteArtin m ((divisorRayClassEquiv m).symm D)) := by
  change rayClassAbsoluteArtin (reindexAlongPlaces L m)
    ((divisorRayClassEquiv (reindexAlongPlaces L m)).symm
      (divisorRayClassEquiv (reindexAlongPlaces L m)
        (rayClassBaseChange (L := L) m ((divisorRayClassEquiv m).symm D)))) = _
  rw [MulEquiv.symm_apply_apply, rayClassBaseChange_artin i m hm]

end Divisor

section Descent

variable [IsGalois K L]

omit [HasPrincipalDivisors k K] [HasPrincipalDivisors k L] in
private theorem smul_mem_reindexed_congruence (m : Modulus k K) (σ : L ≃ₐ[K] L)
    {a : IdeleGroup k L} (ha : a ∈ congruenceSubgroup (reindexAlongPlaces L m)) :
    SemilinearAut.ofAlgAut (σ.restrictScalars k) • a ∈
      congruenceSubgroup (reindexAlongPlaces L m) := by
  let g := SemilinearAut.ofAlgAut (σ.restrictScalars k)
  intro w
  let v := g⁻¹ • w
  have hv : v.restrict K = w.restrict K := Place.restrict_ofAlgAut_smul σ.symm w
  have h := ha v
  change a v ∈ localHigherUnitGroup v (m (v.restrict K)) at h
  rw [hv] at h
  change (g • a) w ∈ localHigherUnitGroup w (m (w.restrict K))
  rw [IdeleGroup.smul_apply]
  by_cases hn : m (w.restrict K) = 0
  · rw [hn, localHigherUnitGroup_zero] at h ⊢
    exact (IdeleGroup.localAction_mem_localUnits g w _).mpr h
  · rw [localHigherUnitGroup_iff_valuation_sub_one_le _ _ (Nat.pos_of_ne_zero hn)] at h ⊢
    let e := placeCompletionRingEquiv g⁻¹ w
    change Valued.v (e.symm (a v : v.adicCompletion) - 1) ≤ _
    rw [← e.symm.map_one, ← e.symm.map_sub]
    have he := valued_placeCompletionRingEquiv g⁻¹ w (e.symm ((a v : v.adicCompletion) - 1))
    change Valued.v (e (e.symm _)) = Valued.v (e.symm _) at he
    rw [e.apply_symm_apply] at he
    rwa [← he]

omit [HasPrincipalDivisors k K] [HasPrincipalDivisors k L] in
private theorem baseChange_mem_congruence_iff_of_unramified (m : Modulus k K)
    (he : ∀ w : Place k L, w.ramificationIndex K = 1) (a : IdeleGroup k K) :
    IdeleGroup.baseChange (L := L) a ∈ congruenceSubgroup (reindexAlongPlaces L m) ↔
      a ∈ congruenceSubgroup m := by
  refine ⟨?_, baseChange_mem_congruence m a⟩
  intro ha v
  obtain ⟨w, hw⟩ := Place.exists_restrict_eq (M := L) v
  exact hw ▸ (localBaseChange_mem_higherUnit_iff_of_unramified w (he w)
    (m (w.restrict K)) (a (w.restrict K))).mp (ha w)

private theorem rayClass_trivial_of_fixed_principal (m : Modulus k K)
    (he : ∀ w : Place k L, w.ramificationIndex K = 1)
    (a : IdeleGroup k K) (x : Lˣ)
    (hx : IdeleGroup.baseChange (L := L) a / IdeleGroup.principalIdele k L x ∈
      congruenceSubgroup (reindexAlongPlaces L m))
    (hfixed : ∀ σ : L ≃ₐ[K] L, σ (x : L) = x) :
    ideleToRayClass m a = 1 := by
  obtain ⟨z, hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (x : L)).mpr hfixed
  have hz0 : z ≠ 0 := by
    intro h
    apply x.ne_zero
    rw [← hz, h, map_zero]
  let u := Units.mk0 z hz0
  have hu : Units.map (algebraMap K L) u = x := Units.ext hz
  apply (ideleToRayClass_eq_one_iff m a).mpr
  refine ⟨u, (baseChange_mem_congruence_iff_of_unramified m he _).mp ?_⟩
  rw [map_div, IdeleGroup.baseChange_principalIdele, hu]
  exact hx

/-- Ray classes with nonempty modulus inject under an everywhere unramified
finite Galois extension. Congruence at the boundary forces the generating
function of a trivialized class to be invariant under the Galois action. -/
theorem rayClassBaseChange_injective_of_ne_zero [∀ v : Place k L, v.FiniteResidue]
    (m : Modulus k K) (hm : m ≠ 0) (he : ∀ w : Place k L, w.ramificationIndex K = 1) :
    Function.Injective (rayClassBaseChange (L := L) m) := by
  apply (injective_iff_map_eq_one _).mpr
  intro r hr
  obtain ⟨a, rfl⟩ := (QuotientGroup.mk'_surjective (rayClassSubgroup m)).comp
    (IdeleClassGroup.mk_surjective (k := k) (K := K)) r
  change rayClassBaseChange (L := L) m (ideleToRayClass m a) = 1 at hr
  change ideleToRayClass m a = 1
  rw [rayClassBaseChange_idele] at hr
  let n := reindexAlongPlaces L m
  let b := IdeleGroup.baseChange (L := L) a
  obtain ⟨x, hx⟩ := (ideleToRayClass_eq_one_iff n b).mp hr
  have hfixed (σ : L ≃ₐ[K] L) : σ (x : L) = x := by
    let g := SemilinearAut.ofAlgAut (σ.restrictScalars k)
    let y := Units.mapEquiv (SemilinearAut.toRingAut g).toMulEquiv x
    have h := smul_mem_reindexed_congruence m σ hx
    change g • (b / IdeleGroup.principalIdele k L x) ∈ congruenceSubgroup n at h
    rw [smul_div', IdeleGroup.algAut_smul_baseChange, IdeleGroup.smul_principalIdele] at h
    have hratio := (congruenceSubgroup n).div_mem hx h
    change (b / IdeleGroup.principalIdele k L x) /
      (b / IdeleGroup.principalIdele k L y) ∈ congruenceSubgroup n at hratio
    have hrel : (b / IdeleGroup.principalIdele k L x) /
        (b / IdeleGroup.principalIdele k L y) = IdeleGroup.principalIdele k L (y / x) := by
      rw [map_div, div_div_div_cancel_left]
    rw [hrel] at hratio
    have hyx := div_eq_one.mp
      (principalIdele_eq_one_of_mem_congruence n (reindexAlongPlaces_ne_zero m hm) _ hratio)
    exact congrArg Units.val hyx
  exact rayClass_trivial_of_fixed_principal m he a x hx hfixed

section ConstantExtension

variable {b : Type*} [Field b] [Algebra k b] [Algebra b L] [IsScalarTower k b L]
  [FiniteDimensional k b] [HasPrincipalDivisors b L]

/-- At empty modulus, the obstruction to a fixed generating function is a
cocycle of constant units. For a constant extension the Galois action is the
full constant-field action, so Hilbert 90 makes the generator descend. -/
theorem rayClassBaseChange_zero_injective_of_fullConstants
    (ρ : (L ≃ₐ[K] L) ≃* (b ≃ₐ[k] b))
    (hρ : ∀ (σ : L ≃ₐ[K] L) (c : b), σ (algebraMap b L c) = algebraMap b L (ρ σ c))
    (hC : ConstantsAreBase b L) (he : ∀ w : Place k L, w.ramificationIndex K = 1) :
    Function.Injective (rayClassBaseChange (L := L) (0 : Modulus k K)) := by
  classical
  let m : Modulus k K := 0
  let n := reindexAlongPlaces L m
  have hn (v : Place k L) : n v = 0 := rfl
  apply (injective_iff_map_eq_one _).mpr
  intro r hr
  obtain ⟨a, rfl⟩ := (QuotientGroup.mk'_surjective (rayClassSubgroup m)).comp
    (IdeleClassGroup.mk_surjective (k := k) (K := K)) r
  change rayClassBaseChange (L := L) m (ideleToRayClass m a) = 1 at hr
  change ideleToRayClass m a = 1
  rw [rayClassBaseChange_idele] at hr
  let A := IdeleGroup.baseChange (L := L) a
  obtain ⟨x, hx⟩ := (ideleToRayClass_eq_one_iff n A).mp hr
  let ι : bˣ →* Lˣ := Units.map (algebraMap b L).toMonoidHom
  have hι (σ : L ≃ₐ[K] L) (c : bˣ) : σ • ι c = ι (ρ σ • c) := by
    apply Units.ext
    exact hρ σ c
  have hprincipal (σ : L ≃ₐ[K] L) :
      IdeleGroup.principalIdele k L (σ • x / x) ∈ congruenceSubgroup n := by
    let g := SemilinearAut.ofAlgAut (σ.restrictScalars k)
    have h := smul_mem_reindexed_congruence m σ hx
    change g • (A / IdeleGroup.principalIdele k L x) ∈ congruenceSubgroup n at h
    rw [smul_div', IdeleGroup.algAut_smul_baseChange, IdeleGroup.smul_principalIdele] at h
    have hratio := (congruenceSubgroup n).div_mem hx h
    change (A / IdeleGroup.principalIdele k L x) /
      (A / IdeleGroup.principalIdele k L (σ • x)) ∈ congruenceSubgroup n at hratio
    rw [div_div_div_cancel_left, ← map_div] at hratio
    exact hratio
  have hc (σ : L ≃ₐ[K] L) : ∃ c : bˣ, ι c = σ • x / x := by
    apply (Divisor.principalHom_eq_zero_iff hC (Additive.ofMul (σ • x / x))).mp
    ext w
    rw [Divisor.principalHom_apply]
    let v := w.forgetConstants (K := k)
    have h := hprincipal σ v
    change (IdeleGroup.principalIdele k L (σ • x / x)) v ∈ localHigherUnitGroup v (n v) at h
    rw [hn, localHigherUnitGroup_zero] at h
    have ho := (IdeleGroup.localOrder_eq_zero_iff v _).mpr h
    exact (IdeleGroup.localOrder_algebraMap v (σ • x / x)).symm.trans ho
  let f (τ : b ≃ₐ[k] b) := (hc (ρ.symm τ)).choose
  have hf (τ : b ≃ₐ[k] b) : ι (f τ) = ρ.symm τ • x / x :=
    (hc (ρ.symm τ)).choose_spec
  have hιinj : Function.Injective ι := Units.map_injective (algebraMap b L).injective
  have hcocycle : groupCohomology.IsMulCocycle₁ f := by
    intro τ γ
    apply hιinj
    have hsmul : ι (τ • f γ) = ρ.symm τ • ι (f γ) := by
      rw [hι, ρ.apply_symm_apply]
    rw [map_mul, hsmul, hf, hf, hf, map_mul,
      mul_smul, smul_div', div_mul_div_cancel]
  obtain ⟨c, hc⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hcocycle
  let y := x / ι c
  have hy (σ : L ≃ₐ[K] L) : σ • y = y := by
    have h := congrArg ι (hc (ρ σ))
    rw [map_div, ← hι, hf, ρ.symm_apply_apply] at h
    change σ • (x / ι c) = x / ι c
    rw [smul_div']
    exact div_eq_div_iff_mul_eq_mul.mpr
      ((div_eq_div_iff_mul_eq_mul.mp h).symm.trans (mul_comm _ _))
  have hconst : IdeleGroup.principalIdele k L (ι c) ∈ congruenceSubgroup n := by
    intro v
    rw [hn, localHigherUnitGroup_zero]
    apply (IdeleGroup.localOrder_eq_zero_iff v _).mp
    change (IdeleGroup.localOrder v (Units.map (algebraMap L v.adicCompletion) (ι c))).toAdd = 0
    rw [IdeleGroup.localOrder_algebraMap]
    exact (v.extendConstants b).ord_algebraMap (c : b)
  apply rayClass_trivial_of_fixed_principal m he a y _ (fun σ => congrArg Units.val (hy σ))
  change A / IdeleGroup.principalIdele k L (x / ι c) ∈ congruenceSubgroup n
  rw [map_div, div_div_eq_mul_div, mul_comm A (IdeleGroup.principalIdele k L (ι c)),
    mul_div_assoc]
  exact (congruenceSubgroup n).mul_mem hconst hx

end ConstantExtension

end Descent

end FunctionField.RayClass
