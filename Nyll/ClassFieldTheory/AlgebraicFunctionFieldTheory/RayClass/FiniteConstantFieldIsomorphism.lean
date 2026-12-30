/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FieldIsomorphismFrobenius
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FiniteConstantRayReindex
public import Nyll.AlgebraicCurves.FunctionFields.Constants.FiniteConstantRestriction
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Finiteness.Cardinality

/-! # Native ray maps under isomorphisms of finite constant fields -/

@[expose] public section

universe u v w

noncomputable section

open AlgebraicCurve LocalClassFieldTheory ProCGroups.Abelian

namespace FunctionField

namespace RayClass

section FiniteCoefficientChange

universe u₀ u₁ u₂ u₃ u₄

variable {k : Type u₀} {E₁ : Type u₁} {E₂ : Type u₂}
  {K : Type u₃} {F : Type u₄}
  [Field k] [Finite k] [Field E₁] [Finite E₁] [Field E₂] [Finite E₂]
  [Field K] [Field F]
  [Algebra k E₁] [Algebra k E₂] [Algebra k K] [Algebra k F]
  [Algebra E₁ K] [Algebra E₂ F]
  [IsScalarTower k E₁ K] [IsScalarTower k E₂ F]
  [Algebra.IsIntegral k E₁] [Algebra.IsIntegral k E₂]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
  [Algebra (RatFunc E₁) K] [IsScalarTower E₁ (RatFunc E₁) K] [FunctionField E₁ K]
  [Algebra (RatFunc E₂) F] [IsScalarTower E₂ (RatFunc E₂) F] [FunctionField E₂ F]
  [HasPrincipalDivisors k K] [HasPrincipalDivisors k F]
  [HasPrincipalDivisors E₁ K] [HasPrincipalDivisors E₂ F]

/-- A field isomorphism over common finite constants induces the unique
original native ray map, with its literal closure conjugation and all
interior Frobenius values. The larger finite coefficient fields may be
acted on semilinearly; no identity action on them is required. -/
theorem existsUnique_nativeRayHom_of_fieldIso_over_finite_constants
    (τ : K ≃ₐ[k] F) (v : Place E₁ K ≃ Place E₂ F)
    (hv : ∀ P, (v P).toValuationSubring =
      P.toValuationSubring.comap τ.symm.toRingHom)
    (m : Modulus E₁ K) (n : Modulus E₂ F)
    (hm : ∀ P, m P ≤ 1) (hn : ∀ Q, n Q ≤ 1)
    (hmod : ∀ P, n (v P) = m P)
    (a : SeparableClosure K ≃+* SeparableClosure F)
    (ha : ∀ x : K, a (algebraMap K (SeparableClosure K) x) =
      algebraMap F (SeparableClosure F) (τ x)) :
    ∃! ρ : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) →ₜ*
        (localAbsoluteAbelianProfinite F ⧸ artinRaySubgroup n),
      (∀ z : localAbsoluteAbelianProfinite K,
        ρ (QuotientGroup.mk' (artinRaySubgroup m) z) =
          QuotientGroup.mk' (artinRaySubgroup n)
            (nativeFieldIsoAbelianEquiv τ.toRingEquiv a ha z)) ∧
      ∀ (P : Place E₁ K) (hP : m P = 0),
        ρ (arithmeticRayFrobenius m P hP) =
          arithmeticRayFrobenius n (v P) ((hmod P).trans hP) := by
  let m₀ := modulusForgetConstants k E₁ K m
  let n₀ := modulusForgetConstants k E₂ F n
  have hm₀ : ∀ P, m₀ P ≤ 1 := modulusForgetConstants_reduced k E₁ K m hm
  have hplace (P : Place E₁ K) :
      fieldIsoPlaceRestrict τ ((v P).forgetConstants (K := k)) =
        P.forgetConstants (K := k) := by
    apply Place.ext
    rw [fieldIsoPlaceRestrict_toValuationSubring,
      Place.forgetConstants_toValuationSubring, hv,
      Place.forgetConstants_toValuationSubring]
    apply ValuationSubring.ext
    intro x
    change τ.symm (τ x) ∈ P.toValuationSubring ↔ x ∈ P.toValuationSubring
    rw [τ.symm_apply_apply]
  have hmod₀ : fieldIsoRayModulus τ m₀ = n₀ := by
    apply Finsupp.ext
    intro Q
    let P := v.symm (Q.extendConstants E₂)
    have hQ : (v P).forgetConstants (K := k) = Q := by
      change (v (v.symm (Q.extendConstants E₂))).forgetConstants (K := k) = Q
      rw [v.apply_symm_apply]
      exact Place.ext rfl
    have hP : (fieldIsoPlaceRestrict τ Q).extendConstants E₁ = P := by
      apply Place.ext
      have h := congrArg Place.toValuationSubring (hplace P)
      rw [hQ] at h
      exact h
    rw [fieldIsoRayModulus_apply, modulusForgetConstants_apply,
      modulusForgetConstants_apply, hP]
    exact (hmod P).symm.trans (congrArg n (v.apply_symm_apply (Q.extendConstants E₂)))
  let f₀ := fieldIsoNativeRayHom τ m₀ n₀ hm₀ hmod₀ a ha
  have hsource : artinRaySubgroup m₀ = artinRaySubgroup m :=
    artinRaySubgroup_modulusForgetConstants k E₁ K m hm
  have htarget : artinRaySubgroup n₀ = artinRaySubgroup n :=
    artinRaySubgroup_modulusForgetConstants k E₂ F n hn
  let δ := nativeFieldIsoAbelianEquiv τ.toRingEquiv a ha
  have hmem : artinRaySubgroup m ≤ (artinRaySubgroup n).comap δ.toMonoidHom := by
    intro z hz
    have hz₀ : z ∈ artinRaySubgroup m₀ := by rwa [hsource]
    have h := congrArg f₀ ((QuotientGroup.eq_one_iff z).mpr hz₀)
    change fieldIsoNativeRayHom τ m₀ n₀ hm₀ hmod₀ a ha
        (QuotientGroup.mk' (artinRaySubgroup m₀) z) =
      fieldIsoNativeRayHom τ m₀ n₀ hm₀ hmod₀ a ha 1 at h
    rw [fieldIsoNativeRayHom_mk, map_one] at h
    have h' := (QuotientGroup.eq_one_iff (δ z)).mp h
    rwa [htarget] at h'
  let ρ : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) →ₜ*
      (localAbsoluteAbelianProfinite F ⧸ artinRaySubgroup n) :=
    { toMonoidHom := QuotientGroup.map (artinRaySubgroup m) (artinRaySubgroup n)
        δ.toMonoidHom hmem
      continuous_toFun := by
        rw [← (QuotientGroup.isOpenQuotientMap_mk
          (N := artinRaySubgroup m)).continuous_comp_iff]
        exact QuotientGroup.continuous_mk.comp δ.continuous_toFun }
  have hρ (z : localAbsoluteAbelianProfinite K) :
      ρ (QuotientGroup.mk' (artinRaySubgroup m) z) =
        QuotientGroup.mk' (artinRaySubgroup n) (δ z) := rfl
  have htransport (z : localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m₀) :
      ρ (rayForgetConstantsEquiv k E₁ K m hm z) =
        rayForgetConstantsEquiv k E₂ F n hn (f₀ z) := by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (artinRaySubgroup m₀) z
    rw [rayForgetConstantsEquiv_mk, hρ, fieldIsoNativeRayHom_mk,
      rayForgetConstantsEquiv_mk]
  refine ⟨ρ, ⟨hρ, ?_⟩, ?_⟩
  · intro P hP
    have hP₀ : m₀ (P.forgetConstants (K := k)) = 0 :=
      (modulusForgetConstants_forgetConstants k E₁ K m P).trans hP
    have hQ₀ : n₀ ((v P).forgetConstants (K := k)) = 0 :=
      (modulusForgetConstants_forgetConstants k E₂ F n (v P)).trans
        ((hmod P).trans hP)
    have hf : f₀ (arithmeticRayFrobenius m₀ (P.forgetConstants (K := k)) hP₀) =
        arithmeticRayFrobenius n₀ ((v P).forgetConstants (K := k)) hQ₀ := by
      have h := fieldIsoNativeRayHom_arithmeticFrobenius τ m₀ n₀ hm₀ hmod₀ a ha
        ((v P).forgetConstants (K := k)) (by rw [hplace P]; exact hP₀)
      simpa only [hplace P] using h
    calc
      ρ (arithmeticRayFrobenius m P hP) =
          ρ (rayForgetConstantsEquiv k E₁ K m hm
            (arithmeticRayFrobenius m₀ (P.forgetConstants (K := k)) hP₀)) :=
        congrArg ρ (rayForgetConstantsEquiv_arithmeticFrobenius k E₁ K m hm P hP).symm
      _ = rayForgetConstantsEquiv k E₂ F n hn
          (f₀ (arithmeticRayFrobenius m₀ (P.forgetConstants (K := k)) hP₀)) :=
        htransport _
      _ = rayForgetConstantsEquiv k E₂ F n hn
          (arithmeticRayFrobenius n₀ ((v P).forgetConstants (K := k)) hQ₀) :=
        congrArg (rayForgetConstantsEquiv k E₂ F n hn) hf
      _ = arithmeticRayFrobenius n (v P) ((hmod P).trans hP) :=
        rayForgetConstantsEquiv_arithmeticFrobenius k E₂ F n hn (v P) ((hmod P).trans hP)
  · intro ρ' hρ'
    apply ContinuousMonoidHom.ext
    intro z
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (artinRaySubgroup m) z
    exact (hρ'.1 z).trans (hρ z).symm

end FiniteCoefficientChange

section FiniteConstantField

variable {E : Type u} {K : Type v} {F : Type w}
  [Field E] [Finite E] [Field K] [Field F] [Algebra E K] [Algebra E F]
  [Algebra (RatFunc E) K] [IsScalarTower E (RatFunc E) K] [FunctionField E K]
  [Algebra (RatFunc E) F] [IsScalarTower E (RatFunc E) F] [FunctionField E F]
  [HasPrincipalDivisors E K] [HasPrincipalDivisors E F]

/-- Every actual field isomorphism with the original place and boundary
correspondence gives the original native ray map. Its coefficient action
may be any automorphism of the finite constants: the fixed prime field
and both rational presentations over it are constructed in the proof. -/
theorem existsUnique_nativeRayHom_of_finiteConstant_fieldEquiv
    (ψ : K ≃+* F) (v : Place E K ≃ Place E F)
    (hv : ∀ P, (v P).toValuationSubring =
      P.toValuationSubring.comap ψ.symm.toRingHom)
    (m : Modulus E K) (n : Modulus E F)
    (hm : ∀ P, m P ≤ 1) (hn : ∀ Q, n Q ≤ 1)
    (hmod : ∀ P, n (v P) = m P)
    (a : SeparableClosure K ≃+* SeparableClosure F)
    (ha : ∀ x : K, a (algebraMap K (SeparableClosure K) x) =
      algebraMap F (SeparableClosure F) (ψ x)) :
    ∃! ρ : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) →ₜ*
        (localAbsoluteAbelianProfinite F ⧸ artinRaySubgroup n),
      (∀ z : localAbsoluteAbelianProfinite K,
        ρ (QuotientGroup.mk' (artinRaySubgroup m) z) =
          QuotientGroup.mk' (artinRaySubgroup n)
            (nativeFieldIsoAbelianEquiv ψ a ha z)) ∧
      ∀ (P : Place E K) (hP : m P = 0),
        ρ (arithmeticRayFrobenius m P hP) =
          arithmeticRayFrobenius n (v P) ((hmod P).trans hP) := by
  let p := ringChar E
  let : Fact p.Prime := ⟨CharP.prime_ringChar E⟩
  let : Fintype E := Fintype.ofFinite E
  let : Algebra (ZMod p) E := ZMod.algebra E p
  let : Algebra (ZMod p) K := ((algebraMap E K).comp (algebraMap (ZMod p) E)).toAlgebra
  let : Algebra (ZMod p) F := ((algebraMap E F).comp (algebraMap (ZMod p) E)).toAlgebra
  have : IsScalarTower (ZMod p) E K := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (ZMod p) E F := IsScalarTower.of_algebraMap_eq' rfl
  let sourcePresentation :=
    _root_.FunctionField.finiteConstantRestrictionRatFuncAlgebra (ZMod p) E K
  let : Algebra (RatFunc (ZMod p)) K := sourcePresentation.val
  have : IsScalarTower (ZMod p) (RatFunc (ZMod p)) K := sourcePresentation.property.1
  have : FunctionField (ZMod p) K := sourcePresentation.property.2
  have : AlgebraicCurve.IsCurveOver (ZMod p) K := FunctionField.isCurveOver (ZMod p) K
  let targetPresentation :=
    _root_.FunctionField.finiteConstantRestrictionRatFuncAlgebra (ZMod p) E F
  let : Algebra (RatFunc (ZMod p)) F := targetPresentation.val
  have : IsScalarTower (ZMod p) (RatFunc (ZMod p)) F := targetPresentation.property.1
  have : FunctionField (ZMod p) F := targetPresentation.property.2
  have : AlgebraicCurve.IsCurveOver (ZMod p) F := FunctionField.isCurveOver (ZMod p) F
  let τ : K ≃ₐ[ZMod p] F :=
    AlgEquiv.ofCommutes ψ (fun z =>
        RingHom.congr_fun
          (Subsingleton.elim (ψ.toRingHom.comp (algebraMap (ZMod p) K))
            (algebraMap (ZMod p) F)) z)
  exact existsUnique_nativeRayHom_of_fieldIso_over_finite_constants
    τ v hv m n hm hn hmod a ha

end FiniteConstantField

end RayClass

end FunctionField
