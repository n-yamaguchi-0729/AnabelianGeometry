module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryCharacterTransport
public import Nyll.EtaleFundamentalGroups.Cohomology.FrobeniusKernelCharacters
public import Nyll.EtaleFundamentalGroups.Cohomology.RationalH1Comparison

/-!
# Actual Frobenius on the geometric tame arithmetic kernel

The scheme cohomology action is compared with conjugation on the native
arithmetic tame group. At any invertible coefficient prime, the comparison
is induced by the original restriction to tame covers.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.FiniteEtale
open AlgebraicCurve
open EtaleCohomology.Classical EtaleFundamentalGroups EtaleFundamentalGroups.Cohomology
open EtaleCohomology (finiteFieldFrobeniusRationalEllAdicCohomology)
open EtaleFundamentalGroups.Tame ProCGroups ProCGroups.Abelian TopologicalSpace
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

section TameFrobenius

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
  [CompactSpace U] [QuasiSeparatedSpace U]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  [ConnectedSpace ↑(pullback (Spec.algebraMap k κ) (j ≫ c))]
  (xi : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k κ) (j ≫ c))

local notation "b" => Spec.algebraMap k κ
local notation "x₀" => xi ≫ pullback.snd b (j ≫ c)
local notation "πe" => arithmeticFundamentalGroupHom k κ (j ≫ c) x₀
local notation "πt" => tameArithmeticProjection k κ c j x₀

/-- The actual geometric H¹ comparison with rationalized characters of the
original tame arithmetic kernel. -/
def tameArithmeticRationalCharacterEquiv (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : k)) :
    let _overU : U.Over (Spec (.of k)) := ⟨j ≫ c⟩
    let D := (πt).toMonoidHom.ker
    let _moduleD := padicCharacterModule p D
    rationalEllAdicCohomology p (pullback (j ≫ c) b) 1 ≃ₗ[ℚ_[p]]
      TensorProduct ℤ_[p] ℚ_[p] (Additive (D →ₜ* Multiplicative ℤ_[p])) := by
  intro _overU D _moduleD
  let _connectedU : ConnectedSpace ↑(pullback b (U ↘ Spec (.of k))) := by
    change ConnectedSpace ↑(pullback b (j ≫ c))
    infer_instance
  let A := (πe).toMonoidHom.ker
  let _moduleA := padicCharacterModule p A
  let Q := tameArithmeticGeometricPrimaryEquiv k κ c j x₀ p hp
  let E := (primaryPadicCharacterEquiv p Q.symm).baseChange ℤ_[p] ℚ_[p] _ _
  exact (rationalConstantFieldKernelCharacterEquiv k κ U xi p).trans E

/-- The geometric character comparison evaluates on the original geometric
representatives and their native tame images. -/
theorem tameArithmeticRationalCharacterEquiv_eval_mk
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : k)) (d : π₁ᵉᵗ(xi))
    (a : rationalEllAdicCohomology p (pullback (j ≫ c) b) 1) :
    let D := (πt).toMonoidHom.ker
    let _moduleD := padicCharacterModule p D
    let s := pullbackSymmetry b (j ≫ c)
    primaryCharacterEvaluation p (AbelianProPQuotient.mk p D
      (geometricTameArithmeticProjection k κ c j xi d))
        (tameArithmeticRationalCharacterEquiv k κ c j xi p hp a) =
      ((rationalEllAdicH1CharacterEquiv xi p
        (rationalEllAdicCohomologyPullback p s.hom 1 a)).toMul d).toAdd := by
  intro D _moduleD s
  let _overU : U.Over (Spec (.of k)) := ⟨j ≫ c⟩
  let _connectedU : ConnectedSpace ↑(pullback b (U ↘ Spec (.of k))) := by
    change ConnectedSpace ↑(pullback b (j ≫ c))
    infer_instance
  let A := (πe).toMonoidHom.ker
  let _moduleA := padicCharacterModule p A
  let q := geometricFundamentalGroupKernelEquiv k κ U (j ≫ c) xi
  let Q := tameArithmeticGeometricPrimaryEquiv k κ c j x₀ p hp
  let I := rationalConstantFieldKernelCharacterEquiv k κ U xi p
  let E := (primaryPadicCharacterEquiv p Q.symm).baseChange ℤ_[p] ℚ_[p] _ _
  have hQ : Q (AbelianProPQuotient.mk p A (q d)) =
      AbelianProPQuotient.mk p D (geometricTameArithmeticProjection k κ c j xi d) :=
    tameArithmeticGeometricPrimaryEquiv_apply_mk k κ c j x₀ p hp (q d)
  rw [← hQ]
  change primaryCharacterEvaluation p (Q (AbelianProPQuotient.mk p A (q d))) (E (I a)) = _
  have heval := LinearMap.congr_fun (primaryCharacterEvaluation_transport p Q.symm
    (Q (AbelianProPQuotient.mk p A (q d)))) (I a)
  change primaryCharacterEvaluation p (Q (AbelianProPQuotient.mk p A (q d))) (E (I a)) =
    primaryCharacterEvaluation p (Q.symm (Q (AbelianProPQuotient.mk p A (q d)))) (I a) at heval
  rw [Q.symm_apply_apply] at heval
  rw [heval]
  let ev : rationalPadicCharacters xi p →ₗ[ℚ_[p]] ℚ_[p] :=
    { toFun := fun χ => (χ.toMul d).toAdd
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : (primaryCharacterEvaluation p (AbelianProPQuotient.mk p A (q d))).comp
      (rationalEllAdicH1GroupCharacterEquiv xi p q).toLinearMap =
        ev.comp (rationalEllAdicH1CharacterEquiv xi p).toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro t z
    change primaryCharacterEvaluation p (AbelianProPQuotient.mk p A (q d))
      (t ⊗ₜ[ℤ_[p]] ellAdicH1GroupCharacterEquiv xi p q z) =
        ((rationalCharacterTensorEquiv xi p
          (t ⊗ₜ[ℤ_[p]] ellAdicH1PadicCharacterLinearEquiv xi p z)).toMul d).toAdd
    rw [primaryCharacterEvaluation_tmul, AbelianProPQuotient.liftPadic_apply_mk,
      ellAdicH1GroupCharacterEquiv_apply, q.symm_apply_apply,
      rationalCharacterTensorEquiv_tmul]; rfl
  change primaryCharacterEvaluation p (AbelianProPQuotient.mk p A (q d))
    (rationalConstantFieldKernelCharacterEquiv k κ U xi p a) = _
  exact (congrArg (primaryCharacterEvaluation p (AbelianProPQuotient.mk p A (q d)))
    (rationalConstantFieldKernelCharacterEquiv_apply k κ U xi p a)).trans
      (LinearMap.congr_fun h (rationalEllAdicCohomologyPullback p s.hom 1 a))

section FrobeniusLift

variable [Fintype k] [IsNormalIntegral U] [Algebra U.functionField Ω]
  [IsSepClosure U.functionField Ω]
  [Algebra k U.functionField] [Algebra k Ω] [IsScalarTower k U.functionField Ω]
  [Algebra κ Ω] [IsScalarTower k κ Ω]

/-- On an original curve over a finite field, geometric Frobenius on rational
H¹ is pullback by a tame arithmetic Frobenius lift on characters of the
native geometric kernel. The prime need only be invertible in the field. -/
theorem exists_tameArithmetic_frobeniusCharacterEquiv
    (hX : x₀ = U.genericExtensionMorphism Ω)
    (hκ : xi ≫ pullback.fst b (j ≫ c) = Spec.algebraMap κ Ω)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : k)) :
    let _overU : U.Over (Spec (.of k)) := ⟨j ≫ c⟩
    let D := (πt).toMonoidHom.ker
    let _moduleD := padicCharacterModule p D
    let V := rationalEllAdicCohomology p (pullback (j ≫ c) b) 1
    let E := tameArithmeticRationalCharacterEquiv k κ c j xi p hp
    ∃ g : π₁ᵗ(c, j, x₀),
      πt g = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ∧
      ∀ a : V, E (finiteFieldFrobeniusRationalEllAdicCohomology k κ U p 1 a) =
        ((padicCharacterPullback p (ContinuousMonoidHom.ofClass
          (Subgroup.conjNormalContinuousMulEquiv D g))).baseChange ℚ_[p]) (E a) := by
  intro _overU D _moduleD V Et
  let _connectedU : ConnectedSpace ↑(pullback b (U ↘ Spec (.of k))) := by
    change ConnectedSpace ↑(pullback b (j ≫ c))
    infer_instance
  let s := U.fromSpecStalk (genericPoint U)
  let : IsDominant s := AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint U
  let : QuasiCompact s := ⟨fun O _ _ => (Set.toFinite (s ⁻¹' O)).isCompact⟩
  obtain ⟨g, hg, hF⟩ := exists_arithmeticFrobenius_characterComparison
    k κ U.functionField Ω U s xi p hX hκ
  let A := (πe).toMonoidHom.ker
  let _moduleA := padicCharacterModule p A
  let gt := tameProjection c j x₀ g
  let f := ContinuousMonoidHom.ofClass (Subgroup.conjNormalContinuousMulEquiv A g)
  let ft := ContinuousMonoidHom.ofClass (Subgroup.conjNormalContinuousMulEquiv D gt)
  let Q := tameArithmeticGeometricPrimaryEquiv k κ c j x₀ p hp
  let I := rationalConstantFieldKernelCharacterEquiv k κ U xi p
  let J := primaryPadicCharacterEquiv p Q.symm
  let E := J.baseChange ℤ_[p] ℚ_[p] _ _
  have hQ (a : AbelianProPQuotient p D) :
      Q.symm (AbelianProPQuotient.map p ft a) = AbelianProPQuotient.map p f (Q.symm a) := by
    apply Q.injective
    rw [Q.apply_symm_apply]
    have h := tameArithmeticGeometricPrimaryEquiv_conjugation k κ c j x₀ p hp g (Q.symm a)
    change Q (AbelianProPQuotient.map p f (Q.symm a)) =
      AbelianProPQuotient.map p ft (Q (Q.symm a)) at h
    rw [Q.apply_symm_apply] at h
    exact h.symm
  have hJ := primaryPadicCharacterEquiv_naturality p Q.symm ft f hQ
  have hE : E.toLinearMap.comp ((padicCharacterPullback p f).baseChange ℚ_[p]) =
      ((padicCharacterPullback p ft).baseChange ℚ_[p]).comp E.toLinearMap := by
    have h := congrArg (LinearMap.baseChange ℚ_[p]) hJ
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h
    exact h
  refine ⟨gt, (tameArithmeticProjection_apply_projection k κ c j x₀ g).trans hg, ?_⟩
  intro a
  change E (I (finiteFieldFrobeniusRationalEllAdicCohomology k κ U p 1 a)) =
    ((padicCharacterPullback p ft).baseChange ℚ_[p]) (E (I a))
  have hFa := hF a
  change I (finiteFieldFrobeniusRationalEllAdicCohomology k κ U p 1 a) =
    ((padicCharacterPullback p f).baseChange ℚ_[p]) (I a) at hFa
  rw [hFa]
  exact LinearMap.congr_fun hE (I a)

end FrobeniusLift

end TameFrobenius

end AnabelianGeometry.WeightFiltration
