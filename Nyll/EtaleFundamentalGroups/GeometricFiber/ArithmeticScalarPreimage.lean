/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.PreimageRangeComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticExactSequence
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFieldExtensionPointedConjugacy
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps

/-! # Arithmetic fundamental groups over a common separable closure -/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry.FiniteEtale

universe u

private theorem range_le_pointedFundamentalGroupHom_of_factorization
    {X Y Z : Scheme.{u}} (m : Z ⟶ X) (i : Z ⟶ Y) (j : Y ⟶ X) (hij : i ≫ j = m)
    {Ω : Type u} [Field Ω] (z : Spec (.of Ω) ⟶ Z) :
    (fundamentalGroupHom m z).toMonoidHom.range ≤
      (pointedFundamentalGroupHom j (z ≫ i) (z ≫ m)
        ((Category.assoc z i j).trans (congrArg (z ≫ ·) hij))).toMonoidHom.range := by
  rintro _ ⟨v, rfl⟩
  refine ⟨fundamentalGroupHom i z v, ?_⟩
  exact (pointedFundamentalGroupHom_apply j (z ≫ i) (z ≫ m) _
    (fundamentalGroupHom i z v)).trans (fundamentalGroupHom_comp_of_eq i j m hij.symm z _ v)

private theorem pointedFundamentalGroupHom_injective
    {X Y : Scheme.{u}} (j : Y ⟶ X) {Ω : Type u} [Field Ω]
    (y : Spec (.of Ω) ⟶ Y) (x : Spec (.of Ω) ⟶ X) (h : y ≫ j = x)
    (hj : Function.Injective (fundamentalGroupHom j y)) :
    Function.Injective (pointedFundamentalGroupHom j y x h) := by
  subst x
  exact hj

private theorem arithmeticPreimageEquiv_of_alignedKernel
    (K H L : Type u) [Field K] [Field H] [Field L]
    [Algebra K H] [Algebra H L] [Algebra K L] [IsScalarTower K H L]
    [IsSepClosure K L] [IsSepClosure H L]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of K)) (c : Y ⟶ Spec (.of H))
    [GeometricallyConnected f] [GeometricallyConnected c]
    (j : Y ⟶ X) (hj : j ≫ f = c ≫ ξ K H)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ Y) (x : Spec (.of Ω) ⟶ X) (hpoint : y ≫ j = x) :
    let q := arithmeticFundamentalGroupHom K L f x
    let p := arithmeticFundamentalGroupHom H L c y
    let F := pointedFundamentalGroupHom j y x hpoint
    let r : Gal(L/H) →* Gal(L/K) := AlgEquiv.restrictScalarsHom K
    Function.Injective F → q.toMonoidHom.ker ≤ F.toMonoidHom.range →
    ∃ (E : π₁ᵉᵗ(y) ≃ₜ* r.range.comap q.toMonoidHom) (g : π₁ᵉᵗ(x)),
      (∀ z, (E z).val = g * F z * g⁻¹) ∧ (∀ z, q (E z).val = r (p z)) := by
  intro q p F r hF hker₀
  obtain ⟨α, hα⟩ :=
    arithmeticFundamentalGroupHom_fieldExtension_pointed_conjugate K H L f c j hj y x hpoint
  obtain ⟨g, hg⟩ := arithmeticFundamentalGroupHom_surjective K L f x α
  let C : π₁ᵉᵗ(x) →ₜ* π₁ᵉᵗ(x) :=
    ⟨(MulAut.conj g).toMonoidHom, (continuous_const.mul continuous_id).mul continuous_const⟩
  let F' := C.comp F
  have hcomm (z : π₁ᵉᵗ(y)) : q (F' z) = r (p z) := by
    change q (g * F z * g⁻¹) = r (p z)
    rw [map_mul, map_mul, map_inv]
    change q g = α at hg
    rw [hg]
    exact (hα z).symm
  have hker : q.toMonoidHom.ker ≤ F'.toMonoidHom.range := by
    intro z hz
    have hz' : q z = 1 := hz
    have hz₀ : g⁻¹ * z * g ∈ q.toMonoidHom.ker := by
      change q (g⁻¹ * z * g) = 1
      rw [map_mul, map_mul, map_inv, hz', mul_one, inv_mul_cancel]
    obtain ⟨w, hw⟩ := hker₀ hz₀
    refine ⟨w, ?_⟩
    change g * F w * g⁻¹ = z
    have hw' : F w = g⁻¹ * z * g := hw
    rw [hw', ← mul_assoc g, mul_inv_cancel_left, mul_inv_cancel_right]
  have hF' : Function.Injective F' := (MulAut.conj g).injective.comp hF
  let E := ProCGroups.continuousMulEquiv_preimage_range_of_ker_le F' p.toMonoidHom q.toMonoidHom r
    hF' (arithmeticFundamentalGroupHom_surjective H L c y) hker hcomm
  exact ⟨E, g, fun _ => rfl, hcomm⟩

section

variable (K H L : Type u) [Field K] [Field H] [Field L]
  [Algebra K H] [Algebra H L] [Algebra K L] [IsScalarTower K H L]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of K))

/-- The projection from `X_L` to `X_H` in the actual scalar tower. -/
def separableConstantPullbackMap : Limits.pullback (ξ K L) f ⟶ Limits.pullback (ξ K H) f :=
  pullback.lift (pullback.fst (ξ K L) f ≫ ξ H L) (pullback.snd (ξ K L) f) (by
    rw [Category.assoc, fieldGeometricPoint_comp K H L]
    exact pullback.condition)

/-- Projection to the original scheme is unchanged by passing via `X_H`. -/
theorem separableConstantPullbackMap_snd :
    separableConstantPullbackMap K H L f ≫ pullback.snd (ξ K H) f =
      pullback.snd (ξ K L) f :=
  pullback.lift_snd _ _ _

variable [CompactSpace X] [QuasiSeparatedSpace X] [GeometricallyConnected f]
  [IsSepClosure K L] [IsSepClosure H L]

/-- After extension to any intermediate field with the same separable closure,
the arithmetic fundamental group is continuously isomorphic to the literal
preimage of scalar restriction. The comparison comes from the native
projection and a conjugation aligning the original arithmetic markings. -/
theorem exists_arithmeticScalarPreimageEquiv
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (η : Spec (.of Ω) ⟶ Limits.pullback (ξ K L) f) :
    let i := separableConstantPullbackMap K H L f
    let j := pullback.snd (ξ K H) f
    let t := pullback.snd (ξ K L) f
    let y := η ≫ i
    let x := η ≫ t
    let hpoint : y ≫ j = x :=
      (Category.assoc η i j).trans (congrArg (η ≫ ·) (separableConstantPullbackMap_snd K H L f))
    let F := pointedFundamentalGroupHom j y x hpoint
    let q := arithmeticFundamentalGroupHom K L f x
    let p := arithmeticFundamentalGroupHom H L (pullback.fst (ξ K H) f) y
    let r : Gal(L/H) →* Gal(L/K) := AlgEquiv.restrictScalarsHom K
    ∃ (E : π₁ᵉᵗ(y) ≃ₜ* r.range.comap q.toMonoidHom) (g : π₁ᵉᵗ(x)),
      (∀ z, (E z).val = g * F z * g⁻¹) ∧ (∀ z, q (E z).val = r (p z)) := by
  intro i j t y x hpoint F q p r
  let c := pullback.fst (ξ K H) f
  have hc : GeometricallyConnected c := inferInstance
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton f
  have : ConnectedSpace ↑(Limits.pullback (ξ K H) f) :=
    GeometricallyConnected.connectedSpace_of_subsingleton c
  have : ConnectedSpace ↑(Limits.pullback (ξ K L) f) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (pullback.fst (ξ K L) f)
  have : Algebra.IsSeparable K H := Algebra.isSeparable_tower_bot_of_isSeparable K H L
  have hF : Function.Injective F := by
    have hi : Function.Injective (fundamentalGroupHom j y) :=
      fundamentalGroupHom_injective_of_separable_constant_extension K H X f y
    exact pointedFundamentalGroupHom_injective j y x hpoint hi
  have hker : q.toMonoidHom.ker = (fundamentalGroupHom t η).toMonoidHom.range :=
    (arithmetic_exactSequence_of_isSepClosure K L X f η).2.2
  have hgeom : (fundamentalGroupHom t η).toMonoidHom.range ≤ F.toMonoidHom.range :=
    range_le_pointedFundamentalGroupHom_of_factorization t i j
      (separableConstantPullbackMap_snd K H L f) η
  exact arithmeticPreimageEquiv_of_alignedKernel K H L f c j pullback.condition.symm y x hpoint
    hF (hker.le.trans hgeom)

end

end AlgebraicGeometry.FiniteEtale
