module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FirstGeometricKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence
public import Nyll.ProCGroups.Topologies.MarkedEquivalenceTransport

/-!
# The original marked mixed map preserves the geometric Galois action

The existing first-quotient reconstruction and arithmetic homotopy sequence supply the
geometric abelianization. Conjugation in that same first quotient proves equivariance,
without assuming a lift to the full arithmetic group.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

section OneCurve

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
  {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  (f : X ⟶ Spec (.of k))
  [ConnectedSpace (pullback (Spec.algebraMap k κ) f : Scheme)]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k κ) f)

local notation "π" => arithmeticFundamentalGroupHom k κ f
  (x ≫ pullback.snd (Spec.algebraMap k κ) f)

/-- Every element of the original first quotient acts through the actual
arithmetic Galois action, using its unchanged arithmetic image. -/
theorem geometricAbelianFirstEquiv_lift_apply
    (g : ArithmeticFirstQuotient (π).toMonoidHom.ker)
    (a : TopologicalAbelianization (Aut (fiber x))) :
    geometricFirstKernelEquiv k κ X f x
        (geometricAbelianGaloisAction k κ X f x (arithmeticFirstProjection π g) a) =
      MulAut.conjNormal g (geometricFirstKernelEquiv k κ X f x a) := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticFirstKernel (π).toMonoidHom.ker) g
  exact geometricFirstKernelEquiv_galoisAction k κ X f x γ a

end OneCurve

section TwoCurves

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
  {X₁ X₂ : Scheme.{u}}
  [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂]
  (f₁ : X₁ ⟶ Spec (.of k)) (f₂ : X₂ ⟶ Spec (.of k))
  [ConnectedSpace (pullback (Spec.algebraMap k κ) f₁ : Scheme)]
  [ConnectedSpace (pullback (Spec.algebraMap k κ) f₂ : Scheme)]
  {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (x₁ : Spec (.of Ω₁) ⟶ pullback (Spec.algebraMap k κ) f₁)
  (x₂ : Spec (.of Ω₂) ⟶ pullback (Spec.algebraMap k κ) f₂)
  (sigma : Set ℕ)

local notation "π₁" => arithmeticFundamentalGroupHom k κ f₁
  (x₁ ≫ pullback.snd (Spec.algebraMap k κ) f₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ f₂
  (x₂ ≫ pullback.snd (Spec.algebraMap k κ) f₂)

local notation "A₁" => geometricFirstKernelEquiv k κ X₁ f₁ x₁
local notation "A₂" => geometricFirstKernelEquiv k κ X₂ f₂ x₂

/-- The geometric abelian isomorphism induced by the specified marked mixed
map; every factor is the actual quotient or homotopy comparison. The actual
arithmetic projections are shared before elaborating their quotient carriers. -/
def geometricAbelianEquivOfMixed :
    let p₁ := π₁
    let p₂ := π₂
    (e : ArithmeticQuotient sigma p₁.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma p₂.toMonoidHom.ker) →
    (∀ z, arithmeticProjection sigma p₂ (e z) = arithmeticProjection sigma p₁ z) →
    TopologicalAbelianization (Aut (fiber x₁)) ≃ₜ*
      TopologicalAbelianization (Aut (fiber x₂)) := by
  intro p₁ p₂ e he
  let F := firstEquivOfMarked sigma p₁ p₂ e he
  let E₁ := A₁
  let E₂ := A₂
  let EK := ProCGroups.kernelContinuousMulEquiv F
    (arithmeticFirstProjection p₁).toMonoidHom
    (arithmeticFirstProjection p₂).toMonoidHom
    (firstEquivOfMarked_over_base sigma p₁ p₂ e he)
  exact ContinuousMulEquiv.transportAcrossEquivs E₁ E₂ EK

/-- The constructed geometric map retains the same first-quotient map. -/
theorem geometricAbelianEquivOfMixed_first :
    let p₁ := π₁
    let p₂ := π₂
    ∀ (e : ArithmeticQuotient sigma p₁.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma p₂.toMonoidHom.ker)
      (he : ∀ z, arithmeticProjection sigma p₂ (e z) = arithmeticProjection sigma p₁ z)
      (a : TopologicalAbelianization (Aut (fiber x₁))),
      (A₂ (geometricAbelianEquivOfMixed k κ f₁ f₂ x₁ x₂ sigma e he a) :
          ArithmeticFirstQuotient p₂.toMonoidHom.ker) =
        firstEquivOfMarked sigma p₁ p₂ e he
          (A₁ a : ArithmeticFirstQuotient p₁.toMonoidHom.ker) := by
  intro p₁ p₂ e he a
  let F := firstEquivOfMarked sigma p₁ p₂ e he
  let EK := ProCGroups.kernelContinuousMulEquiv F
    (arithmeticFirstProjection p₁).toMonoidHom
    (arithmeticFirstProjection p₂).toMonoidHom
    (firstEquivOfMarked_over_base sigma p₁ p₂ e he)
  change (A₂ ((A₂).symm (EK (A₁ a))) : ArithmeticFirstQuotient p₂.toMonoidHom.ker) = _
  rw [(A₂).apply_symm_apply]
  rfl

/-- Equivariance is a consequence of the original marked mixed map. It is
not an additional condition on the induced geometric abelianization. -/
theorem geometricAbelianEquivOfMixed_equivariant :
    let p₁ := π₁
    let p₂ := π₂
    ∀ (e : ArithmeticQuotient sigma p₁.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma p₂.toMonoidHom.ker)
      (he : ∀ z, arithmeticProjection sigma p₂ (e z) = arithmeticProjection sigma p₁ z)
      (σ : κ ≃ₐ[k] κ) (a : TopologicalAbelianization (Aut (fiber x₁))),
      geometricAbelianEquivOfMixed k κ f₁ f₂ x₁ x₂ sigma e he
          (geometricAbelianGaloisAction k κ X₁ f₁ x₁ σ a) =
        geometricAbelianGaloisAction k κ X₂ f₂ x₂ σ
          (geometricAbelianEquivOfMixed k κ f₁ f₂ x₁ x₂ sigma e he a) := by
  intro p₁ p₂ e he σ a
  let F := firstEquivOfMarked sigma p₁ p₂ e he
  let E := geometricAbelianEquivOfMixed k κ f₁ f₂ x₁ x₂ sigma e he
  obtain ⟨g, hg⟩ := (arithmetic_exactSequence_of_isSepClosure k κ X₁ f₁ x₁).2.1 σ
  let q := arithmeticFirstMk p₁.toMonoidHom.ker g
  have hq : arithmeticFirstProjection p₁ q = σ := hg
  have hq' : arithmeticFirstProjection p₂ (F q) = σ :=
    (firstEquivOfMarked_over_base sigma p₁ p₂ e he q).trans hq
  apply (A₂).injective
  apply Subtype.ext
  have hs := geometricAbelianFirstEquiv_lift_apply k κ f₁ x₁ q a
  have ht := geometricAbelianFirstEquiv_lift_apply k κ f₂ x₂ (F q) (E a)
  rw [hq] at hs
  rw [hq'] at ht
  calc
    (A₂ (E (geometricAbelianGaloisAction k κ X₁ f₁ x₁ σ a)) :
        ArithmeticFirstQuotient p₂.toMonoidHom.ker) =
        F (A₁ (geometricAbelianGaloisAction k κ X₁ f₁ x₁ σ a)) :=
      geometricAbelianEquivOfMixed_first k κ f₁ f₂ x₁ x₂ sigma e he _
    _ = F (q * (A₁ a : ArithmeticFirstQuotient p₁.toMonoidHom.ker) * q⁻¹) :=
      congrArg (fun b => F b.val) hs
    _ = F q * F (A₁ a) * (F q)⁻¹ := by rw [map_mul, map_mul, map_inv]
    _ = F q * (A₂ (E a) : ArithmeticFirstQuotient p₂.toMonoidHom.ker) * (F q)⁻¹ := by
      rw [geometricAbelianEquivOfMixed_first k κ f₁ f₂ x₁ x₂ sigma e he a]
    _ = (A₂ (geometricAbelianGaloisAction k κ X₂ f₂ x₂ σ (E a)) :
        ArithmeticFirstQuotient p₂.toMonoidHom.ker) :=
      (congrArg Subtype.val ht).symm

end TwoCurves

end AnabelianGeometry.ArithmeticIsomorphisms
