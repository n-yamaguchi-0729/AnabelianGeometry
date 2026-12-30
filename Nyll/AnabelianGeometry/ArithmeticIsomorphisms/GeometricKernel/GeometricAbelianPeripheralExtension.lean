/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.RankTwoPeripheralArithmeticExtension
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.FullMetabelianAbelianAction

/-! # Arithmetic extension from the original geometric Galois action -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.FreeProC ProCGroups.FiniteStepSolvableQuotients CrowellExactSequence
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.ArithmeticIsomorphisms

private theorem equivariant_of_coefficient_comparison
    {A B C D G H Q : Type*} (a : A ≃ C) (b : B ≃ D) (e : A ≃ B)
    (p : G → Q) (q : H → Q) (ρ : Q → A → A) (τ : Q → B → B)
    (c : G → C → C) (d : H → D → D)
    (ha : ∀ g w, a (ρ (p g) w) = c g (a w))
    (hb : ∀ h w, b (τ (q h) w) = d h (b w))
    (he : ∀ σ w, e (ρ σ w) = τ σ (e w))
    (g : G) (h : H) (hgh : p g = q h) (z : C) :
    b (e (a.symm (c g z))) = d h (b (e (a.symm z))) := by
  obtain ⟨w, rfl⟩ := a.surjective z
  rw [← ha, a.symm_apply_apply, a.symm_apply_apply, he, hgh, hb]

variable (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
variable (X Y : Scheme) [CompactSpace X] [CompactSpace Y]
  [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y]
  (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
  [ConnectedSpace (pullback (specMap k K) f : Scheme)]
  [ConnectedSpace (pullback (specMap k K) g : Scheme)]
  {Ω₁ Ω₂ : Type} [Field Ω₁] [IsSepClosed Ω₁] [Field Ω₂] [IsSepClosed Ω₂]
  (x : Spec (.of Ω₁) ⟶ pullback (specMap k K) f)
  (y : Spec (.of Ω₂) ⟶ pullback (specMap k K) g)

local notation "p" => arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd (specMap k K) f)
local notation "q" => arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd (specMap k K) g)
local notation "P" => arithmeticMetabelianProjection p
local notation "Q" => arithmeticMetabelianProjection q

/-- An equivariant map on the original geometric abelianizations gives a comparison of
the literal retained arithmetic representations of the Galois action. -/
theorem geometricAbelianEquiv_conj_of_fullMetabelian
    (e : TopologicalAbelianization (π₁ᵉᵗ(x)) ≃ₜ* TopologicalAbelianization (π₁ᵉᵗ(y)))
    (he : ∀ σ z, e (geometricAbelianGaloisAction k K X f x σ z) =
      geometricAbelianGaloisAction k K Y g y σ (e z)) :
    let a := geometricMetabelianArithmeticKernelAbelianEquiv k K X f x
    let b := geometricMetabelianArithmeticKernelAbelianEquiv k K Y g y
    let v := (a.symm.trans e).trans b
    ∀ (s : ArithmeticMetabelianQuotient (p).toMonoidHom.ker)
      (t : ArithmeticMetabelianQuotient (q).toMonoidHom.ker), P s = Q t →
      ∀ z : TopologicalAbelianization (P).toMonoidHom.ker,
        v (TopologicalAbelianization.congr
          (Subgroup.conjNormalContinuousMulEquiv (P).toMonoidHom.ker s) z) =
        TopologicalAbelianization.congr
          (Subgroup.conjNormalContinuousMulEquiv (Q).toMonoidHom.ker t) (v z) := by
  intro a b v s t hst z
  exact equivariant_of_coefficient_comparison a.toEquiv b.toEquiv e.toEquiv P Q
    (fun σ => geometricAbelianGaloisAction k K X f x σ)
    (fun σ => geometricAbelianGaloisAction k K Y g y σ)
    (fun s => TopologicalAbelianization.congr
      (Subgroup.conjNormalContinuousMulEquiv (P).toMonoidHom.ker s))
    (fun t => TopologicalAbelianization.congr
      (Subgroup.conjNormalContinuousMulEquiv (Q).toMonoidHom.ker t))
    (geometricMetabelianArithmeticKernelAbelianEquiv_equivariant k K X f x)
    (geometricMetabelianArithmeticKernelAbelianEquiv_equivariant k K Y g y)
    he s t hst z

variable (D : EpimorphicallyFreeProCGroupOnConvergingSetData.{1, 1} FiniteGroupClass.allFinite)
variable (hr : Cardinal.mk D.basis = 2)

local notation "M" => MaxSolvQuot D.carrier 2
local notation "L" => rankTwoMaxSolvPeripheral D hr

/-- An equivariant original geometric abelian comparison gives an isomorphism of the
full arithmetic metabelian quotients once the two native peripheral markings are given. -/
theorem exists_arithmeticMetabelianEquiv_of_geometricAbelianEquiv
    (I : Subgroup (P).toMonoidHom.ker) (J : Subgroup (Q).toMonoidHom.ker)
    (m : M ≃ₜ* (P).toMonoidHom.ker) (n : M ≃ₜ* (Q).toMonoidHom.ker)
    (hm : (L).map m.toMulEquiv.toMonoidHom = I)
    (hn : (L).map n.toMulEquiv.toMonoidHom = J)
    (hI : ∀ σ, ∃ a, P a = σ ∧ I.map (MulAut.conjNormal a).toMonoidHom = I)
    (hJ : ∀ σ, ∃ b, Q b = σ ∧ J.map (MulAut.conjNormal b).toMonoidHom = J)
    (e : TopologicalAbelianization (π₁ᵉᵗ(x)) ≃ₜ* TopologicalAbelianization (π₁ᵉᵗ(y)))
    (he : ∀ σ z, e (geometricAbelianGaloisAction k K X f x σ z) =
      geometricAbelianGaloisAction k K Y g y σ (e z)) :
    Nonempty (OverQuotientEquiv (P).toMonoidHom (Q).toMonoidHom) := by
  let a := geometricMetabelianArithmeticKernelAbelianEquiv k K X f x
  let b := geometricMetabelianArithmeticKernelAbelianEquiv k K Y g y
  let v := (a.symm.trans e).trans b
  let : CompactSpace ((q).toMonoidHom.ker) :=
    (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace
  obtain ⟨_, _, _, E, _⟩ := exists_overQuotientEquiv_of_rankTwoPeripheralMarkings D hr
    P Q I J m n hm hn hI hJ v (geometricAbelianEquiv_conj_of_fullMetabelian k K X Y f g x y e he)
  exact ⟨E⟩

end AnabelianGeometry.ArithmeticIsomorphisms
