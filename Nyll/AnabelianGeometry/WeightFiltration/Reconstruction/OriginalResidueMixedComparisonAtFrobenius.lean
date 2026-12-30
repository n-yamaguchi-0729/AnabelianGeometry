/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedMixedGeometricSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalSpecializationFrobeniusData
public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-! # Joint specialization at the same original residue Frobenius -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.ProC ProCGroups.Generation ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

variable (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
  {X Y : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
  [ConnectedSpace (Limits.pullback (Spec.algebraMap k K) f : Scheme)]
  [ConnectedSpace (Limits.pullback (Spec.algebraMap k K) g : Scheme)]
  {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k K) f)
  (y : Spec (.of Λ) ⟶ Limits.pullback (Spec.algebraMap k K) g)
  (p : ℕ) [Fact p.Prime] (sigma : Set ℕ)

local notation "GX" => π₁ᵉᵗ(x)
local notation "GY" => π₁ᵉᵗ(y)
local notation "P" => arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd (Spec.algebraMap k K) f)
local notation "Q" => arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd (Spec.algebraMap k K) g)
local notation "M[" T "]" => MixedAbelianProSigma.Quotient (G := T) sigma
local notation "Ab[" T "]" => TopologicalAbelianization T
local notation "a[" T "]" => TopologicalAbelianization.map (MixedAbelianProSigma.mk (G := T) sigma)

variable {T T' U U' : Type 1} [Group T] [Group T'] [Group U] [Group U']
  [TopologicalSpace T] [TopologicalSpace T'] [TopologicalSpace U] [TopologicalSpace U']
  [IsTopologicalGroup T] [IsTopologicalGroup T'] [IsTopologicalGroup U] [IsTopologicalGroup U']
  [CompactSpace T] [CompactSpace T'] [CompactSpace U] [CompactSpace U']
  [T2Space T] [T2Space T'] [T2Space U] [T2Space U']
  [TotallyDisconnectedSpace T] [TotallyDisconnectedSpace T']
  [TotallyDisconnectedSpace U] [TotallyDisconnectedSpace U']

/-- Apply the two-curve specialization theorem to the original residue
arithmetic groups at their selected points. Both native lifts carry the
same inverse Frobenius in the actual residue Galois group. -/
theorem exists_originalResidueMixedComparison_of_nativeFrobenius
    {I : Type} [Monoid I] (l : I →* Gal(K/k))
    (c : AbelianProPQuotient p GX ≃ₜ* AbelianProPQuotient p T)
    (d : AbelianProPQuotient p GY ≃ₜ* AbelianProPQuotient p T')
    (s : M[GX] →ₜ* M[U]) (t : M[GY] →ₜ* M[U'])
    (hs : Function.Surjective s) (ht : Function.Surjective t)
    (hc : FiniteSpecializationFactorCriterion s) (hd : FiniteSpecializationFactorCriterion t)
    (f₁ : Ab[GX] →ₜ* Ab[U]) (f₂ : Ab[GY] →ₜ* Ab[U'])
    (hsq : (TopologicalAbelianization.map s).comp (a[GX]) = (a[U]).comp f₁)
    (htq : (TopologicalAbelianization.map t).comp (a[GY]) = (a[U']).comp f₂)
    (hk₁ : f₁.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ) Ab[GX])
    (hk₂ : f₂.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ) Ab[GY]) :
    let _ : TotallyDisconnectedSpace Ab[U] :=
      totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator U)
        (Subgroup.isClosed_closedCommutator U)
    let _ : TotallyDisconnectedSpace Ab[U'] :=
      totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator U')
        (Subgroup.isClosed_closedCommutator U')
    let ρ := (geometricPrimaryGaloisRepresentation k K f x p c).comp l
    let τ := (geometricPrimaryGaloisRepresentation k K g y p d).comp l
    (∀ z : GX, primaryQuotientMap p f₁ (AbelianProPQuotient.mk p GX z) = 1 ↔
      inertiaTorsionFreeProjection p ρ (Additive.ofMul (c (AbelianProPQuotient.mk p GX z))) = 0) →
    (∀ z : GY, primaryQuotientMap p f₂ (AbelianProPQuotient.mk p GY z) = 1 ↔
      inertiaTorsionFreeProjection p τ (Additive.ofMul (d (AbelianProPQuotient.mk p GY z))) = 0) →
    let π := P
    let π' := Q
    ∀ (Φ : ArithmeticQuotient sigma π.ker ≃ₜ* ArithmeticQuotient sigma π'.ker)
      (hΦ : ∀ z, arithmeticProjection sigma π' (Φ z) = arithmeticProjection sigma π z),
    let AP := geometricMixedArithmeticKernelEquiv k K f x sigma
    let AQ := geometricMixedArithmeticKernelEquiv k K g y sigma
    ∀ (kₛ κ : Type) [Field kₛ] [Fintype kₛ] [Field κ] [Algebra kₛ κ]
      [IsAlgClosed κ] [IsAlgClosure kₛ κ] [IsSepClosure kₛ κ]
      {C₁ C₂ X₁ X₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂] [IsIntegral X₁] [IsIntegral X₂]
      (c₁ : C₁ ⟶ Spec (.of kₛ)) (c₂ : C₂ ⟶ Spec (.of kₛ))
      [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
      [GeometricallyIntegral c₁]
      (j₁ : X₁ ⟶ C₁) (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
      {Λ₁ Λ₂ : Type} [Field Λ₁] [Field Λ₂] [IsSepClosed Λ₁] [IsSepClosed Λ₂]
      (xₛ : Spec (.of Λ₁) ⟶ X₁) (yₛ : Spec (.of Λ₂) ⟶ X₂),
    let π₁ := tameArithmeticProjection kₛ κ c₁ j₁ xₛ
    let π₂ := tameArithmeticProjection kₛ κ c₂ j₂ yₛ
    let q₁ := arithmeticProjection sigma π₁
    let q₂ := arithmeticProjection sigma π₂
    ∀ (e₁ : U ≃ₜ* π₁.ker) (e₂ : U' ≃ₜ* π₂.ker),
    let J₁ := (MixedAbelianProSigma.congr sigma e₁).trans (arithmeticGeometricKernelEquiv sigma π₁)
    let J₂ := (MixedAbelianProSigma.congr sigma e₂).trans (arithmeticGeometricKernelEquiv sigma π₂)
    Subgroup.center M[U] = ⊥ → Subgroup.center M[U'] = ⊥ →
    ∀ (a₁ : ArithmeticQuotient sigma π.ker) (a₂ : ArithmeticQuotient sigma π'.ker),
    arithmeticProjection sigma π a₁ = arithmeticProjection sigma π' a₂ →
    ∀ (b₁ : ArithmeticQuotient sigma π₁.ker) (b₂ : ArithmeticQuotient sigma π₂.ker),
    let γ := (FiniteField.frobeniusAlgEquivOfAlgebraic kₛ κ)⁻¹
    q₁ b₁ = γ → q₂ b₂ = γ →
    ∀ (d₁ : MulAut M[GX]) (d₂ : MulAut M[GY]),
      (∀ z, AP (d₁ z) = MulAut.conjNormal a₁ (AP z)) →
      (∀ z, AQ (d₂ z) = MulAut.conjNormal a₂ (AQ z)) →
      (∀ z, J₁ (s (d₁ z)) = MulAut.conjNormal b₁ (J₁ (s z))) →
      (∀ z, J₂ (t (d₂ z)) = MulAut.conjNormal b₂ (J₂ (t z))) →
      ∃ (R : OverQuotientEquiv q₁.toMonoidHom q₂.toMonoidHom)
        (V : M[U] ≃ₜ* M[U']) (A : Ab[U] ≃ₜ* Ab[U']),
        (∀ z : M[U], R.val (J₁ z : ArithmeticQuotient sigma π₁.ker) =
          (J₂ (V z) : ArithmeticQuotient sigma π₂.ker)) ∧
        (∀ z : Ab[U], TopologicalAbelianization.congr V (a[U] z) = a[U'] (A z)) ∧
        (∀ z : Ab[GX], A (f₁ z) = f₂ (geometricAbelianEquivOfMixed k K f g x y sigma Φ hΦ z)) := by
  intro hDisc₁ hDisc₂ ρ τ hρ hτ π π' Φ hΦ AP AQ kₛ κ hk hfin hκ hAlgebra hClosed hAlg hSep
    C₁ C₂ X₁ X₂ hC₁ hC₂ hX₁ hX₂ c₁ c₂ hc₁ hc₂ hGeo₁ j₁ j₂ hj₁ hj₂
    Λ₁ Λ₂ hF₁ hF₂ hSep₁ hSep₂ xₛ yₛ π₁ π₂ q₁ q₂ e₁ e₂ J₁ J₂ hCenter₁ hCenter₂
    a₁ a₂ ha b₁ b₂ γ hb₁ hb₂ d₁ d₂ ha₁ ha₂ hAct₁ hAct₂
  have : Surjective (j₁ ≫ c₁) :=
    ⟨fun z => ⟨Nonempty.some inferInstance, Subsingleton.elim _ z⟩⟩
  have : GeometricallyIntegral (j₁ ≫ c₁) := GeometricallyIntegral.comp_of_isOpenImmersion j₁ c₁
  have : GeometricallyConnected (j₁ ≫ c₁) :=
    AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible (j₁ ≫ c₁)
  have hπ₁ : Function.Surjective π₁ := by
    intro δ
    obtain ⟨w, hw⟩ := arithmeticFundamentalGroupHom_surjective kₛ κ (j₁ ≫ c₁) xₛ δ
    exact ⟨tameProjection c₁ j₁ xₛ w,
      (tameArithmeticProjection_apply_projection kₛ κ c₁ j₁ xₛ w).trans hw⟩
  have hq₁ : Function.Surjective q₁ := by
    intro δ
    obtain ⟨w, hw⟩ := hπ₁ δ
    exact ⟨arithmeticMk sigma π₁.ker w, (arithmeticProjection_apply_mk sigma π₁ w).trans hw⟩
  have hz₁ : Subgroup.center q₁.ker = ⊥ := center_eq_bot_of_nativeResidueKernel sigma π₁ e₁ hCenter₁
  have hz₂ : Subgroup.center q₂.ker = ⊥ := center_eq_bot_of_nativeResidueKernel sigma π₂ e₂ hCenter₂
  have hγ : TopologicallyGenerates ({γ} : Set Gal(κ/kₛ)) :=
    finiteField_inverseFrobenius_topologicallyGenerates kₛ κ
  exact exists_arithmeticMixedSpecialization_of_marked_inertia k K f g x y p sigma
    l c d s t hs ht hc hd f₁ f₂ hsq htq hk₁ hk₂ hρ hτ Φ hΦ
    q₁ q₂ hq₁ hz₁ hz₂ J₁ J₂ a₁ a₂ ha b₁ b₂ γ hγ hb₁ hb₂ d₁ d₂ ha₁ ha₂ hAct₁ hAct₂

end AnabelianGeometry.WeightFiltration
