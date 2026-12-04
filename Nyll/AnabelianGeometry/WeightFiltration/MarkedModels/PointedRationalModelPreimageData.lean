module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.PointedRationalModelPreimage

/-!
# Retained comparison data at the actual pointed rational model

These data package the original representatives and the model comparison
together. Pairing the data then leaves the group operations entirely on
the retained groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open ProCGroups ProCGroups.ProC
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.FiniteField.ArithmeticSection

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- A model preimage comparison with its equality on specified representatives. -/
structure MarkedModelPreimageRepresentatives
    {P A Γ Δ V : Type*} [Group P] [TopologicalSpace P] [Group A] [TopologicalSpace A]
    [Group Γ] [TopologicalSpace Γ] [Group Δ]
    (p : P →ₜ* Γ) (a : A →* Δ) (H : Subgroup Γ) (i : Δ →* Γ)
    (modelRep : V → A) (originalRep : V → P) where
  /-- The comparison of the model with the original preimage. -/
  comparison : MarkedModelPreimage p a H i
  /-- Its exact evaluation on original representatives. -/
  onRepresentatives : ∀ z, (comparison.equiv (modelRep z)).val = originalRep z

/-- Comparing model representatives under the transported map is equivalent
to comparing the same original representatives under the original map. -/
theorem MarkedModelPreimageRepresentatives.transport_apply_eq_iff
    {P Q A B Γ Δ V W : Type*}
    [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
    [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    [Group Γ] [TopologicalSpace Γ] [Group Δ]
    (p : P →ₜ* Γ) (q : Q →ₜ* Γ) (H : Subgroup Γ)
    (a : A →* Δ) (b : B →* Δ) (i : Δ →* Γ) (hi : Function.Injective i)
    {m₁ : V → A} {m₂ : W → B} {n₁ : V → P} {n₂ : W → Q}
    (S : MarkedModelPreimageRepresentatives p a H i m₁ n₁)
    (T : MarkedModelPreimageRepresentatives q b H i m₂ n₂)
    (e : OverQuotientEquiv p.toMonoidHom q.toMonoidHom) (x : V) (y : W) :
    let eL := OverQuotientEquiv.transportThroughMarkedModels
      p q H a b i hi S.comparison T.comparison e
    eL.val (m₁ x) = m₂ y ↔ e.val (n₁ x) = n₂ y := by
  intro eL
  have h := OverQuotientEquiv.transportThroughMarkedModels_apply_eq_iff
    p q H a b i hi S.comparison T.comparison e (m₁ x) (m₂ y)
  exact h.trans (Iff.of_eq
    (congrArg₂ Eq (congrArg e.val (S.onRepresentatives x)) (T.onRepresentatives y)))

end AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

local instance compactPointedModelPreimageDataKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- The actual aligned one-model comparison packaged as data for pairing. -/
noncomputable def nativePointedRationalModelPreimageData
    (k κ : Type) [Field k] [Field κ] [IsSepClosed κ] [Algebra k κ] [IsSepClosure k κ]
    (E : IntermediateField k κ) [FiniteDimensional k E] [Infinite E] [hSepE : IsSepClosure E κ]
    [hFE : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    (p : ℕ) [Fact p.Prime]
    {X : Scheme} [hX : ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [hGeom : GeometricallyConnected f]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (s : Finset (Projectivization E (E × E)))
    [Algebra (originalFieldGeometricScheme E κ s).functionField Ω]
    (J : ((pullback f).obj (originalConstantFieldCover k E)).left ≅
      (rationalConfigurationOpen s : Scheme))
    (hJ : J.hom ≫ ((rationalConfigurationOpen s).ι ≫ π E 1) =
      Limits.pullback.fst (originalConstantFieldCover k E).hom f) :
    let q := arithmeticFundamentalGroupHom k κ f xi
    let x := arithmeticConstantFieldLift k E κ f xi
    let g := (rationalConfigurationOpen s).ι ≫ π E 1
    let y := rationalConfigurationArithmeticBasePoint E κ s Ω
    let qM := arithmeticFundamentalGroupHom E κ g y
    let G := nativeConstantCoverFixingGroup k κ E
    let I := constantCoverGroupEquivArithmeticPreimage k κ E f xi G rfl
    let r := nativeConstantCoverRestriction k κ E
    let D := nativeConstantCoverProPMetabelianData k κ E p f xi
      (hSepE := hSepE) (hFE := hFE) (hX := hX) (hGeom := hGeom)
    ∀ (hx : x ≫ J.hom = y),
      MarkedModelPreimageRepresentatives (arithmeticProPMetabelianProjection p q)
        (arithmeticProPMetabelianProjection p qM).toMonoidHom G.toSubgroup r.toMonoidHom
        (fun z => arithmeticProPMetabelianMk p qM (pointedFundamentalGroupHom J.hom x y hx z))
        (fun z => arithmeticProPMetabelianMk p q
          (D.full.correction * I z * D.full.correction⁻¹).val) := by
  intro q x g y qM G I r D hx
  let h := exists_nativePointedRationalModelPreimage k κ E p f xi s J hJ
    (hSepE := hSepE) (hFE := hFE) (hX := hX) (hGeom := hGeom) hx
  exact ⟨h.choose, h.choose_spec⟩

/-- The two aligned finite model comparisons, packaged together before
transporting either original marked map. -/
noncomputable def nativePointedRationalModelPairPreimages
    (k κ : Type) [Field k] [Field κ] [IsSepClosed κ] [Algebra k κ] [IsSepClosure k κ]
    (E : IntermediateField k κ) [FiniteDimensional k E] [Infinite E] [hSepE : IsSepClosure E κ]
    [hFE : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    (p : ℕ) [Fact p.Prime]
    {X₁ X₂ : Scheme} [hX₁ : ConnectedSpace X₁] [hX₂ : ConnectedSpace X₂]
    (f₁ : X₁ ⟶ Spec (.of k)) (f₂ : X₂ ⟶ Spec (.of k))
    [hGeom₁ : GeometricallyConnected f₁] [hGeom₂ : GeometricallyConnected f₂]
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (xi₁ : Spec (.of Ω₁) ⟶ X₁) (xi₂ : Spec (.of Ω₂) ⟶ X₂)
    (s₁ s₂ : Finset (Projectivization E (E × E)))
    [Algebra (originalFieldGeometricScheme E κ s₁).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme E κ s₂).functionField Ω₂]
    (J₁ : ((pullback f₁).obj (originalConstantFieldCover k E)).left ≅
      (rationalConfigurationOpen s₁ : Scheme))
    (J₂ : ((pullback f₂).obj (originalConstantFieldCover k E)).left ≅
      (rationalConfigurationOpen s₂ : Scheme))
    (hJ₁ : J₁.hom ≫ ((rationalConfigurationOpen s₁).ι ≫ π E 1) =
      Limits.pullback.fst (originalConstantFieldCover k E).hom f₁)
    (hJ₂ : J₂.hom ≫ ((rationalConfigurationOpen s₂).ι ≫ π E 1) =
      Limits.pullback.fst (originalConstantFieldCover k E).hom f₂)
    (hx₁ : arithmeticConstantFieldLift k E κ f₁ xi₁ ≫ J₁.hom =
      rationalConfigurationArithmeticBasePoint E κ s₁ Ω₁)
    (hx₂ : arithmeticConstantFieldLift k E κ f₂ xi₂ ≫ J₂.hom =
      rationalConfigurationArithmeticBasePoint E κ s₂ Ω₂) :=
  (nativePointedRationalModelPreimageData k κ E p f₁ xi₁ s₁ J₁ hJ₁
    (hSepE := hSepE) (hFE := hFE) (hX := hX₁) (hGeom := hGeom₁) hx₁,
   nativePointedRationalModelPreimageData k κ E p f₂ xi₂ s₂ J₂ hJ₂
    (hSepE := hSepE) (hFE := hFE) (hX := hX₂) (hGeom := hGeom₂) hx₂)

end AnabelianGeometry.WeightFiltration
