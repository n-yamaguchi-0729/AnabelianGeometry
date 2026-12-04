/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverAbelianTransfer
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.CanonicalConstantCoverQuotients
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Mathlib.FieldTheory.KrullTopology

/-!
# Constant-cover transfer at the original generic field embedding

The selected generic lift constructs the constant cover's actual embedding in
the original separable closure. The proved equality with that cover's generic
point transports both the marked mixed map and the original transfer square.
The first comparison and the transfer use the same resulting mixed map.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma EtaleFundamentalGroups

namespace AnabelianGeometry.FiniteField.ArithmeticSection

/-- Equality of the actual geometric points transports one marked map,
its original first-coordinate comparison and its original transfer square
together. -/
theorem markedFirstAndTransfer_transport_geometricPoints
    (K L : Type) [Field K] [Field L] [Algebra K L] [IsSepClosure K L]
    {X Y : Scheme} [ConnectedSpace X] [ConnectedSpace Y]
    (fX : X ⟶ Spec (.of K)) (fY : Y ⟶ Spec (.of K))
    {OX OY : Type} [Field OX] [Field OY] [IsSepClosed OX] [IsSepClosed OY]
    {x x' : Spec (.of OX) ⟶ X} {y y' : Spec (.of OY) ⟶ Y}
    (hx : x = x') (hy : y = y')
    {P : Type*} {Q : Type*} {A : Type*} {B : Type*}
    [Group P] [Group Q] [TopologicalSpace P] [TopologicalSpace Q]
    [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    (R : P ≃ₜ* Q) (α : A ≃ₜ* B) (sigma : Set ℕ)
    (TX : A →ₜ* TopologicalAbelianization π₁ᵉᵗ(x))
    (TY : B →ₜ* TopologicalAbelianization π₁ᵉᵗ(y)) :
    let πX (z : Spec (.of OX) ⟶ X) := arithmeticFundamentalGroupHom K L fX z
    let πY (z : Spec (.of OY) ⟶ Y) := arithmeticFundamentalGroupHom K L fY z
    let FX (z : Spec (.of OX) ⟶ X) :=
      ArithmeticFirstQuotient (πX z).toMonoidHom.ker ≃ₜ* P
    let FY (z : Spec (.of OY) ⟶ Y) :=
      ArithmeticFirstQuotient (πY z).toMonoidHom.ker ≃ₜ* Q
    ∀ (e : ArithmeticQuotient sigma (πX x).toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma (πY y).toMonoidHom.ker)
      (he : ∀ z, arithmeticProjection sigma (πY y) (e z) =
        arithmeticProjection sigma (πX x) z)
      (φX : FX x) (φY : FY y),
      (∀ z, φY (firstEquivOfMarked sigma (πX x) (πY y) e he z) = R (φX z)) →
      (∀ z, arithmeticAbelianEquivOfMarked sigma (πX x) (πY y) e he (TX z) = TY (α z)) →
      ∃ (e' : ArithmeticQuotient sigma (πX x').toMonoidHom.ker ≃ₜ*
          ArithmeticQuotient sigma (πY y').toMonoidHom.ker)
        (he' : ∀ z, arithmeticProjection sigma (πY y') (e' z) =
          arithmeticProjection sigma (πX x') z),
        (∀ z, (Eq.ndrec (motive := FY) φY hy)
            (firstEquivOfMarked sigma (πX x') (πY y') e' he' z) =
          R ((Eq.ndrec (motive := FX) φX hx) z)) ∧
        (∀ z, arithmeticAbelianEquivOfMarked sigma (πX x') (πY y') e' he'
            ((Eq.ndrec (motive := fun p => A →ₜ* TopologicalAbelianization π₁ᵉᵗ(p)) TX hx) z) =
          (Eq.ndrec (motive := fun p => B →ₜ* TopologicalAbelianization π₁ᵉᵗ(p)) TY hy) (α z)) := by
  intro πX πY FX FY e he φX φY hfirst htransfer
  cases hx
  cases hy
  exact ⟨e, he, hfirst, htransfer⟩

section SingleCover

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (f : U ⟶ Spec (.of k)) [GeometricallyConnected f]
  (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (G : OpenNormalSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)

/-- The original transfer into the constant cover at the generic point
defined by its actual selected function-field embedding. -/
def constantCoverGenericOriginalTransfer :
    let := constantCoverGenericFieldAlgebra k κ Ω f E
    TopologicalAbelianization π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ*
      TopologicalAbelianization π₁ᵉᵗ((((pullback f).obj
        (originalConstantFieldCover k E)).left.genericExtensionMorphism Ω)) := by
  intro instLΩ
  exact Eq.ndrec (motive := fun p =>
    TopologicalAbelianization π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ*
      TopologicalAbelianization π₁ᵉᵗ(p))
    (constantCoverOriginalTransfer k κ E f (U.genericExtensionMorphism Ω) G hfix)
    (constantCover_genericPoint k κ Ω f E).symm

end SingleCover

section MarkedCovers

variable (k κ Ω₁ Ω₂ : Type) [Field k] [Finite k] [Field κ] [Field Ω₁] [Field Ω₂]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {U₁ U₂ : Scheme}
  [IsIntegral U₁] [IsNormalIntegral U₁] [IsLocallyNoetherian U₁]
  [IsIntegral U₂] [IsNormalIntegral U₂] [IsLocallyNoetherian U₂]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁] [IsSepClosed Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂] [IsSepClosed Ω₂]
  (f₁ : U₁ ⟶ Spec (.of k)) (f₂ : U₂ ⟶ Spec (.of k))
  [GeometricallyConnected f₁] [GeometricallyConnected f₂]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (G : OpenNormalSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G.toOpenSubgroup ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G.toOpenSubgroup) (x : κ), a σ x = (σ : Gal(κ/k)) x)
  (sigma : Set ℕ)

local notation "π₁" => arithmeticFundamentalGroupHom k κ f₁
  (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ f₂
  (U₂.genericExtensionMorphism Ω₂)

/-- One actual marked map on the canonical finite constant covers retains
both the full original first map and its original transfer square. -/
theorem exists_constantCoverGenericMarkedEquiv_first_transfer
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ x, arithmeticProjection sigma π₂ (e x) = arithmeticProjection sigma π₁ x) :
    let W₁ := (pullback f₁).obj (originalConstantFieldCover k E)
    let W₂ := (pullback f₂).obj (originalConstantFieldCover k E)
    let _integral₁ : IsIntegral W₁.left := isIntegral_left_of_isConnected_finiteEtale W₁
    let _integral₂ : IsIntegral W₂.left := isIntegral_left_of_isConnected_finiteEtale W₂
    let _alg₁ : Algebra W₁.left.functionField Ω₁ :=
      constantCoverGenericFieldAlgebra k κ Ω₁ f₁ E
    let _alg₂ : Algebra W₂.left.functionField Ω₂ :=
      constantCoverGenericFieldAlgebra k κ Ω₂ f₂ E
    let _sep₁ : IsSepClosure W₁.left.functionField Ω₁ :=
      constantCover_isSepClosure k κ Ω₁ f₁ E
    let _sep₂ : IsSepClosure W₂.left.functionField Ω₂ :=
      constantCover_isSepClosure k κ Ω₂ f₂ E
    let fE₁ := Limits.pullback.fst (originalConstantFieldCover k E).hom f₁
    let fE₂ := Limits.pullback.fst (originalConstantFieldCover k E).hom f₂
    let πE₁ := arithmeticFundamentalGroupHom E κ fE₁ (W₁.left.genericExtensionMorphism Ω₁)
    let πE₂ := arithmeticFundamentalGroupHom E κ fE₂ (W₂.left.genericExtensionMorphism Ω₂)
    let _ : T1Space Gal(κ/E) := @T2Space.t1Space _ (krullTopology E κ)
      (krullTopology_t2 (K := E) (L := κ))
    let _ : CompactSpace πE₁.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πE₁
    let _ : CompactSpace πE₂.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πE₂
    ∃ (eE : ArithmeticQuotient sigma πE₁.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma πE₂.toMonoidHom.ker)
      (heE : ∀ x, arithmeticProjection sigma πE₂ (eE x) =
        arithmeticProjection sigma πE₁ x),
      (∀ x, constantCoverGenericFirstQuotientEquiv k κ Ω₂ f₂ E G.toOpenSubgroup hfix a ha
          (firstEquivOfMarked sigma πE₁ πE₂ eE heE x) =
        arithmeticPreimageEquiv (firstEquivOfMarked sigma π₁ π₂ e he)
          (firstEquivOfMarked_over_base sigma π₁ π₂ e he) G.toOpenSubgroup
          (constantCoverGenericFirstQuotientEquiv k κ Ω₁ f₁ E G.toOpenSubgroup hfix a ha x)) ∧
      (∀ z : TopologicalAbelianization π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁),
        arithmeticAbelianEquivOfMarked sigma πE₁ πE₂ eE heE
          (constantCoverGenericOriginalTransfer k κ Ω₁ f₁ E G hfix z) =
        constantCoverGenericOriginalTransfer k κ Ω₂ f₂ E G hfix
          (arithmeticAbelianEquivOfMarked sigma π₁ π₂ e he z)) := by
  intro W₁ W₂ _integral₁ _integral₂ _alg₁ _alg₂ _sep₁ _sep₂ fE₁ fE₂ πE₁ πE₂
    _t1 _compact₁ _compact₂
  have hp₁ := constantCover_genericPoint k κ Ω₁ f₁ E
  have hp₂ := constantCover_genericPoint k κ Ω₂ f₂ E
  have : ConnectedSpace ↑(Limits.pullback (originalConstantFieldCover k E).hom f₁) :=
    inferInstanceAs (ConnectedSpace W₁.left)
  have : ConnectedSpace ↑(Limits.pullback (originalConstantFieldCover k E).hom f₂) :=
    inferInstanceAs (ConnectedSpace W₂.left)
  let P₁ := arithmeticPreimage (arithmeticFirstProjection π₁) G.toOpenSubgroup
  let P₂ := arithmeticPreimage (arithmeticFirstProjection π₂) G.toOpenSubgroup
  let φ₁ : ArithmeticFirstQuotient
      (arithmeticFundamentalGroupHom E κ fE₁
        (arithmeticConstantFieldLift k E κ f₁ (U₁.genericExtensionMorphism Ω₁))).toMonoidHom.ker
      ≃ₜ* P₁ :=
    constantCoverFirstQuotientEquiv k κ E f₁ (U₁.genericExtensionMorphism Ω₁)
      G.toOpenSubgroup hfix a ha
  let φ₂ : ArithmeticFirstQuotient
      (arithmeticFundamentalGroupHom E κ fE₂
        (arithmeticConstantFieldLift k E κ f₂ (U₂.genericExtensionMorphism Ω₂))).toMonoidHom.ker
      ≃ₜ* P₂ :=
    constantCoverFirstQuotientEquiv k κ E f₂ (U₂.genericExtensionMorphism Ω₂)
      G.toOpenSubgroup hfix a ha
  exact markedFirstAndTransfer_transport_geometricPoints E κ fE₁ fE₂ hp₁.symm hp₂.symm
    (arithmeticPreimageEquiv (firstEquivOfMarked sigma π₁ π₂ e he)
      (firstEquivOfMarked_over_base sigma π₁ π₂ e he) G.toOpenSubgroup)
    (arithmeticAbelianEquivOfMarked sigma π₁ π₂ e he) sigma
    (constantCoverOriginalTransfer k κ E f₁ (U₁.genericExtensionMorphism Ω₁) G hfix)
    (constantCoverOriginalTransfer k κ E f₂ (U₂.genericExtensionMorphism Ω₂) G hfix)
    (constantCoverMarkedEquiv k κ E f₁ f₂
      (U₁.genericExtensionMorphism Ω₁) (U₂.genericExtensionMorphism Ω₂)
      G.toOpenSubgroup hfix a ha sigma e he)
    (constantCoverMarkedEquiv_over_base k κ E f₁ f₂
      (U₁.genericExtensionMorphism Ω₁) (U₂.genericExtensionMorphism Ω₂)
      G.toOpenSubgroup hfix a ha sigma e he)
    φ₁ φ₂
    (constantCoverMarkedEquiv_first k κ E f₁ f₂
      (U₁.genericExtensionMorphism Ω₁) (U₂.genericExtensionMorphism Ω₂)
      G.toOpenSubgroup hfix a ha sigma e he)
    (constantCoverMarkedAbelian_transfer k κ E f₁ f₂
      (U₁.genericExtensionMorphism Ω₁) (U₂.genericExtensionMorphism Ω₂)
      G hfix a ha sigma e he)

end MarkedCovers

end AnabelianGeometry.FiniteField.ArithmeticSection
