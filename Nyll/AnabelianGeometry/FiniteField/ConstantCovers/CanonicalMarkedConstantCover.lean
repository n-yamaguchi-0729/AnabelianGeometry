/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.MarkedConstantCover
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.CanonicalConstantCoverQuotients
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# The marked constant-cover map at the actual generic points

The original marked mixed isomorphism restricts to each actual finite
constant cover. Changing its selected geometric point to that cover's
native generic point retains the comparison on every first-quotient element.
Thus the whole first map, including its wild part, is the restriction of
the same original marked map.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField.ArithmeticSection

/-- Equality of the actual geometric points transports both a marked mixed
map and the square comparing its full first map. -/
private theorem markedFirstMap_transport_geometricPoints
    (K L : Type u) [Field K] [Field L] [Algebra K L] [IsSepClosure K L]
    {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    (fX : X ⟶ Spec (.of K)) (fY : Y ⟶ Spec (.of K))
    {OX OY : Type u} [Field OX] [Field OY] [IsSepClosed OX] [IsSepClosed OY]
    {x x' : Spec (.of OX) ⟶ X} {y y' : Spec (.of OY) ⟶ Y}
    (hx : x = x') (hy : y = y')
    {P Q : Type*} [Group P] [Group Q] [TopologicalSpace P] [TopologicalSpace Q]
    (R : P ≃ₜ* Q) (sigma : Set ℕ) :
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
      ∃ (e' : ArithmeticQuotient sigma (πX x').toMonoidHom.ker ≃ₜ*
          ArithmeticQuotient sigma (πY y').toMonoidHom.ker)
        (he' : ∀ z, arithmeticProjection sigma (πY y') (e' z) =
          arithmeticProjection sigma (πX x') z),
        ∀ z, (Eq.ndrec (motive := FY) φY hy)
            (firstEquivOfMarked sigma (πX x') (πY y') e' he' z) =
          R ((Eq.ndrec (motive := FX) φX hx) z) := by
  intro πX πY FX FY e he φX φY h
  cases hx
  cases hy
  exact ⟨e, he, h⟩

variable (k κ Ω₁ Ω₂ : Type u) [Field k] [Finite k] [Field κ] [Field Ω₁] [Field Ω₂]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {U₁ U₂ : Scheme.{u}}
  [IsIntegral U₁] [IsNormalIntegral U₁] [IsLocallyNoetherian U₁]
  [IsIntegral U₂] [IsNormalIntegral U₂] [IsLocallyNoetherian U₂]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁] [IsSepClosed Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂] [IsSepClosed Ω₂]
  (f₁ : U₁ ⟶ Spec (.of k)) (f₂ : U₂ ⟶ Spec (.of k))
  [GeometricallyConnected f₁] [GeometricallyConnected f₂]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G) (x : κ), a σ x = (σ : Gal(κ/k)) x)
  (sigma : Set ℕ)

local notation "π₁" => arithmeticFundamentalGroupHom k κ f₁
  (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ f₂
  (U₂.genericExtensionMorphism Ω₂)

/-- The actual constant covers carry a native marked mixed isomorphism
whose full first map is the restriction of the original given map. Both
quotient comparisons use the covers' actual generic field embeddings. -/
theorem exists_constantCoverGenericMarkedEquiv_first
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
      ∀ x, constantCoverGenericFirstQuotientEquiv k κ Ω₂ f₂ E G hfix a ha
          (firstEquivOfMarked sigma πE₁ πE₂ eE heE x) =
        arithmeticPreimageEquiv (firstEquivOfMarked sigma π₁ π₂ e he)
          (firstEquivOfMarked_over_base sigma π₁ π₂ e he) G
          (constantCoverGenericFirstQuotientEquiv k κ Ω₁ f₁ E G hfix a ha x) := by
  intro W₁ W₂ _integral₁ _integral₂ _alg₁ _alg₂ _sep₁ _sep₂ fE₁ fE₂ πE₁ πE₂
    t1Galois kernelCompact₁ kernelCompact₂
  have hp₁ := constantCover_genericPoint k κ Ω₁ f₁ E
  have hp₂ := constantCover_genericPoint k κ Ω₂ f₂ E
  have : ConnectedSpace ↑(Limits.pullback (originalConstantFieldCover k E).hom f₁) :=
    inferInstanceAs (ConnectedSpace W₁.left)
  have : ConnectedSpace ↑(Limits.pullback (originalConstantFieldCover k E).hom f₂) :=
    inferInstanceAs (ConnectedSpace W₂.left)
  exact markedFirstMap_transport_geometricPoints E κ fE₁ fE₂ hp₁.symm hp₂.symm
    (arithmeticPreimageEquiv (firstEquivOfMarked sigma π₁ π₂ e he)
      (firstEquivOfMarked_over_base sigma π₁ π₂ e he) G) sigma
    (constantCoverMarkedEquiv k κ E f₁ f₂
      (U₁.genericExtensionMorphism Ω₁) (U₂.genericExtensionMorphism Ω₂)
      G hfix a ha sigma e he)
    (constantCoverMarkedEquiv_over_base k κ E f₁ f₂
      (U₁.genericExtensionMorphism Ω₁) (U₂.genericExtensionMorphism Ω₂)
      G hfix a ha sigma e he)
    (constantCoverFirstQuotientEquiv k κ E f₁ (U₁.genericExtensionMorphism Ω₁)
      G hfix a ha)
    (constantCoverFirstQuotientEquiv k κ E f₂ (U₂.genericExtensionMorphism Ω₂)
      G hfix a ha)
    (constantCoverMarkedEquiv_first k κ E f₁ f₂
      (U₁.genericExtensionMorphism Ω₁) (U₂.genericExtensionMorphism Ω₂)
      G hfix a ha sigma e he)

end AnabelianGeometry.FiniteField.ArithmeticSection
