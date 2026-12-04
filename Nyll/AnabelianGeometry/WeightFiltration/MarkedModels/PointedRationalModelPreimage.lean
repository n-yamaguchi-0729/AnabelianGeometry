module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MarkedModelPreimageTransport
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.SchemeIsoProPMetabelianComparison
public import Nyll.AnabelianGeometry.GrothendieckConjecture.Full.GenusZero.PuncturedCurves.RationalConfigurationWeakIsom

/-!
# The actual pointed finite model as an original retained preimage

The pointed scheme map and the computed constant-cover comparison give a
single comparison from the model. It preserves the original arithmetic
labels and identifies the actual representatives on that constant cover.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open ProCGroups ProCGroups.ProC AnabelianGeometry.ArithmeticIsomorphisms
open AnabelianGeometry.FiniteField.ArithmeticSection

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

local instance compactPointedRationalModelKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- The actual pointed finite model gives the literal retained preimage, with
the same full-group correction and the same pointed morphism on representatives. -/
theorem exists_nativePointedRationalModelPreimage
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
      ∃ S : MarkedModelPreimage (arithmeticProPMetabelianProjection p q)
          (arithmeticProPMetabelianProjection p qM).toMonoidHom G.toSubgroup r.toMonoidHom,
        ∀ z : π₁ᵉᵗ(x),
          (S.equiv (arithmeticProPMetabelianMk p qM
            (pointedFundamentalGroupHom J.hom x y hx z))).val =
              arithmeticProPMetabelianMk p q
                (D.full.correction * I z * D.full.correction⁻¹).val := by
  intro q x g y qM G I r D hx
  let hXE : ConnectedSpace (Limits.pullback (originalConstantFieldCover k E).hom f : Scheme) :=
    J.hom.homeomorph.connectedSpace_iff.mpr inferInstance
  let fE := Limits.pullback.fst (originalConstantFieldCover k E).hom f
  let qE := arithmeticFundamentalGroupHom E κ fE x
  let rM := arithmeticProPMetabelianProjection p qM
  let F := arithmeticProPMetabelianProjection p q
  obtain ⟨b, hmk, hb⟩ := exists_arithmeticProPMetabelianEquiv_of_pointedSchemeIso
    E κ p fE g J hJ x y hx (hX := hXE)
  let e := b.symm.trans D.equiv
  have hlabel (z : ArithmeticProPMetabelianQuotient p qM) :
      F (e z).val = r (rM z) := by
    change F (D.equiv (b.symm z)).val = r (rM z)
    exact (D.strictLabel (b.symm z)).trans (congrArg r
      ((hb (b.symm z)).symm.trans (congrArg rM (b.apply_symm_apply z))))
  refine ⟨⟨e, hlabel⟩, ?_⟩
  intro z
  have hback :
      b.symm (arithmeticProPMetabelianMk p qM (pointedFundamentalGroupHom J.hom x y hx z)) =
        arithmeticProPMetabelianMk p qE z :=
    (congrArg b.symm (hmk z)).symm.trans (b.symm_apply_apply _)
  exact (congrArg (fun w => (D.equiv w).val) hback).trans (D.onRepresentatives z)

/-- An arithmetic-preserving fiber comparison realizes the indicated finite
rational model as the original retained preimage at any model point. -/
theorem exists_nativeRationalModelPreimage
    (k κ : Type) [Field k] [Field κ] [IsSepClosed κ] [Algebra k κ] [IsSepClosure k κ]
    (E : IntermediateField k κ) [FiniteDimensional k E] [hSepE : IsSepClosure E κ]
    [hFE : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    (p : ℕ) [Fact p.Prime]
    {X : Scheme} [hX : ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [hGeom : GeometricallyConnected f]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (s : Finset (Projectivization E (E × E)))
    (J : ((pullback f).obj (originalConstantFieldCover k E)).left ≅
      (rationalConfigurationOpen s : Scheme))
    (hJ : J.hom ≫ ((rationalConfigurationOpen s).ι ≫ π E 1) =
      Limits.pullback.fst (originalConstantFieldCover k E).hom f)
    {Λ : Type} [Field Λ] [IsSepClosed Λ]
    (y : Spec (.of Λ) ⟶ (rationalConfigurationOpen s : Scheme)) :
    let q := arithmeticFundamentalGroupHom k κ f xi
    let x := arithmeticConstantFieldLift k E κ f xi
    let g := (rationalConfigurationOpen s).ι ≫ π E 1
    let qM := arithmeticFundamentalGroupHom E κ g y
    let G := nativeConstantCoverFixingGroup k κ E
    let I := constantCoverGroupEquivArithmeticPreimage k κ E f xi G rfl
    let r := nativeConstantCoverRestriction k κ E
    let D := nativeConstantCoverProPMetabelianData k κ E p f xi
      (hSepE := hSepE) (hFE := hFE) (hX := hX) (hGeom := hGeom)
    ∃ t : fiber (x ≫ J.hom) ≅ fiber y,
      ∃ S : MarkedModelPreimage (arithmeticProPMetabelianProjection p q)
          (arithmeticProPMetabelianProjection p qM).toMonoidHom G.toSubgroup r.toMonoidHom,
        ∀ z : π₁ᵉᵗ(x),
          (S.equiv (arithmeticProPMetabelianMk p qM
            (continuousConjAut t (fundamentalGroupHom J.hom x z)))).val =
              arithmeticProPMetabelianMk p q
                (D.full.correction * I z * D.full.correction⁻¹).val := by
  intro q x g qM G I r D
  have hModel : GeometricallyConnected g := rationalConfigurationOpen_geometricallyConnected E s
  let fE := Limits.pullback.fst (originalConstantFieldCover k E).hom f
  let qE := arithmeticFundamentalGroupHom E κ fE x
  let rM := arithmeticProPMetabelianProjection p qM
  let F := arithmeticProPMetabelianProjection p q
  obtain ⟨b, ⟨t, hmk⟩, hb⟩ := exists_arithmeticProPMetabelianEquiv_of_schemeIso
    E κ p fE g J hJ x y (hGeom := hModel)
  let e := b.symm.trans D.equiv
  have hlabel (z : ArithmeticProPMetabelianQuotient p qM) :
      F (e z).val = r (rM z) := by
    change F (D.equiv (b.symm z)).val = r (rM z)
    exact (D.strictLabel (b.symm z)).trans (congrArg r
      ((hb (b.symm z)).symm.trans (congrArg rM (b.apply_symm_apply z))))
  refine ⟨t, ⟨e, hlabel⟩, ?_⟩
  intro z
  have hback :
      b.symm (arithmeticProPMetabelianMk p qM
        (continuousConjAut t (fundamentalGroupHom J.hom x z))) =
        arithmeticProPMetabelianMk p qE z :=
    (congrArg b.symm (hmk z)).symm.trans (b.symm_apply_apply _)
  exact (congrArg (fun w => (D.equiv w).val) hback).trans (D.onRepresentatives z)


end AnabelianGeometry.WeightFiltration
