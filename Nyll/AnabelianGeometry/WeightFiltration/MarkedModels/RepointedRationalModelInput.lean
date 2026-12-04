module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.AlignedMetabelianBasePoint
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.PointedRationalModelPreimage

/-!
# The same marked model at the literal geometric projection

The projection of the aligned geometric point equals the original generic
arithmetic point. Substitution of that equality retains the original
fiber comparison, its coefficient alignment, and the same pointed preimage.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open ProCGroups ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

local instance compactRepointedModelKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- Transfer an aligned arithmetic fiber comparison and its coefficient
embedding to the literal projection of the original geometric point. -/
theorem repoint_alignedArithmeticInput
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω]
    [Algebra k κ] [IsSepClosed κ] [IsSepClosure k κ] [IsSepClosed Ω]
    [Algebra k Ω] [Algebra κ Ω] [IsScalarTower k κ Ω]
    {X : Scheme} (f : X ⟶ Spec (.of k))
    {Λ : Type} [Field Λ] [IsSepClosed Λ] (x : Spec (.of Λ) ⟶ X)
    (xi xi' : Spec (.of Ω) ⟶ X) (h : xi' = xi)
    (t : fiber x ≅ fiber xi)
    (ht : ∀ z, arithmeticFundamentalGroupHom k κ f xi (continuousConjAut t z) =
      arithmeticFundamentalGroupHom k κ f x z)
    (hbase : xi ≫ f = ξ k Ω)
    (_halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hbase)).symm =
      ((nonempty_fiber_iso (xi ≫ f) (ξ k κ)).some).symm) (ell : ℕ) [Fact ell.Prime] :
    let q := arithmeticFundamentalGroupHom k κ f x
    let q₀ := arithmeticFundamentalGroupHom k κ f xi
    let q₁ := arithmeticFundamentalGroupHom k κ f xi'
    let e₀ := arithmeticProPMetabelianCongr ell q q₀ (continuousConjAut t) ht
    (∀ z, arithmeticProPMetabelianProjection ell q₀ (e₀ z) =
      arithmeticProPMetabelianProjection ell q z) →
    ∃ (t' : fiber x ≅ fiber xi') (ht' : ∀ z, q₁ (continuousConjAut t' z) = q z)
      (hbase' : xi' ≫ f = ξ k Ω),
      fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hbase')).symm =
        ((nonempty_fiber_iso (xi' ≫ f) (ξ k κ)).some).symm ∧
      let e₁ := arithmeticProPMetabelianCongr ell q q₁ (continuousConjAut t') ht'
      ∀ z, arithmeticProPMetabelianProjection ell q₁ (e₁ z) =
        arithmeticProPMetabelianProjection ell q z := by
  subst xi'
  intro q q₀ q₁ e₀ hm
  exact ⟨t, ht, hbase, _halign, hm⟩

/-- Transfer the same aligned model and its retained preimage across the
equality identifying the literal geometric projection with the chosen point. -/
theorem repoint_alignedRationalModelInput
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω]
    [Algebra k κ] [IsAlgClosed κ] [IsSepClosure k κ] [IsSepClosed Ω]
    [Algebra k Ω] [Algebra κ Ω] [IsScalarTower k κ Ω]
    (E : IntermediateField k κ) [FiniteDimensional k E] [Infinite E]
    [hSepE : IsSepClosure E κ]
    [hFE : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    (p : ℕ) [Fact p.Prime]
    {X : Scheme} [hX : ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [hGeom : GeometricallyConnected f]
    {Λ : Type} [Field Λ] [IsSepClosed Λ] (x : Spec (.of Λ) ⟶ X)
    (xi xi' : Spec (.of Ω) ⟶ X) (h : xi' = xi)
    (t : fiber x ≅ fiber xi)
    (ht : ∀ z, arithmeticFundamentalGroupHom k κ f xi (continuousConjAut t z) =
      arithmeticFundamentalGroupHom k κ f x z)
    (hbase : xi ≫ f = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hbase)).symm =
      ((nonempty_fiber_iso (xi ≫ f) (ξ k κ)).some).symm)
    (s : Finset (Projectivization E (E × E)))
    [Algebra (originalFieldGeometricScheme E κ s).functionField Ω]
    (J : ((pullback f).obj (originalConstantFieldCover k E)).left ≅
      (rationalConfigurationOpen s : Scheme))
    (hJ : J.hom ≫ ((rationalConfigurationOpen s).ι ≫ π E 1) =
      Limits.pullback.fst (originalConstantFieldCover k E).hom f) :
    let q := arithmeticFundamentalGroupHom k κ f x
    let q₀ := arithmeticFundamentalGroupHom k κ f xi
    let q₁ := arithmeticFundamentalGroupHom k κ f xi'
    let e₀ := arithmeticProPMetabelianCongr p q q₀ (continuousConjAut t) ht
    (∀ z, arithmeticProPMetabelianProjection p q₀ (e₀ z) =
      arithmeticProPMetabelianProjection p q z) →
    ∀ (hx : arithmeticConstantFieldLift k E κ f xi ≫ J.hom =
        rationalConfigurationArithmeticBasePoint E κ s Ω),
      (type_of% (exists_nativePointedRationalModelPreimage k κ E p f xi s J hJ
        (hSepE := hSepE) (hFE := hFE) (hX := hX) (hGeom := hGeom) hx)) →
      ∃ (t' : fiber x ≅ fiber xi'),
        ∃ ht' : ∀ z, q₁ (continuousConjAut t' z) = q z,
        let e₁ := arithmeticProPMetabelianCongr p q q₁ (continuousConjAut t') ht'
        (∀ z, arithmeticProPMetabelianProjection p q₁ (e₁ z) =
          arithmeticProPMetabelianProjection p q z) ∧
        ∃ hbase' : xi' ≫ f = ξ k Ω,
          fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hbase')).symm =
            ((nonempty_fiber_iso (xi' ≫ f) (ξ k κ)).some).symm ∧
          ∃ hx' : arithmeticConstantFieldLift k E κ f xi' ≫ J.hom =
              rationalConfigurationArithmeticBasePoint E κ s Ω,
            (type_of% (exists_nativePointedRationalModelPreimage k κ E p f xi' s J hJ
              (hSepE := hSepE) (hFE := hFE) (hX := hX) (hGeom := hGeom) hx')) := by
  subst xi'
  intro q q₀ q₁ e₀ hm hx hpreimage
  exact ⟨t, ht, hm, hbase, halign, hx, hpreimage⟩

end AnabelianGeometry.WeightFiltration
