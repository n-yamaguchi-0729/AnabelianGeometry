module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.ConstantCoverProPMetabelian
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsomorphism
public import Nyll.EtaleFundamentalGroups.GeometricFiber.MatchedFiberArithmeticCoverTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedBaseIsomorphism

/-!
# The actual maps of scheme isomorphisms on retained groups

A scheme isomorphism induces the strict arithmetic map on the retained
pro-p metabelian quotients. The comparison on original representatives
is the pointed map when the given base points agree, or the original map
followed by the arithmetic-preserving fiber comparison.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ProC

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

local instance compactModelProjectionKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- The map induced by the given scheme isomorphism on the pro-p metabelian
quotients, with the same arithmetic-preserving fibre comparison. -/
theorem exists_arithmeticProPMetabelianEquiv_of_schemeIso
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    (p : ℕ) [Fact p.Prime]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [hGeom : GeometricallyConnected g]
    (J : X ≅ Y) (hJ : J.hom ≫ g = f)
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ Y) :
    let q₁ := arithmeticFundamentalGroupHom k κ f x
    let q₂ := arithmeticFundamentalGroupHom k κ g y
    ∃ (β : ArithmeticProPMetabelianQuotient p q₁ ≃ₜ*
        ArithmeticProPMetabelianQuotient p q₂),
      (∃ t : fiber (x ≫ J.hom) ≅ fiber y, ∀ a : π₁ᵉᵗ(x),
        β (arithmeticProPMetabelianMk p q₁ a) =
          arithmeticProPMetabelianMk p q₂
            (continuousConjAut t (fundamentalGroupHom J.hom x a))) ∧
      ∀ z, arithmeticProPMetabelianProjection p q₂ (β z) =
        arithmeticProPMetabelianProjection p q₁ z := by
  intro q₁ q₂
  obtain ⟨α, ⟨t, ht⟩, hα⟩ := exists_arithmetic_groupEquiv_of_schemeIso k κ f g J hJ x y
  let i := ContinuousMonoidHom.id (Gal(κ/k))
  have hi : Function.Injective i := Function.injective_id
  let β := arithmeticProPMetabelianCongrOfBaseEmbedding p α q₁ q₂ i hi hα
  have hβ (a : π₁ᵉᵗ(x)) :
      β (arithmeticProPMetabelianMk p q₁ a) =
        arithmeticProPMetabelianMk p q₂ (α a) :=
    arithmeticProPMetabelianCongrOfBaseEmbedding_apply_mk p α q₁ q₂ i hi hα a
  exact ⟨β, ⟨t, fun a => (hβ a).trans (congrArg (arithmeticProPMetabelianMk p q₂) (ht a))⟩,
    arithmeticProPMetabelianCongrOfBaseEmbedding_projection p α q₁ q₂ i hi hα⟩

/-- At points identified by the given scheme isomorphism, quotient transport
uses the actual pointed homomorphism and preserves the arithmetic labels. -/
theorem exists_arithmeticProPMetabelianEquiv_of_pointedSchemeIso
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    (p : ℕ) [Fact p.Prime]
    {X Y : Scheme.{u}} [hX : ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    (J : X ≅ Y) (hJ : J.hom ≫ g = f)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y) (hxy : x ≫ J.hom = y) :
    let q₁ := arithmeticFundamentalGroupHom k κ f x
    let q₂ := arithmeticFundamentalGroupHom k κ g y
    ∃ (β : ArithmeticProPMetabelianQuotient p q₁ ≃ₜ* ArithmeticProPMetabelianQuotient p q₂),
      (∀ a : π₁ᵉᵗ(x), β (arithmeticProPMetabelianMk p q₁ a) =
        arithmeticProPMetabelianMk p q₂ (pointedFundamentalGroupHom J.hom x y hxy a)) ∧
      ∀ z, arithmeticProPMetabelianProjection p q₂ (β z) =
        arithmeticProPMetabelianProjection p q₁ z := by
  intro q₁ q₂
  let α := namedModelPointedGroupEquiv J x y hxy
  have hα (a : π₁ᵉᵗ(x)) : q₂ (α a) = q₁ a := by
    change arithmeticFundamentalGroupHom k κ g y (namedModelPointedGroupEquiv J x y hxy a) =
      arithmeticFundamentalGroupHom k κ f x a
    rw [namedModelPointedGroupEquiv_apply, arithmeticFundamentalGroupHom_pointed_comp, hJ]
  let i := ContinuousMonoidHom.id (Gal(κ/k))
  have hi : Function.Injective i := Function.injective_id
  let β := arithmeticProPMetabelianCongrOfBaseEmbedding p α q₁ q₂ i hi hα
  have hβ (a : π₁ᵉᵗ(x)) :
      β (arithmeticProPMetabelianMk p q₁ a) =
        arithmeticProPMetabelianMk p q₂ (pointedFundamentalGroupHom J.hom x y hxy a) :=
    arithmeticProPMetabelianCongrOfBaseEmbedding_apply_mk p α q₁ q₂ i hi hα a
  exact ⟨β, hβ, arithmeticProPMetabelianCongrOfBaseEmbedding_projection p α q₁ q₂ i hi hα⟩

end AnabelianGeometry.ArithmeticIsomorphisms
