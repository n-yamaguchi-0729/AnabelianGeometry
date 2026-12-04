module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.CyclicCoverNativeFirstComparison
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.SchemeIsoProPMetabelianComparison
public import Nyll.AnabelianGeometry.ProjectiveLine.RationalConfigurationArithmeticFirst
public import Nyll.AnabelianGeometry.WeightFiltration.SharedKummerArithmeticLabel

/-! # First arithmetic quotient transport through the same pointed model isomorphism -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open scoped RatFunc

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

local instance compactSchemeFirstKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- The original pointed isomorphism of schemes gives the corresponding
isomorphism of first arithmetic quotients, evaluating on the same representatives. -/
theorem exists_arithmeticProPFirstEquiv_of_pointedSchemeIso
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    (p : ℕ) [Fact p.Prime]
    {X Y : Scheme.{u}} [ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    (J : X ≅ Y) (hJ : J.hom ≫ g = f)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y) (hxy : x ≫ J.hom = y) :
    let q₁ := arithmeticFundamentalGroupHom k κ f x
    let q₂ := arithmeticFundamentalGroupHom k κ g y
    ∃ A : ArithmeticFirstQuotient (arithmeticProPProjection p q₁).toMonoidHom.ker ≃ₜ*
        ArithmeticFirstQuotient (arithmeticProPProjection p q₂).toMonoidHom.ker,
      (∀ a, A (arithmeticProPFirstMk p q₁ a) =
        arithmeticProPFirstMk p q₂ (pointedFundamentalGroupHom J.hom x y hxy a)) ∧
      ∀ z, arithmeticFirstProjection (arithmeticProPProjection p q₂) (A z) =
        arithmeticFirstProjection (arithmeticProPProjection p q₁) z := by
  intro q₁ q₂
  let E := namedModelPointedGroupEquiv J x y hxy
  have hE (a : π₁ᵉᵗ(x)) : q₂ (E a) = q₁ a := by
    change arithmeticFundamentalGroupHom k κ g y (namedModelPointedGroupEquiv J x y hxy a) =
      arithmeticFundamentalGroupHom k κ f x a
    rw [namedModelPointedGroupEquiv_apply, arithmeticFundamentalGroupHom_pointed_comp, hJ]
  exact exists_arithmeticProPFirstEquiv_of_marked p q₁ q₂ E hE

end AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

open AnabelianGeometry.ArithmeticIsomorphisms

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

/-- Compare the original cover with its literal rational model, at the point
induced by the shared root coordinate. Both markings retain the same Gal(κ/k). -/
theorem rationalConfiguration_coverFirstEquiv_of_sharedPoint
    (k κ : Type) [Field k] [CharZero k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    {X : Scheme} [ConnectedSpace X] (f : X ⟶ Spec (.of k))
    (J : X ≅ (rationalConfigurationOpen s : Scheme))
    (hJ : J.hom ≫ (rationalConfigurationOpen s).ι ≫ π k 1 = f)
    (Ω : Type) [Field Ω] [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (x : Spec (.of Ω) ⟶ X) (p : ℕ) [Fact p.Prime] :
    let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc κ)
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra k κ s Ω
    let y := rationalConfigurationArithmeticBasePoint k κ s Ω
    let q := arithmeticFundamentalGroupHom k κ f x
    ∀ hxy : x ≫ J.hom = y,
      ∃ A : ArithmeticFirstQuotient (arithmeticProPProjection p q).toMonoidHom.ker ≃ₜ*
          rationalConfigurationArithmeticProPAbelianGroup k κ s Ω p,
        (∀ a, A (arithmeticProPFirstMk p q a) =
          rationalConfigurationArithmeticProPAbelianMk k κ s Ω p
            (pointedFundamentalGroupHom J.hom x y hxy a)) ∧
        ∀ z, rationalConfigurationArithmeticProPAbelianProjection k κ s Ω p (A z) =
          arithmeticFirstProjection (arithmeticProPProjection p q) z := by
  intro algClosed sharedAlgebra y q hxy
  exact exists_arithmeticProPFirstEquiv_of_pointedSchemeIso k κ p f
    ((rationalConfigurationOpen s).ι ≫ π k 1) J hJ x y hxy

end AnabelianGeometry.WeightFiltration
