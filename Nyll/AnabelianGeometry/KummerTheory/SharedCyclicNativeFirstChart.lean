module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.SharedArithmeticCyclicCoverPoint
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.SharedCyclicCoverAmbient
public import Nyll.AnabelianGeometry.WeightFiltration.SchemeIsoProPFirstComparison

/-! # The first arithmetic quotient of the same native cover chart -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.FiniteEtale AlgebraicCurve EtaleFundamentalGroups
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.WeightFiltration
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra projectiveSpace_isIntegral

local instance compactSharedCyclicNativeFirstKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- The original arithmetic chart, applied to the actual shared root point,
gives the literal arithmetic point of the cover configuration. -/
theorem rationalConfiguration_nativeCyclicChart_point
    (k κ Ω : Type) [Field k] [CharZero k] [Field κ] [IsAlgClosed κ]
    [Field Ω] [Algebra k κ] [IsAlgClosure k κ] [Algebra (RatFunc κ) Ω]
    [IsAlgClosure (RatFunc κ) Ω]
    (s : Finset (Projectivization k (k × k))) {A : Scheme} [IsIntegral A]
    (J : A ≅ (rationalConfigurationOpen s : Scheme)) :
    let i := J.hom ≫ (rationalConfigurationOpen s).ι
    let : IsOpenImmersion i := inferInstanceAs
      (IsOpenImmersion (J.hom ≫ (rationalConfigurationOpen s).ι))
    let C := (projectiveLineRatFuncModel k).ffEquiv.trans i.functionFieldRingEquivOfIsOpenImmersion
    let : Algebra A.functionField Ω := arithmeticCyclicCoverAmbientAlgebra k κ Ω C
    let x := A.genericExtensionMorphism Ω
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra k κ s Ω
    x ≫ J.hom = rationalConfigurationArithmeticBasePoint k κ s Ω := by
  intro i iOpen C ambient x modelAmbient
  have hC : (J.hom.functionFieldMap J.hom.homeomorph.surjective.denseRange).comp
      (rationalConfigurationArithmeticFunctionFieldEquiv k s).toRingHom = C.toRingHom :=
    rationalConfiguration_coverChart_functionFieldMap k s J
  exact rationalConfiguration_sharedCoverChart_point k κ s J C Ω x rfl hC
    (arithmeticCyclicCoverAmbient_map k κ Ω C)

/-- The original arithmetic cover chart transports its original first
quotient to the shared rational chart over the specified arithmetic quotient.
The comparison evaluates on the actual representatives in the same native point. -/
theorem exists_rationalConfiguration_nativeCyclicFirstChart
    (k κ Ω : Type) [Field k] [CharZero k] [Field κ] [IsAlgClosed κ]
    [Field Ω] [Algebra k κ] [IsAlgClosure k κ] [Algebra (RatFunc κ) Ω]
    [IsAlgClosure (RatFunc κ) Ω]
    (s : Finset (Projectivization k (k × k))) {A : Scheme} [ConnectedSpace A]
    (f : A ⟶ Spec (.of k)) (J : A ≅ (rationalConfigurationOpen s : Scheme))
    (hJ : J.hom ≫ (rationalConfigurationOpen s).ι ≫ π k 1 = f)
    (x : Spec (.of Ω) ⟶ A) (p : ℕ) [Fact p.Prime] :
    let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc κ)
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra k κ s Ω
    let y := rationalConfigurationArithmeticBasePoint k κ s Ω
    let q := arithmeticFundamentalGroupHom k κ f x
    ∀ hxy : x ≫ J.hom = y, ∃ F : OverQuotientEquiv
        (arithmeticFirstProjection (arithmeticProPProjection p q)).toMonoidHom
        (rationalConfigurationArithmeticProPAbelianProjection k κ s Ω p).toMonoidHom,
      ∀ a : π₁ᵉᵗ(x), F.val (arithmeticProPFirstMk p q a) =
        rationalConfigurationArithmeticProPAbelianMk k κ s Ω p
          (pointedFundamentalGroupHom J.hom x y hxy a) := by
  intro closedΩ modelAmbient y q hxy
  obtain ⟨F, hF, hmark⟩ :=
    rationalConfiguration_coverFirstEquiv_of_sharedPoint k κ s f J hJ Ω x p hxy
  exact ⟨⟨F, hmark⟩, hF⟩

end AnabelianGeometry.KummerTheory
