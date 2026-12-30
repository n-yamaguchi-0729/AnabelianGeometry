module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.SharedCyclicCoverFiberSelection
public import Nyll.AnabelianGeometry.KummerTheory.SharedGeometricCyclicCoverPoint
public import Nyll.EtaleFundamentalGroups.GaloisCovers.EquivariantCoverFieldCommonPoint
public import Nyll.AnabelianGeometry.KummerTheory.AlignedCyclicCoverLabelChart
public import Nyll.AnabelianGeometry.WeightFiltration.NamedModelPointedInertia

/-! # The selected original cyclic cover fibers at the common root chart -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia AnabelianGeometry.WeightFiltration
open scoped RatFunc

namespace EtaleFundamentalGroups

universe u

/-- Select the actual arithmetic fiber element from its common-field
point, and use the existing equivariant pullback to choose the geometric
element of that same pointed cover diagram. -/
theorem exists_pairedCyclicCover_fiber_of_genericExtension
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsNormalIntegral X] [IsNormalIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (b : Y ⟶ X) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra X.functionField Ω] [Algebra Y.functionField Ω]
    (hb : Y.genericExtensionMorphism Ω ≫ b = X.genericExtensionMorphism Ω)
    (A : FiniteEtale X) (G : FiniteEtale Y) [IsConnected A] [IsConnected G]
    (E : (fiber (Y.genericExtensionMorphism Ω)).obj G ≃
      (fiber (X.genericExtensionMorphism Ω)).obj A)
    (hsquare : EquivariantPointedCoverFieldSquare b Ω hb A G E) :
    let : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
    let : IsIntegral G.left := isIntegral_left_of_isConnected_finiteEtale G
    let : Algebra X.functionField A.left.functionField := finiteEtaleFunctionFieldAlgebra A
    let : Algebra Y.functionField G.left.functionField := finiteEtaleFunctionFieldAlgebra G
    ∀ [Algebra A.left.functionField Ω],
      A.left.genericExtensionMorphism Ω ≫ A.hom = X.genericExtensionMorphism Ω →
      ∃ (J : G ≅ (FiniteEtale.pullback b).obj A)
        (hf : DenseRange (J.hom.left ≫ pullback.fst A.hom b))
        (z : (fiber (X.genericExtensionMorphism Ω)).obj A)
        (w : (fiber (Y.genericExtensionMorphism Ω)).obj G),
        E w = z ∧
        pointedPullbackFiberEquiv b (Y.genericExtensionMorphism Ω)
          (X.genericExtensionMorphism Ω) hb A
            ((fiber (Y.genericExtensionMorphism Ω)).map J.hom w) = z ∧
        actualFiberPointLift (X.genericExtensionMorphism Ω) A z =
          A.left.genericExtensionMorphism Ω ∧
        (finiteEtaleFiberPointFunctionFieldAlgHom G w).toRingHom.comp
          ((show G.left ⟶ A.left from J.hom.left ≫ pullback.fst A.hom b).denseFieldMap hf) =
            algebraMap A.left.functionField Ω := by
  intro intA intG algA algG ambient hA
  obtain ⟨z, hz, hfield⟩ := exists_finiteEtaleFiberPoint_of_genericExtension Ω A hA
  obtain ⟨J, hf, hJ, hfields⟩ := hsquare
  let w := E.symm z
  have hw : E w = z := E.apply_symm_apply z
  have hEq := congrArg (fun u => (finiteEtaleFiberPointFunctionFieldAlgHom A u).toRingHom) hw
  exact ⟨J, hf, z, w, hw, (hJ w).trans hw, hz, (hfields w).trans (hEq.trans hfield)⟩

end EtaleFundamentalGroups

namespace AnabelianGeometry.KummerTheory

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra

/-- The original geometric and arithmetic base charts embed corresponding
functions into the common field by the same coefficient map. -/
theorem rationalConfigurationOriginalAmbient_chart_comparison
    (k κ Ω : Type) [Field k] [Field κ] [Infinite k] [Field Ω] [Algebra k κ]
    (s : Finset (Projectivization k (k × k)))
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω] :
    let X := (rationalConfigurationOpen s : Scheme)
    let Y := originalFieldGeometricScheme k κ s
    let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
    let c₀ := rationalConfigurationArithmeticFunctionFieldEquiv k s
    let c := rationalConfigurationGeometricFieldAlgEquiv k κ s
    ((algebraMap Y.functionField Ω).comp c.toRingHom).comp
        (algebraMap (RatFunc k) (RatFunc κ)) =
      (algebraMap X.functionField Ω).comp c₀.toRingHom := by
  intro X Y ambient c₀ c
  apply RingHom.ext
  intro z
  let i := algebraMap (RatFunc k) (RatFunc κ)
  let j := rationalConfigurationGeometricAmbientMap k κ s Ω
  change j (i z) = j (i (c₀.symm (c₀ z)))
  rw [c₀.symm_apply_apply]

/-- The fixed geometric fiber paired with the native arithmetic point has
one root chart with the exact power, deck and common-field formulas. -/
theorem exists_sharedNativeCyclicCoverChart_of_pairedFiber
    (k κ Ω : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Field Ω] [Algebra k κ] [IsAlgClosure k κ] [Algebra (RatFunc κ) Ω]
    [IsAlgClosure (RatFunc κ) Ω]
    (s : Finset (Projectivization k (k × k))) (n : ℕ+)
    (A : FiniteEtale (rationalConfigurationOpen s : Scheme)) [IsConnected A]
    (G : FiniteEtale (originalFieldGeometricScheme k κ s)) [IsConnected G] :
    let X := (rationalConfigurationOpen s : Scheme)
    let Y := originalFieldGeometricScheme k κ s
    let : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
    let : IsIntegral G.left := isIntegral_left_of_isConnected_finiteEtale G
    let : Algebra X.functionField A.left.functionField := finiteEtaleFunctionFieldAlgebra A
    let : Algebra Y.functionField G.left.functionField := finiteEtaleFunctionFieldAlgebra G
    let : Algebra κ G.left.functionField :=
      ((algebraMap Y.functionField G.left.functionField).comp
        (algebraMap κ Y.functionField)).toAlgebra
    let : IsScalarTower κ Y.functionField G.left.functionField :=
      IsScalarTower.of_algebraMap_eq' rfl
    let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc κ)
    let : Algebra Y.functionField Ω := rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω s n n.pos
    let c := rationalConfigurationGeometricFieldAlgEquiv k κ s
    ∀ (C₀ : RatFunc k ≃+* A.left.functionField) (B : RatFunc κ ≃ₐ[κ] G.left.functionField)
      (_hC₀ : ∀ z, C₀.symm (algebraMap X.functionField A.left.functionField
        (rationalConfigurationArithmeticFunctionFieldEquiv k s z)) = ratFuncPowerHom k n n.pos z)
      (_hB : ∀ z, B.symm (algebraMap Y.functionField G.left.functionField (c z)) =
        ratFuncPowerHom κ n n.pos z)
      (w : (fiber (Y.genericExtensionMorphism Ω)).obj G)
      (f : A.left.functionField →+* G.left.functionField),
      let : Algebra A.left.functionField Ω := arithmeticCyclicCoverAmbientAlgebra k κ Ω C₀
      (finiteEtaleFiberPointFunctionFieldAlgHom G w).toRingHom.comp f =
        algebraMap A.left.functionField Ω →
      ∃ C : RatFunc κ ≃ₐ[κ] G.left.functionField,
        C.toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ)) = f.comp C₀.toRingHom ∧
        (∀ z, C.symm (algebraMap Y.functionField G.left.functionField (c z)) =
          ratFuncPowerHom κ n n.pos z) ∧
        (∀ (δ : Gal(G.left.functionField/Y.functionField)) (ζ : rootsOfUnity (n : ℕ) κ),
          δ (B RatFunc.X) = algebraMap κ G.left.functionField (ζ.val : κ) * B RatFunc.X →
          δ (C RatFunc.X) = algebraMap κ G.left.functionField (ζ.val : κ) * C RatFunc.X) ∧
        (finiteEtaleFiberPointFunctionFieldAlgHom G w).toRingHom.toAlgebra =
          geometricCyclicCoverAmbientAlgebra κ Ω C.toRingEquiv ∧
        let : Algebra G.left.functionField Ω := geometricCyclicCoverAmbientAlgebra κ Ω C.toRingEquiv
        G.left.genericExtensionMorphism Ω =
          actualFiberPointLift (Y.genericExtensionMorphism Ω) G w := by
  intro X Y intA intG algA algG constG towerG closedΩ baseAmbient c C₀ B hC₀ hB w f ambientA hw
  let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
  let c₀ := rationalConfigurationArithmeticFunctionFieldEquiv k s
  let j := finiteEtaleFiberPointFunctionFieldAlgHom G w
  let i₀ := algebraMap X.functionField Ω
  let i := algebraMap Y.functionField Ω
  let j₀ := algebraMap A.left.functionField Ω
  have h₀ : j₀.comp (algebraMap X.functionField A.left.functionField) = i₀ :=
    rationalConfiguration_cyclicCoverAmbient_square k κ Ω s n n.pos A C₀ hC₀
  have hG : j.toRingHom.comp (algebraMap Y.functionField G.left.functionField) = i :=
    RingHom.ext j.commutes
  have hbase := rationalConfigurationOriginalAmbient_chart_comparison k κ Ω s
  obtain ⟨C, hC, hp, hDeck⟩ := exists_alignedCyclicCoverLabelChart_of_point n c B c₀ C₀ f
    hB hC₀ i₀ i j₀ j.toRingHom h₀ hG hbase hw
  have hc := rationalConfiguration_geometricCyclicFiber_constants k κ Ω s n n.pos G w
  have hΩ := geometricCyclicCoverAmbient_eq_of_matched_arithmetic k κ Ω C₀ C f j.toRingHom hC hw hc
  refine ⟨C, hC, hp, hDeck, hΩ, ?_⟩
  have hpoint := actualFiberPointLift_eq_genericExtension_of_embedding Ω G w
  exact hΩ ▸ hpoint

end AnabelianGeometry.KummerTheory
