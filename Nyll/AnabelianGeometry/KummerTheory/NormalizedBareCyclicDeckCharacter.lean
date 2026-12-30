module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.NormalizedCyclicDeckCharacter
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.SplitNormalizedCyclicCharacterTransport

/-! # The marked normalized cover's character on its original deck field -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace EtaleFundamentalGroups
open AnabelianGeometry.WeightFiltration
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj rationalConfigurationOriginalFieldAlgebra

local instance normalizedBareCyclicChart
    (k : Type) [Field k] (s : Finset (Projectivization k (k × k))) :
    IsOpenImmersion (show (rationalConfigurationOpen s : Scheme) ⟶
      (projectiveLineRatFuncModel k).C from (rationalConfigurationOpen s).ι) :=
  inferInstanceAs (IsOpenImmersion (rationalConfigurationOpen s).ι)

/-- The rational model chart supplied for the original named cover is a
power chart on its actual covering function field. -/
theorem rationalConfiguration_normalizedCyclicCover_power
    (k : Type) [Field k] [CharZero k]
    (s b : Finset (Projectivization k (k × k))) (n : ℕ+)
    (u : Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen s).ι) n) :
    let X : Scheme := (rationalConfigurationOpen s : Scheme)
    let M := projectiveLineRatFuncModel k
    let j := (rationalConfigurationOpen s).ι
    let W := rationalConfigurationArithmeticCyclicCover k s n u
    let c := rationalConfigurationArithmeticFunctionFieldEquiv k s
    let f := Polynomial.X ^ (n : ℕ) - Polynomial.C (c (u.val : RatFunc k))
    let g := M.openKummerGenericMap (M.openBoundaryPlaces j) n u j
      (rationalConfigurationOpen_denseRange k s)
    ∀ (J : W.left ≅ (rationalConfigurationOpen b : Scheme))
      (e : AdjoinRoot f ≃+* RatFunc k),
      (∀ z, e (AdjoinRoot.of f z) = ratFuncPowerHom k n n.pos (c.symm z)) →
      (g.toNormalization ≫ J.hom ≫ (rationalConfigurationOpen b).ι =
        Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ M.C.functionFieldChartPoint M.ffEquiv) →
      let : IsConnected W := finiteEtale_isConnected_of_leftIso W J
      let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
      let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
      let i := J.hom ≫ (rationalConfigurationOpen b).ι
      let C := M.ffEquiv.trans i.functionFieldRingEquivOfIsOpenImmersion
      ∀ z, C.symm (algebraMap X.functionField W.left.functionField (c z)) =
        ratFuncPowerHom k n n.pos z := by
  intro X M j W c f g J e he hi conn integral algebra i C
  have hiOpen : IsOpenImmersion i := inferInstanceAs
    (IsOpenImmersion (J.hom ≫ (rationalConfigurationOpen b).ι))
  have hg : g.toNormalization ≫ W.hom =
      Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot f))) ≫
        X.fromSpecStalk (genericPoint X) := by
    change g.toNormalization ≫ g.fromNormalization = g
    exact Scheme.Hom.toNormalization_fromNormalization g
  exact @cyclicCover_functionFieldChart_power k _ X M.C _ _ _ W conn n (AdjoinRoot f) _
    M.ffEquiv i hiOpen c g.toNormalization e (algebraMap X.functionField (AdjoinRoot f)) hg hi he

/-- The deck quotient of the original normalized split cover is literally
root scaling in the coordinate of its actual rational model chart. -/
theorem rationalConfiguration_normalizedCyclicDeckCharacter_root
    (k κ : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [Algebra k κ]
    [IsAlgClosed κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (n : ℕ+) [HasEnoughRootsOfUnity k (n : ℕ)]
    (u : Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen s).ι) n)
    (hu : (u.val : RatFunc k) = RatFunc.X) :
    let X : Scheme := (rationalConfigurationOpen s : Scheme)
    let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
    let : Algebra (RatFunc k) Ω := rationalConfigurationArithmeticAmbientAlgebra k κ s Ω
    let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
    let : IsSepClosure X.functionField Ω :=
      (rationalConfigurationOriginalField_suppliers k κ s Ω).2.2.2.2.1
    let x := rationalConfigurationArithmeticBasePoint k κ s Ω
    let W := rationalConfigurationArithmeticCyclicCover k s n u
    let c := rationalConfigurationArithmeticFunctionFieldEquiv k s
    ∀ (t : Torsor (rootsOfUnity (n : ℕ) κ) ((fiber x).obj W))
      (χ : π₁ᵉᵗ(x) → rootsOfUnity (n : ℕ) κ),
      (∀ γ y, γ • y = t.toMulAction.toSMul.smul (χ γ) y) →
      ArithmeticFiberRootCoordinate κ X Ω (n : ℕ) W x
        (algebraMap (RatFunc k) Ω (u.val : RatFunc k)) (algebraMap κ Ω) t →
      ∀ (b : Finset (Projectivization k (k × k)))
        (J : W.left ≅ (rationalConfigurationOpen b : Scheme)),
        let : IsConnected W := finiteEtale_isConnected_of_leftIso W J
        let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
        let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
        let i := J.hom ≫ (rationalConfigurationOpen b).ι
        let C := (projectiveLineRatFuncModel k).ffEquiv.trans
          i.functionFieldRingEquivOfIsOpenImmersion
        (∀ f, C.symm (algebraMap X.functionField W.left.functionField (c f)) =
          ratFuncPowerHom k n n.pos f) →
        ∃ hG : IsGalois W,
          let : IsGalois W := hG
          ∃ hx : x = X.genericExtensionMorphism Ω,
            ∃ e : rootsOfUnity (n : ℕ) κ ≃* rootsOfUnity (n : ℕ) k,
              (∀ ζ, algebraMap k κ (e ζ).val = (ζ.val : κ)) ∧
              ∀ (w : (fiber (X.genericExtensionMorphism Ω)).obj W) γ,
                C.symm (finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom
                  (X.genericExtensionMorphism Ω) W hG w γ (C RatFunc.X)) =
                    algebraMap k (RatFunc k) (e (χ (hx.symm ▸ γ))).val * RatFunc.X := by
  intro X orig arith const sep x W c t χ hact hcoord b J conn integral algebra i C hC
  let : Algebra k Ω := rationalConfigurationBaseAmbientAlgebra k κ s Ω
  let h := rationalConfigurationAmbient_scalarTowers k κ s Ω
  let : IsScalarTower k κ Ω := h.2.2.2.2.1
  let : IsScalarTower k (RatFunc k) Ω := h.2.2.2.2.2
  let : IsScalarTower (RatFunc k) X.functionField Ω :=
    (rationalConfigurationOriginalField_suppliers k κ s Ω).1
  have hι (z : k) : algebraMap X.functionField Ω (c (algebraMap k (RatFunc k) z)) =
      algebraMap κ Ω (algebraMap k κ z) := by
    change algebraMap X.functionField Ω
      (algebraMap (RatFunc k) X.functionField (algebraMap k (RatFunc k) z)) = _
    rw [← IsScalarTower.algebraMap_apply (RatFunc k) X.functionField Ω,
      ← IsScalarTower.algebraMap_apply k (RatFunc k) Ω,
      IsScalarTower.algebraMap_apply k κ Ω]
  have hx : algebraMap (RatFunc k) Ω (u.val : RatFunc k) =
      algebraMap X.functionField Ω (c RatFunc.X) := by
    rw [hu]
    exact IsScalarTower.algebraMap_apply (RatFunc k) X.functionField Ω RatFunc.X
  rw [hx] at hcoord
  exact normalizedCyclicDeckCharacter_root W x n c (algebraMap κ Ω) hι t χ hact hcoord C hC

end AnabelianGeometry.KummerTheory
