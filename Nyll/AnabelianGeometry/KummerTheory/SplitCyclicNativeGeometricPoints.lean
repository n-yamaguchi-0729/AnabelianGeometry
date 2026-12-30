module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.SplitCyclicCoverCommonPoint
public import Nyll.AnabelianGeometry.KummerTheory.SharedCyclicPairedFiberCharts
public import Nyll.AnabelianGeometry.KummerTheory.NamedGeometricCyclicDeckChart
public import Nyll.AnabelianGeometry.KummerTheory.GeometricCyclicDeckAbsolute
public import Nyll.EtaleFundamentalGroups.Inertia.NativeCyclicCoverDeck

/-! # The actual geometric cover paired with the normalized arithmetic lift -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open AlgebraicCurve AlgebraicCurve.CurveModel.OpenKummer
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia AnabelianGeometry.WeightFiltration
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra

local instance splitNativeGeometricOpen
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    (s : Finset (Projectivization k (k × k))) :
    IsOpenImmersion (show originalFieldGeometricScheme k κ s ⟶
      (projectiveLineRatFuncModel κ).C from rationalConfigurationBaseChangeChart k κ s) :=
  rationalConfigurationBaseChangeChart_isOpenImmersion k κ s

/-- The geometric power Kummer cover with coordinate radicand is connected. -/
theorem splitNativeGeometric_connected
    (k κ : Type) [Field k] [Field κ] [CharZero κ] [Algebra k κ] [IsAlgClosed κ]
    (s : Finset (Projectivization k (k × k))) (n : ℕ+)
    (w : Pic0.openKummerUnits κ (RatFunc κ)
      ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s)) n)
    (hw : (w.val : RatFunc κ) = RatFunc.X) :
    let Y := originalFieldGeometricScheme k κ s
    let M := projectiveLineRatFuncModel κ
    let j : Y ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
    let hj := rationalConfigurationBaseChangeChart_denseRange k κ s
    let S := M.openBoundaryPlaces j
    let hi := M.place_not_mem_openBoundaryPlaces j
    let hn := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero : ((n : ℕ) : κ) ≠ 0)
    IsConnected (M.openKummerCover S n hn w j hj hi) := by
  intro Y M j hj S hi hn
  let : QuasiCompact j := rationalConfigurationBaseChangeChart_quasiCompact k κ s
  let : QuasiSeparated j := rationalConfigurationBaseChangeChart_quasiSeparated k κ s
  exact normalizedCyclicKummerCover_isConnected j hj n S w hi hn hw

private theorem exists_splitNativeGeometric_powerChart
    (k κ : Type) [Field k] [Field κ] [CharZero κ] [Algebra k κ] [IsAlgClosed κ]
    (s : Finset (Projectivization k (k × k))) (n : ℕ+)
    (w : Pic0.openKummerUnits κ (RatFunc κ)
      ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s)) n)
    (hw : (w.val : RatFunc κ) = RatFunc.X) :
    let Y := originalFieldGeometricScheme k κ s
    let M := projectiveLineRatFuncModel κ
    let j : Y ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
    let hj : DenseRange j := rationalConfigurationBaseChangeChart_denseRange k κ s
    let S := M.openBoundaryPlaces j
    let hi := M.place_not_mem_openBoundaryPlaces j
    let hn := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero : ((n : ℕ) : κ) ≠ 0)
    let G := M.openKummerCover S n hn w j hj hi
    let : IsConnected G := splitNativeGeometric_connected k κ s n w hw
    let : IsIntegral G.left := isIntegral_left_of_isConnected_finiteEtale G
    let : Algebra Y.functionField G.left.functionField := finiteEtaleFunctionFieldAlgebra G
    let : Algebra κ G.left.functionField :=
      ((algebraMap Y.functionField G.left.functionField).comp
        (algebraMap κ Y.functionField)).toAlgebra
    let c := rationalConfigurationGeometricFieldAlgEquiv k κ s
    ∃ B : RatFunc κ ≃ₐ[κ] G.left.functionField,
      (∀ z, B.symm (algebraMap Y.functionField G.left.functionField (c z)) =
        ratFuncPowerHom κ n n.pos z) ∧
      ∀ ζ : rootsOfUnity (n : ℕ) κ,
        finiteEtaleAutFunctionFieldAlgEquiv G (kummerCoverRootScale M S n w j hj hi hn ζ)
          (B RatFunc.X) = algebraMap κ G.left.functionField (ζ.val : κ) * B RatFunc.X := by
  intro Y M j hj S hi hn G conn intG algG constG c
  let normalY : IsNormalIntegral Y := rationalConfigurationBaseChange_isNormalIntegral k κ s
  let compactY : CompactSpace Y := rationalConfigurationBaseChange_compactSpace k κ s
  let qc : QuasiCompact j := rationalConfigurationBaseChangeChart_quasiCompact k κ s
  let qs : QuasiSeparated j := rationalConfigurationBaseChangeChart_quasiSeparated k κ s
  let : IsScalarTower κ Y.functionField G.left.functionField := IsScalarTower.of_algebraMap_eq' rfl
  let powerChart := @exists_namedGeometricCyclicPowerChart κ ‹Field κ› Y
  let onOpen := @powerChart
    (rationalConfigurationBaseChange_isIntegral k κ s) normalY
    (inferInstance : IsLocallyNoetherian Y) compactY
  let alongChart := @onOpen j (splitNativeGeometricOpen k κ s)
  let onDenseChart := @alongChart qc qs hj
  let atDegree := @onDenseChart n hn
  let forUnit := @atDegree w
  let chart := @forUnit hw
  let B := chart.choose
  have hB := chart.choose_spec.1
  let C := cyclicCoverAlgebraChart n c B hB
  refine ⟨C, hB, ?_⟩
  intro ζ
  apply C.symm.injective
  rw [map_mul, C.symm.commutes, C.symm_apply_apply]
  exact chart.choose_spec.2 ζ

private theorem nativeCyclicDeck_at_root
    {κ Ω : Type} [Field κ] [Field Ω] [IsSepClosed Ω]
    {Y : Scheme} [IsIntegral Y] [IsNormalIntegral Y] [IsLocallyNoetherian Y]
    [Algebra κ Y.functionField]
    (y : Spec (.of Ω) ⟶ Y) (G : FiniteEtale Y) (hG : IsGalois G)
    (v : (fiber y).obj G) (γ : π₁ᵉᵗ(y)) (a : Aut G) (ζ : κ)
    (hDeck : (finiteEtaleGaloisCoverQuotientMonoidHom y G hG v γ).unop = a) :
    let : IsGalois G := hG
    let : IsIntegral G.left := isIntegral_left_of_isConnected_finiteEtale G
    let F := Y.functionField
    let L := G.left.functionField
    let : Algebra F L := finiteEtaleFunctionFieldAlgebra G
    let : Algebra κ L := ((algebraMap F L).comp (algebraMap κ F)).toAlgebra
    let q := finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom y G hG v
    ∀ C : RatFunc κ ≃ₐ[κ] L,
      finiteEtaleAutFunctionFieldAlgEquiv G a (C RatFunc.X) =
        algebraMap κ L ζ * C RatFunc.X →
      C.symm (q γ (C RatFunc.X)) = algebraMap κ (RatFunc κ) ζ * RatFunc.X := by
  intro galois integral F L baseAlgebra constants q C hScale
  let act : Aut G → Gal(L/F) := finiteEtaleAutFunctionFieldAlgEquiv G
  let d := (finiteEtaleGaloisCoverQuotientMonoidHom y G hG v γ).unop
  have hq : q γ = act d := finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom_apply y G hG v γ
  have hq' : q γ = act a := hq.trans (congrArg act hDeck)
  have hAct : q γ (C RatFunc.X) = algebraMap κ L ζ * C RatFunc.X :=
    (congrArg (fun g : Gal(L/F) => g (C RatFunc.X)) hq').trans hScale
  refine (congrArg C.symm hAct).trans ?_
  rw [map_mul, C.symm.commutes, C.symm_apply_apply]

/-- The common native geometric point statement, with the optional literal deck character. -/
abbrev splitCyclicNativeGeometricPointStatement (withDeck : Bool)
    (k κ Ω : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Field Ω] [Algebra k κ] [IsAlgClosure k κ]
    [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (s : Finset (Projectivization k (k × k))) (n : ℕ+)
    (u : Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen s).ι) n)
    (w : Pic0.openKummerUnits κ (RatFunc κ)
      ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s)) n)
    (_hu : (u.val : RatFunc k) = RatFunc.X) (hw : (w.val : RatFunc κ) = RatFunc.X) : Prop :=
    let X := (rationalConfigurationOpen s : Scheme)
    let Y := originalFieldGeometricScheme k κ s
    let b : Y ⟶ X := pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k κ)))
      ((rationalConfigurationOpen s).ι ≫ π k 1)
    let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc κ)
    let : Algebra Y.functionField Ω := rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω s n n.pos
    let : IsAlgClosure Y.functionField Ω :=
      rationalConfigurationCyclicBaseAmbient_isAlgClosure k κ Ω s n n.pos
    let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
    let A := rationalConfigurationArithmeticCyclicCover k s n u
    let M := projectiveLineRatFuncModel κ
    let j : Y ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
    let hj := rationalConfigurationBaseChangeChart_denseRange k κ s
    let S := M.openBoundaryPlaces j
    let hi := M.place_not_mem_openBoundaryPlaces j
    let hn := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero : ((n : ℕ) : κ) ≠ 0)
    let G := M.openKummerCover S n hn w j hj hi
    let : IsConnected G := splitNativeGeometric_connected k κ s n w hw
    let : IsIntegral G.left := isIntegral_left_of_isConnected_finiteEtale G
    let : Algebra Y.functionField G.left.functionField := finiteEtaleFunctionFieldAlgebra G
    let : Algebra κ G.left.functionField :=
      ((algebraMap Y.functionField G.left.functionField).comp
        (algebraMap κ Y.functionField)).toAlgebra
    let : IsScalarTower κ Y.functionField G.left.functionField :=
      IsScalarTower.of_algebraMap_eq' rfl
    let c := rationalConfigurationGeometricFieldAlgEquiv k κ s
    let c₀ := rationalConfigurationArithmeticFunctionFieldEquiv k s
    let x := X.genericExtensionMorphism Ω
    let y := Y.genericExtensionMorphism Ω
    ∀ (hb : y ≫ b = x),
    let : TopologicalSpace (rootsOfUnity (n : ℕ) κ) := ⊥
    ∀ [IsConnected A],
      let : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
      let : Algebra X.functionField A.left.functionField := finiteEtaleFunctionFieldAlgebra A
      ∀ (C₀ : RatFunc k ≃+* A.left.functionField)
        (_ : ∀ z, C₀.symm (algebraMap X.functionField A.left.functionField (c₀ z)) =
          ratFuncPowerHom k n n.pos z),
      let : Algebra A.left.functionField Ω := arithmeticCyclicCoverAmbientAlgebra k κ Ω C₀
      ∃ (J : G ≅ (FiniteEtale.pullback b).obj A)
        (hf : DenseRange (J.hom.left ≫ pullback.fst A.hom b))
        (z : (fiber x).obj A) (v : (fiber y).obj G) (C : RatFunc κ ≃ₐ[κ] G.left.functionField),
        let f : G.left ⟶ A.left := J.hom.left ≫ pullback.fst A.hom b
        pointedPullbackFiberEquiv b y x hb A ((fiber y).map J.hom v) = z ∧
        actualFiberPointLift x A z = A.left.genericExtensionMorphism Ω ∧
        C.toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ)) =
          (f.denseFieldMap hf).comp C₀.toRingHom ∧
        NativeCyclicPowerChart n c C ∧
        NativeCyclicAmbientChart κ Ω G v C.toRingEquiv ∧
        if withDeck then
          ∃ hG : IsGalois G, NativeCyclicDeckRootCharacter n G hG y v
            (rationalConfigurationNamedKummerCharacter k κ s Ω n w) C
        else ∀ ζ : rootsOfUnity (n : ℕ) κ,
          finiteEtaleAutFunctionFieldAlgEquiv G (kummerCoverRootScale M S n w j hj hi hn ζ)
            (C RatFunc.X) = algebraMap κ G.left.functionField (ζ.val : κ) * C RatFunc.X

private theorem exists_splitCyclicNativeGeometricPointCore
    (k κ Ω : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Field Ω] [Algebra k κ] [IsAlgClosure k κ]
    [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (s : Finset (Projectivization k (k × k))) (n : ℕ+)
    (u : Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen s).ι) n)
    (w : Pic0.openKummerUnits κ (RatFunc κ)
      ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s)) n)
    (hu : (u.val : RatFunc k) = RatFunc.X) (hw : (w.val : RatFunc κ) = RatFunc.X) :
    splitCyclicNativeGeometricPointStatement false k κ Ω s n u w hu hw := by
  unfold splitCyclicNativeGeometricPointStatement
  intro X Y b closedΩ baseAmbient baseClosure arithAmbient A M j hj S hi hn G
    connG intG algG constG towerG c c₀ x y hb top connA intA algA C₀ hC₀ coverAmbient
  have hU : (w.val : RatFunc κ) = algebraMap (RatFunc k) (RatFunc κ) (u.val : RatFunc k) :=
    hw.trans ((congrArg (algebraMap (RatFunc k) (RatFunc κ)) hu).trans
      ratFunc_constantExtension_map_X).symm
  have hx : A.left.genericExtensionMorphism Ω ≫ A.hom = x :=
    ((rationalConfiguration_cyclicCoverAmbient_point k κ Ω s n n.pos A C₀ hC₀).2.2).trans hb
  obtain ⟨E, hE⟩ := rationalConfiguration_cyclicCover_commonPoint k κ s Ω n u w hU hb connA connG
  obtain ⟨J, hf, z, v, _, hJ, hz, hField⟩ :=
    exists_pairedCyclicCover_fiber_of_genericExtension b Ω hb A G E hE hx
  obtain ⟨B, hB, hScale⟩ := exists_splitNativeGeometric_powerChart k κ s n w hw
  let f : G.left ⟶ A.left := J.hom.left ≫ pullback.fst A.hom b
  obtain ⟨C, hC, hPower, hAlign, hΩ, _⟩ := exists_sharedNativeCyclicCoverChart_of_pairedFiber
    k κ Ω s n A G C₀ B hC₀ hB v (f.denseFieldMap hf) hField
  refine ⟨J, hf, z, v, C, hJ, hz, hC, hPower, hΩ, ?_⟩
  intro ζ
  exact hAlign _ ζ (hScale ζ)

/-- The original normalized geometric Kummer cover inherits a fixed lift
from the original arithmetic lift, and its actual root has the common
coordinate and literal native deck character. -/
theorem exists_splitCyclicNativeGeometricPoint
    (k κ Ω : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Field Ω] [Algebra k κ] [IsAlgClosure k κ]
    [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (s : Finset (Projectivization k (k × k))) (n : ℕ+)
    (u : Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen s).ι) n)
    (w : Pic0.openKummerUnits κ (RatFunc κ)
      ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s)) n)
    (hu : (u.val : RatFunc k) = RatFunc.X) (hw : (w.val : RatFunc κ) = RatFunc.X) :
    splitCyclicNativeGeometricPointStatement true k κ Ω s n u w hu hw := by
  unfold splitCyclicNativeGeometricPointStatement
  intro X Y b closedΩ baseAmbient baseClosure arithAmbient A M j hj S hi hn G
    connG intG algG constG towerG c c₀ x y hb top connA intA algA C₀ hC₀ coverAmbient
  obtain ⟨J, hf, z, v, C, hJ, hz, hC, hPower, hΩ, hScale⟩ :=
    exists_splitCyclicNativeGeometricPointCore k κ Ω s n u w hu hw hb C₀ hC₀
  let : Torsor (rootsOfUnity (n : ℕ) κ) ((fiber y).obj G) :=
    kummerGeometricRootTorsor M S n w j hj hi hn y
  have := kummerGeometricRootAction_commutes M S n w j hj hi hn y
  let galois := exists_functionFieldDeckEquiv_of_torsor y G (rootsOfUnity (n : ℕ) κ) v
  let hG := galois.choose
  refine ⟨J, hf, z, v, C, hJ, hz, hC, hPower, hΩ, hG, ?_⟩
  unfold NativeCyclicDeckRootCharacter
  dsimp only
  intro γ
  let χ := kummerMonodromyCharacter M S n w j hj hi hn y
  let a := kummerCoverRootScale M S n w j hj hi hn (χ γ)
  have hDeck : (finiteEtaleGaloisCoverQuotientMonoidHom y G hG v γ).unop = a :=
    openKummer_pointedDeck_eq_rootScale M S n w hn j hj hi y hG v γ
  let atPoint := nativeCyclicDeck_at_root (κ := κ) y G hG v γ
  let scaling := atPoint a ((χ γ).val : κ) hDeck C
  exact scaling (hScale (χ γ))

end AnabelianGeometry.KummerTheory
