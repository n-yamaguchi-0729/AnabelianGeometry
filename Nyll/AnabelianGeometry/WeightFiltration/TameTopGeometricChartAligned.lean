module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FiniteStageGeometricCover
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricCoverKernel
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.MarkedGeometricCoverDeck
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedFiniteStageCover
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.PointedTameGeometricProjection
public import Nyll.AnabelianGeometry.WeightFiltration.ArithmeticAlignedCoefficientEmbedding

/-! # Top geometric cover at the fixed aligned coefficient point -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups
open AnabelianGeometry.WeightFiltration
open ProCGroups.Abelian.MixedAbelianProSigma

universe u

namespace AlgebraicGeometry.FiniteEtale

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
  [IsSepClosed κ] (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

local notation "b" => Spec.algebraMap k E
local notation "ψ" => Spec.algebraMap E κ
local notation "φ" => Spec.algebraMap k κ
local notation "dE" => Limits.pullback.fst b f
local notation "aE" => Limits.pullback.snd b f
local notation "a" => Limits.pullback.snd φ f

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra κ Ω] [Algebra k Ω]
  [IsScalarTower k κ Ω]

/-- The aligned coefficient projection lifts the finite-stage point over the
specified geometric point of the original curve. -/
theorem exists_alignedFiniteStageGeometricCoverPoint
    (W : FiniteEtale (Limits.pullback b f)) (x : Spec (.of Ω) ⟶ X)
    (xg : Spec (.of Ω) ⟶ Limits.pullback φ f)
    (hxg : xg ≫ a = x) (hκ : xg ≫ Limits.pullback.fst φ f = ξ κ Ω)
    (hbase : x ≫ f = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hbase)).symm =
      ((nonempty_fiber_iso (x ≫ f) (ξ k κ)).some).symm)
    (y : Spec (.of Ω) ⟶ W.left)
    (hy : y ≫ W.hom = arithmeticConstantFieldLift k E κ f x) :
    ∃ z : Spec (.of Ω) ⟶ Limits.pullback ψ (W.hom ≫ dE),
      z ≫ Limits.pullback.snd ψ (W.hom ≫ dE) = y ∧
        z ≫ finiteStageGeometricCoverMap k κ E f W = xg := by
  let xE := arithmeticConstantFieldLift k E κ f x
  have hc : xE ≫ dE = ξ κ Ω ≫ ψ :=
    arithmeticConstantFieldLift_coefficient_eq_of_alignedComparison k E κ Ω f x hbase halign
  have hf : y ≫ (W.hom ≫ dE) = ξ κ Ω ≫ ψ :=
    (Category.assoc y W.hom dE).symm.trans
      ((congrArg (fun t : Spec (.of Ω) ⟶ Limits.pullback b f => t ≫ dE) hy).trans hc)
  let z := Limits.pullback.lift (ξ κ Ω) y hf.symm
  have hz : z ≫ Limits.pullback.snd ψ (W.hom ≫ dE) = y := Limits.pullback.lift_snd _ _ _
  have hzκ : z ≫ Limits.pullback.fst ψ (W.hom ≫ dE) = ξ κ Ω :=
    Limits.pullback.lift_fst _ _ _
  let p := finiteStageGeometricCoverMap k κ E f W
  let q := coefficientModelMap ψ dE W.hom
  let i := constantFieldTowerIso k κ E X f
  have hpκ : p ≫ Limits.pullback.fst φ f = Limits.pullback.fst ψ (W.hom ≫ dE) := by
    change (q ≫ i.hom) ≫ Limits.pullback.fst φ f = _
    exact (Category.assoc q i.hom _).trans
      ((congrArg (fun t => q ≫ t) (constantFieldTowerIso_hom_fst k κ E X f)).trans
        (Limits.pullback.lift_fst _ _ _))
  have hpa : p ≫ a = Limits.pullback.snd ψ (W.hom ≫ dE) ≫ W.hom ≫ aE :=
    finiteStageGeometricCoverMap_comp k κ E f W
  have hya : y ≫ (W.hom ≫ aE) = x :=
    (Category.assoc y W.hom aE).symm.trans
      ((congrArg (fun t : Spec (.of Ω) ⟶ Limits.pullback b f => t ≫ aE) hy).trans
        (arithmeticConstantFieldLift_comp k E κ f x))
  refine ⟨z, hz, Limits.pullback.hom_ext ?_ ?_⟩
  · exact (Category.assoc z p _).trans
      ((congrArg (fun t => z ≫ t) hpκ).trans (hzκ.trans hκ.symm))
  · exact (Category.assoc z p a).trans ((congrArg (fun t => z ≫ t) hpa).trans
      ((Category.assoc z (Limits.pullback.snd ψ (W.hom ≫ dE)) (W.hom ≫ aE)).symm.trans
        ((congrArg (fun t : Spec (.of Ω) ⟶ W.left => t ≫ W.hom ≫ aE) hz).trans
          (hya.trans hxg.symm))))

end AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups.Tame

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ]
  [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j]

local notation "b" => Spec.algebraMap k E
local notation "ψ" => Spec.algebraMap E κ
local notation "φ" => Spec.algebraMap k κ
local notation "f" => j ≫ c
local notation "Xbar" => Limits.pullback φ f
local notation "aE" => Limits.pullback.snd b f
local notation "dE" => Limits.pullback.fst b f
local notation "a" => Limits.pullback.snd φ f

variable [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) (j ≫ c))]
  [IsIntegral (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  [IsNormalIntegral (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  [IsLocallyNoetherian (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
  (x : Spec (.of Ω) ⟶ X) (sigma sigma' : Set ℕ)
  (U : OpenNormalSubgroup
    (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma' (tameArithmeticProjection k κ c j x)))

local notation "π" => tameArithmeticProjection k κ c j x
local notation "N" => TwoPrimeSet.abelianFirstTopEtaleArithmetic sigma sigma' π U
  (tameProjection c j x)

/-- The selected arithmetic top cover realizes its geometric deck group
at the specified geometric point and coefficient embedding. -/
theorem exists_topGeometricChart_of_alignedPointedModel
    (M : PointedFiniteStageCover k κ E f x (N).toOpenSubgroup)
    (xg : Spec (.of Ω) ⟶ Xbar)
    (hxg : xg ≫ a = x) (hκ : xg ≫ Limits.pullback.fst φ f = ξ κ Ω)
    (hbase : x ≫ f = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hbase)).symm =
      ((nonempty_fiber_iso (x ≫ f) (ξ k κ)).some).symm) :
    let W := M.cover
    let p := finiteStageGeometricCoverMap k κ E f W
    let Y : FiniteEtale Xbar := FiniteEtale.mk p
    let D := TwoPrimeSet.AbelianFirstOpenDeck sigma sigma' π U
    ∃ (z : Spec (.of Ω) ⟶ Y.left)
      (_hz : z ≫ Limits.pullback.snd ψ (W.hom ≫ dE) = M.point)
      (hzp : z ≫ p = xg) (hY : IsGalois Y),
      let : IsGalois Y := hY
      let : IsIntegral Y.left := isIntegral_left_of_isConnected_finiteEtale Y
      let : Algebra (Xbar : Scheme).functionField Y.left.functionField :=
        finiteEtaleFunctionFieldAlgebra Y
      ∃ e : D ≃* Gal(Y.left.functionField/(Xbar : Scheme).functionField),
        ∀ g : π₁ᵉᵗ(xg),
          e (pointedTopCoverDeckProjection k κ c j xg x hxg sigma sigma' U g) =
            finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom xg Y hY
              ((fiberObjEquivHom xg Y).symm (Over.homMk z hzp)) g := by
  intro W p Y D
  let : IsFiniteEtale aE :=
    MorphismProperty.pullback_snd (P := (show MorphismProperty Scheme.{u} from @IsFiniteEtale))
      b f inferInstance
  let : CompactSpace ↑(Limits.pullback b f) := QuasiCompact.compactSpace_of_compactSpace aE
  let : QuasiSeparatedSpace ↑(Limits.pullback b f) := quasiSeparatedSpace_of_quasiSeparated aE
  let : IsFiniteEtale W.hom := W.prop
  let : IsFinite W.hom := ((isFiniteEtale_iff W.hom).mp W.prop).left
  let : IsSeparated W.hom := inferInstance
  let : QuasiSeparated W.hom :=
    IsSeparated.instQuasiSeparated W.hom
  let : CompactSpace ((Functor.fromPUnit (Limits.pullback b f)).obj W.right) :=
    inferInstanceAs (CompactSpace ↑(Limits.pullback b f))
  let : QuasiSeparatedSpace ((Functor.fromPUnit (Limits.pullback b f)).obj W.right) :=
    inferInstanceAs (QuasiSeparatedSpace ↑(Limits.pullback b f))
  let : CompactSpace W.left := QuasiCompact.compactSpace_of_compactSpace W.hom
  let : QuasiSeparatedSpace W.left := quasiSeparatedSpace_of_quasiSeparated W.hom
  let : ConnectedSpace ↑(Limits.pullback ψ (W.hom ≫ dE)) := M.geometricConnected
  let : ConnectedSpace Y.left := inferInstanceAs (ConnectedSpace ↑(Limits.pullback ψ (W.hom ≫ dE)))
  let : IsConnected Y := isConnected_of_connectedSpace_left Y
  obtain ⟨z, hz, hzp⟩ := exists_alignedFiniteStageGeometricCoverPoint k κ E f W x
    xg hxg hκ hbase halign M.point M.overStage
  have hp : p ≫ a = Limits.pullback.snd ψ (W.hom ≫ dE) ≫ W.hom ≫ aE :=
    finiteStageGeometricCoverMap_comp k κ E f W
  have hw : (W.hom ≫ aE) ≫ f = (W.hom ≫ dE) ≫ b := by
    simp only [Category.assoc]
    exact congrArg (fun t => W.hom ≫ t) Limits.pullback.condition.symm
  let Q := pointedTopCoverDeckProjection k κ c j xg x hxg sigma sigma' U
  have hQ : Function.Surjective Q :=
    pointedTopCoverDeckProjection_surjective k κ c j xg x hxg sigma sigma' U
  have hker₀ := pointedTopCoverDeckProjection_ker k κ c j xg x hxg sigma sigma' U
  have hrange := pointedGeometricCover_range_eq_original_preimage k E κ (X := X) (W := W.left)
    f (W.hom ≫ dE) (W.hom ≫ aE) z hw p hp M.point xg x hz hzp hxg M.overOriginal
    (N : Subgroup π₁ᵉᵗ(x)) M.groupEquiv M.groupEquiv_apply
  have hker : Q.toMonoidHom.ker = (pointedFundamentalGroupHom Y.hom z xg hzp).toMonoidHom.range :=
    hker₀.trans hrange.symm
  obtain ⟨hY, e, he⟩ := exists_galoisCover_functionFieldDeck_of_identified_kernel xg Y z hzp
    Q.toMonoidHom hQ hker
  exact ⟨z, hz, hzp, hY, e, he⟩

end EtaleFundamentalGroups.Tame
