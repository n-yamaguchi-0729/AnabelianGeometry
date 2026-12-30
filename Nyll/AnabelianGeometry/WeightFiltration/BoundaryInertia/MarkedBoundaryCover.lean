module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.FiniteStageBoundaryModels
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.MarkedFiniteStageTopPoint

/-! # The arithmetic and geometric models of one marked top cover -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AnabelianGeometry.WeightFiltration
open ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

/-- The aligned comparison of field fiber functors respects equality of the marked points. -/
theorem fieldFiberExtensionIso_aligned_of_eq
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω] [Algebra k κ]
    [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω] [IsSepClosed κ] [IsSepClosed Ω]
    {x y : Spec (.of Ω) ⟶ Spec (.of k)} (hxy : x = y)
    (hx : x = ξ k Ω) (hy : y = ξ k Ω)
    (h : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hx)).symm =
      ((nonempty_fiber_iso x (ξ k κ)).some).symm) :
    fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hy)).symm =
      ((nonempty_fiber_iso y (ξ k κ)).some).symm := by
  subst y
  exact h

/-- A connected finite étale cover over a finite étale coefficient change
of a normal integral scheme is integral, compact, and quasi-separated. -/
theorem finiteStage_arithmetic_geometry
    {X Z S : Scheme} [IsIntegral X] [IsNormalIntegral X]
    [CompactSpace X] [QuasiSeparatedSpace X]
    (b : S ⟶ Z) [IsFiniteEtale b] (f : X ⟶ Z)
    (W : FiniteEtale (pullback b f)) (h : ConnectedSpace W.left) :
    IsIntegral W.left ∧ CompactSpace W.left ∧ QuasiSeparatedSpace W.left := by
  let a := pullback.snd b f
  let w : W.left ⟶ pullback b f := W.hom
  let : IsFiniteEtale a := MorphismProperty.pullback_snd
    (P := (show MorphismProperty Scheme from @IsFiniteEtale)) b f inferInstance
  let : IsFiniteEtale w := W.prop
  let : IsFinite a := ((isFiniteEtale_iff a).mp inferInstance).left
  let : IsFinite w := ((isFiniteEtale_iff w).mp W.prop).left
  let : IsSeparated a := inferInstance
  let : IsSeparated w := inferInstance
  let : QuasiSeparated a := IsSeparated.instQuasiSeparated a
  let : QuasiSeparated w := IsSeparated.instQuasiSeparated w
  let V : FiniteEtale X := FiniteEtale.mk (w ≫ a)
  let : ConnectedSpace V.left := h
  let : IsConnected V := isConnected_of_connectedSpace_left V
  let : CompactSpace (pullback b f : Scheme) := QuasiCompact.compactSpace_of_compactSpace a
  let : QuasiSeparatedSpace (pullback b f : Scheme) := quasiSeparatedSpace_of_quasiSeparated a
  exact ⟨isIntegral_left_of_isConnected_finiteEtale V,
    QuasiCompact.compactSpace_of_compactSpace w, quasiSeparatedSpace_of_quasiSeparated w⟩


/-- The literal marked point, field embeddings and compactification of one of the two covers. -/
structure MarkedBoundaryCover
    (E κ Ω : Type) [Field E] [Field κ] [Field Ω] [IsSepClosed Ω]
    [Algebra E κ] [Algebra κ Ω] [Algebra E Ω]
    {W X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    [Algebra κ X.functionField]
    (Y : FiniteEtale X) (w : W ⟶ Spec (.of E)) (q : Y.left ⟶ W) (d : Y.left ⟶ Spec (.of κ))
    (y : Spec (.of Ω) ⟶ W) (x : Spec (.of Ω) ⟶ X)
    {D : Type*} [Group D] (deckProjection : π₁ᵉᵗ(x) →* D)
    (S : Set (Place κ X.functionField)) where
  /-- The arithmetic scheme is integral, compact, and quasi-separated. -/
  arithmeticGeometry : IsIntegral W ∧ CompactSpace W ∧ QuasiSeparatedSpace W
  /-- The marked lift and the original finite deck labels. -/
  marking : MarkedFiniteStageTopPoint Ω Y q y x deckProjection
  /-- The two embeddings of the function fields into the fixed point field. -/
  fields :
    letI : IsIntegral W := arithmeticGeometry.1
    letI : IsGalois Y := marking.galois
    letI : IsIntegral Y.left := isIntegral_left_of_isConnected_finiteEtale Y
    FiniteStageGenericFields E κ Ω w y marking.point d
  /-- The arithmetic and geometric compactifications and their literal boundaries. -/
  compactification :
    letI : IsGalois Y := marking.galois
    letI : IsIntegral Y.left := isIntegral_left_of_isConnected_finiteEtale Y
    let F := X.functionField
    let L := Y.left.functionField
    letI : Algebra F L := finiteEtaleFunctionFieldAlgebra Y
    letI : FiniteDimensional F L := finiteDimensional_functionField_of_finiteEtale_isConnected Y
    letI : _root_.IsGalois F L := isGalois_functionField_of_isGalois_finiteEtale Y marking.galois
    letI : Algebra κ L := ((algebraMap F L).comp (algebraMap κ F)).toAlgebra
    letI : IsScalarTower κ F L := IsScalarTower.of_algebraMap_eq' rfl
    FiniteStageBoundaryModel E κ F w q d S

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  (E : IntermediateField k κ) [IsSepClosure E κ] [IsFiniteEtale (Spec.algebraMap k E)]
  [PerfectField E]
  {C X : Scheme} [IsIntegral C] [IsIntegral X] [IsNormalIntegral X]
  [CompactSpace X] [QuasiSeparatedSpace X]
  (c : C ⟶ Spec (.of k)) [IsProper c] [GeometricallyIntegral c] [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j]
  [ConnectedSpace (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  [IsIntegral (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  [IsNormalIntegral (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  [IsLocallyNoetherian (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] [Algebra X.functionField Ω]
  [IsSepClosure X.functionField Ω] [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
  (x : Spec (.of Ω) ⟶ X) (sigma sigma' : Set ℕ)
  (U : OpenNormalSubgroup
    (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma' (tameArithmeticProjection k κ c j x)))

local notation "b" => Spec.algebraMap k κ
local notation "ψ" => Spec.algebraMap E κ
local notation "f" => j ≫ c
local notation "Xg" => (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)
local notation "π" => tameArithmeticProjection k κ c j x

variable (B : PointedFiniteStageCover k κ E (j ≫ c) x
    (TwoPrimeSet.abelianFirstTopEtaleArithmetic sigma sigma'
      (tameArithmeticProjection k κ c j x) U (tameProjection c j x)).toOpenSubgroup)
  (y : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k κ) (j ≫ c))
  (hy : y ≫ pullback.snd (Spec.algebraMap k κ) (j ≫ c) = x)

local notation "Wcov" => B.cover
local notation "Ycov" => FiniteEtale.mk (finiteStageGeometricCoverMap k κ E f B.cover)
local notation "w" => B.cover.hom ≫ pullback.fst (Spec.algebraMap k E) f
local notation "S" => CurveModel.openBoundaryPlaces (originalGeometricOpenPairModel k κ c j)
  (coefficientModelMap b c j)

/-- Assemble the pointed models of a single arithmetic cover. -/
noncomputable opaque markedBoundaryCover
    (hS : (S).Nonempty) (hx : x = X.genericExtensionMorphism Ω)
    (hκ : y ≫ pullback.fst b f = ξ κ Ω) (hbase : x ≫ f = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hbase)).symm =
      ((nonempty_fiber_iso (x ≫ f) (ξ k κ)).some).symm) :
    MarkedBoundaryCover E κ Ω (W := (Wcov).left) (X := Xg) Ycov
      w (pullback.snd ψ w) (pullback.fst ψ w) B.point y
      (pointedTopCoverDeckProjection k κ c j y x hy sigma sigma' U).toMonoidHom S := by
  let arith := finiteStage_arithmetic_geometry (Spec.algebraMap k E) f Wcov B.connected
  let m := markedFiniteStageTopPoint k κ E c j x sigma sigma' U B y hy hκ hbase halign
  let : IsIntegral (Wcov).left := arith.1
  let : IsGalois Ycov := m.galois
  let : IsIntegral (Ycov).left := isIntegral_left_of_isConnected_finiteEtale Ycov
  let : IsIntegral (pullback ψ w : Scheme) := inferInstanceAs (IsIntegral (Ycov).left)
  let : ConnectedSpace (Wcov).left := B.connected
  let : IsConnected Wcov := isConnected_of_connectedSpace_left Wcov
  have hb : X.genericExtensionMorphism Ω ≫ f = ξ k Ω :=
    (congrArg (· ≫ f) hx).symm.trans hbase
  have ha := fieldFiberExtensionIso_aligned_of_eq k κ Ω (congrArg (· ≫ f) hx) hbase hb halign
  let fields := alignedFiniteStageGenericFields k κ E f Wcov hb ha B.point
    (by simpa only [← hx] using B.overStage) m.point m.overArithmetic y m.overGeometric hκ
  exact ⟨arith, m, fields, finiteStageBoundaryModel E c j Wcov m.galois hS⟩

end EtaleFundamentalGroups.Tame
