module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.FiniteStageGenericFieldSetup
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.FiniteStageLiteralBoundaryData

/-! # The geometric model of one finite arithmetic cover -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AnabelianGeometry.WeightFiltration

namespace EtaleFundamentalGroups.Tame

/-- The generic field embeddings for the two literal points of one cover. -/
structure FiniteStageGenericFields
    (E κ Ω : Type) [Field E] [Field κ] [Field Ω] [Algebra κ Ω] [Algebra E Ω]
    {W Y : Scheme} [IsIntegral W] [IsIntegral Y]
    (w : W ⟶ Spec (.of E)) (y : Spec (.of Ω) ⟶ W) (z : Spec (.of Ω) ⟶ Y)
    (d : Y ⟶ Spec (.of κ)) where
  /-- The arithmetic function field in the chosen point field. -/
  arithmeticEmbedding : W.functionField →+* Ω
  /-- The geometric function field in the same point field. -/
  geometricEmbedding : Y.functionField →+* Ω
  /-- The embedding represents the original arithmetic point. -/
  arithmeticPoint :
    letI : Algebra W.functionField Ω := arithmeticEmbedding.toAlgebra
    W.genericExtensionMorphism Ω = y
  /-- The point field is a separable closure of the arithmetic function field. -/
  arithmeticClosure :
    letI : Algebra W.functionField Ω := arithmeticEmbedding.toAlgebra
    IsSepClosure W.functionField Ω
  /-- The arithmetic embedding respects the finite constant field. -/
  arithmeticTower :
    letI : Algebra W.functionField Ω := arithmeticEmbedding.toAlgebra
    letI : Algebra E W.functionField := (baseToFunctionField w).toAlgebra
    IsScalarTower E W.functionField Ω
  /-- The geometric embedding represents the original geometric lift. -/
  geometricPoint :
    letI : Algebra Y.functionField Ω := geometricEmbedding.toAlgebra
    Y.genericExtensionMorphism Ω = z
  /-- The point field is a separable closure of the geometric function field. -/
  geometricClosure :
    letI : Algebra Y.functionField Ω := geometricEmbedding.toAlgebra
    IsSepClosure Y.functionField Ω
  /-- The geometric lift has the specified coefficient point. -/
  overCoefficients : z ≫ d = ξ κ Ω

section Fields

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [IsFiniteEtale (Spec.algebraMap k E)]
  {X : Scheme} [IsIntegral X] (f : X ⟶ Spec (.of k))
  (W : FiniteEtale (pullback (Spec.algebraMap k E) f)) [IsIntegral W.left]
  [IsIntegral (pullback (Spec.algebraMap E κ)
    (W.hom ≫ pullback.fst (Spec.algebraMap k E) f) : Scheme)]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] [Algebra X.functionField Ω]
  [IsSepClosure X.functionField Ω] [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]

local notation "d" => W.hom ≫ pullback.fst (Spec.algebraMap k E) f
local notation "ψ" => Spec.algebraMap E κ
local notation "φ" => Spec.algebraMap k κ
local notation "Yg" => (pullback ψ d : Scheme)

/-- Choose the field embeddings and their point formulas from the literal finite étale lift. -/
noncomputable opaque alignedFiniteStageGenericFields
    (hbase : X.genericExtensionMorphism Ω ≫ f = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hbase)).symm =
      ((nonempty_fiber_iso (X.genericExtensionMorphism Ω ≫ f) (ξ k κ)).some).symm)
    (y : Spec (.of Ω) ⟶ W.left)
    (hy : y ≫ W.hom = arithmeticConstantFieldLift k E κ f (X.genericExtensionMorphism Ω))
    (z : Spec (.of Ω) ⟶ Yg) (hz : z ≫ pullback.snd ψ d = y)
    (xg : Spec (.of Ω) ⟶ pullback φ f)
    (hzp : z ≫ finiteStageGeometricCoverMap k κ E f W = xg)
    (hκ : xg ≫ pullback.fst φ f = ξ κ Ω) :
    FiniteStageGenericFields E κ Ω (W := W.left) (Y := Yg) d y z (pullback.fst ψ d) := by
  let : IsIntegral ((𝟭 Scheme).obj W.left : Scheme) := inferInstanceAs (IsIntegral W.left)
  apply Classical.choice
  obtain ⟨_, _, iW, iY, hgW, hsW, _, htW, _, hgY, hsY, _, _, hb⟩ :=
    exists_alignedFiniteStageGenericFieldSetup k κ E f W hbase halign y hy z hz xg hzp hκ
  exact ⟨⟨iW, iY, hgW, hsW, htW, hgY, hsY, hb⟩⟩

end Fields

/-- Compactifications of one arithmetic cover and its literal geometric base change. -/
structure FiniteStageBoundaryModel
    (E κ F : Type) [Field E] [Field κ] [Field F] [Algebra E κ] [Algebra κ F]
    {W Y : Scheme} [IsIntegral Y] [Algebra κ Y.functionField] [Algebra F Y.functionField]
    [IsScalarTower κ F Y.functionField] [FiniteDimensional F Y.functionField]
    [_root_.IsGalois F Y.functionField]
    (w : W ⟶ Spec (.of E)) (p : Y ⟶ W) (d : Y ⟶ Spec (.of κ))
    (S : Set (Place κ F)) where
  /-- The arithmetic compactification. -/
  arithmeticCurve : Scheme
  /-- The structure map of the arithmetic compactification. -/
  arithmeticBase : arithmeticCurve ⟶ Spec (.of E)
  /-- The original arithmetic cover embeds as an open subscheme. -/
  arithmeticOpen : W ⟶ arithmeticCurve
  /-- The arithmetic compactification is proper. -/
  proper : IsProper arithmeticBase
  /-- The arithmetic compactification is a smooth curve. -/
  smooth : SmoothOfRelativeDimension 1 arithmeticBase
  /-- The arithmetic compactification is geometrically integral. -/
  geometricallyIntegral : GeometricallyIntegral arithmeticBase
  /-- The arithmetic inclusion is an open immersion. -/
  arithmeticImmersion : IsOpenImmersion arithmeticOpen
  /-- The arithmetic inclusion preserves the structure map. -/
  arithmeticOverBase : arithmeticOpen ≫ arithmeticBase = w
  /-- A proper geometric model with the original upper function field. -/
  geometricModel : CurveModel κ Y.functionField
  /-- The geometric model is the literal base change of the arithmetic compactification. -/
  geometricIso : geometricModel.C ≅ pullback arithmeticBase (Spec.algebraMap E κ)
  /-- The geometric cover embeds into the chosen model. -/
  geometricOpen : Y ⟶ geometricModel.C
  /-- The upper function field is a curve function field over the algebraic closure. -/
  isCurve : IsCurveOver κ Y.functionField
  /-- The upper function field is essentially of finite type. -/
  essentiallyFiniteType : Algebra.EssFiniteType κ Y.functionField
  /-- The geometric inclusion is an open immersion. -/
  geometricImmersion : IsOpenImmersion geometricOpen
  /-- The model isomorphism preserves the geometric structure map. -/
  modelOverBase : geometricIso.hom ≫ pullback.snd arithmeticBase (Spec.algebraMap E κ) =
    geometricModel.toBase
  /-- The geometric inclusion projects to the original arithmetic inclusion. -/
  geometricProjection :
    geometricOpen ≫ geometricIso.hom ≫ pullback.fst arithmeticBase (Spec.algebraMap E κ) =
      p ≫ arithmeticOpen
  /-- The geometric inclusion preserves the coefficient map. -/
  geometricOverBase : geometricOpen ≫ geometricModel.toBase = d
  /-- The geometric cover is dense in its compactification. -/
  dense : DenseRange geometricOpen
  /-- The compactification uses the literal function field of the cover. -/
  functionFieldFormula : ∀ r : Y.functionField,
    geometricOpen.denseFieldMap dense (geometricModel.ffEquiv r) = r
  /-- The omitted places are the restriction preimage of the original omitted places. -/
  boundaryFormula : geometricModel.openBoundaryPlaces geometricOpen =
    {v : Place κ Y.functionField | v.restrict F ∈ S}
  /-- There are finitely many places over the original boundary. -/
  finiteBoundary : Finite (Place.galoisPlacePreimage (L := Y.functionField) S)
  /-- The compactification has a nonempty boundary. -/
  nonemptyBoundary : Nonempty (geometricModel.openBoundaryPlaces geometricOpen)

section Compactification

variable {k κ : Type} [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
  (E : IntermediateField k κ) [PerfectField E]
  {C X : Scheme} [IsIntegral X] (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (j : X ⟶ C) [IsOpenImmersion j]
  [IsNormalIntegral (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  [IsLocallyNoetherian (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  (W : FiniteEtale (pullback (Spec.algebraMap k E) (j ≫ c))) [IsConnected W]

local notation "ψ" => Spec.algebraMap E κ
local notation "Xg" => (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)
local notation "w" => W.hom ≫ pullback.fst (Spec.algebraMap k E) (j ≫ c)
local notation "Ycov" => FiniteEtale.mk (finiteStageGeometricCoverMap k κ E (j ≫ c) W)
local notation "S" => CurveModel.openBoundaryPlaces (originalGeometricOpenPairModel k κ c j)
  (coefficientModelMap (Spec.algebraMap k κ) c j)

/-- Choose the arithmetic and geometric compactification data for one finite cover. -/
noncomputable opaque finiteStageBoundaryModel (hY : IsGalois Ycov) (hS : (S).Nonempty) :
    let : IsGalois Ycov := hY
    let : IsIntegral (Ycov).left := isIntegral_left_of_isConnected_finiteEtale Ycov
    let F := Scheme.functionField Xg
    let L := (Ycov).left.functionField
    let : Algebra F L := finiteEtaleFunctionFieldAlgebra Ycov
    let : FiniteDimensional F L := finiteDimensional_functionField_of_finiteEtale_isConnected Ycov
    let : _root_.IsGalois F L := isGalois_functionField_of_isGalois_finiteEtale Ycov hY
    let : Algebra κ L := ((algebraMap F L).comp (algebraMap κ F)).toAlgebra
    let : IsScalarTower κ F L := IsScalarTower.of_algebraMap_eq' rfl
    FiniteStageBoundaryModel E κ F (W := W.left) (Y := (Ycov).left)
      w (pullback.snd ψ w) (pullback.fst ψ w) S := by
  intro galY intY F L algFL dimFL galFL algKL tw
  apply Classical.choice
  obtain ⟨N, n, i, hp, hs, hg, hi, hb, P, e, iP, hC, hft, hiP, he, hpP, hbP,
      hDense, hff, hd, hfin, hne⟩ := exists_finiteStageLiteralBoundaryData E c j W hY hS
  exact ⟨⟨N, n, i, hp, hs, hg, hi, hb, P, e, iP, hC, hft, hiP, he, hpP, hbP,
    hDense, hff, hd, hfin, hne⟩⟩

end Compactification

end EtaleFundamentalGroups.Tame
