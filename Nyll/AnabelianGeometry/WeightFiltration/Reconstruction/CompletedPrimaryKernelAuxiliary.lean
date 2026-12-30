/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.AuxiliaryJacobianMark
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DescendedOpenAbelianSpecializationInertia

/-! # The primary kernel with an arbitrary completed boundary -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame IsLocalRing
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

section

variable {R E L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsNoetherianRing R] [CharZero R] [HenselianLocalRing R]
  [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed (ResidueField R)]
  [Field E] [Field L] [CharZero E] [CharZero L] [IsAlgClosed L]
  [Algebra R E] [IsFractionRing R E] [Algebra E L] [Algebra R L] [IsScalarTower R E L]
  [IsSepClosure E L] {C U : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]

local notation "κ" => ResidueField R

local notation "bRE" => Spec.algebraMap R E
local notation "bEL" => Spec.algebraMap E L
local notation "bRL" => Spec.algebraMap R L
local notation "s" => Spec.map (CommRingCat.ofHom (residue R))
local notation "cE" => pullback.snd c bRE
local notation "cL" => pullback.snd c bRL

variable (i : U ⟶ Limits.pullback c (Spec.algebraMap R E)) [IsOpenImmersion i]
  [IsIntegral U] [CompactSpace U] [QuasiSeparatedSpace U]
  [IsIntegral (Limits.pullback c (Spec.algebraMap R L))]
  [IsNormalIntegral (Limits.pullback c (Spec.algebraMap R L))]

local notation "g" => i ≫ cE
local notation "W" => (pullback bEL g : Scheme)

variable [IsIntegral (Limits.pullback (Spec.algebraMap E L)
    (i ≫ Limits.pullback.snd c (Spec.algebraMap R E)))]
  [CompactSpace (Limits.pullback (Spec.algebraMap E L)
    (i ≫ Limits.pullback.snd c (Spec.algebraMap R E)) : Scheme)]
  (V : ValuationSubring L) [Algebra R V] [IsScalarTower R V L]
  [IsLocalHom (algebraMap R V)] [Algebra R (ResidueField V)]
  [IsScalarTower R V (ResidueField V)] [Algebra (ResidueField R) (ResidueField V)]
  [IsScalarTower R (ResidueField R) (ResidueField V)]
  (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] (Q : C.Opens)

local notation "S₀" => (pullback s (Q.ι ≫ c) : Scheme)
local notation "b" => pullback.snd s (Q.ι ≫ c)

variable [IsIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (residue R))) (Q.ι ≫ c))]
  [IsNormalIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (residue R))) (Q.ι ≫ c))]
  [IsLocallyNoetherian (Limits.pullback (Spec.map (CommRingCat.ofHom (residue R))) (Q.ι ≫ c))]
attribute [local instance] AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd
  CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The completed characteristic-primary kernel criterion also applies
when the marked boundary is empty. The smooth proper model supplies a
separate auxiliary Picard section. -/
theorem completedPrimaryKernel_iff_inertiaProjection_of_sections
    {F : Type} [Field F] [Algebra κ F] (M : CurveModel κ F) [IsNormalIntegral M.C]
    (e : M.C ≅ pullback c s) (j : S₀ ⟶ M.C)
    [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hSquare : b ≫ Q.ι = (j ≫ e.hom) ≫ pullback.fst c s)
    (h : bRL = bEL ≫ bRE) {T : Type} (m : T → (Spec (.of E) ⟶ pullback c bRE))
    (hm : ∀ k, m k ≫ cE = 𝟙 _)
    (hDisj : ∀ k l, k ≠ l → Disjoint (Set.range (m k)) (Set.range (m l)))
    (hMarks : (Set.range i)ᶜ = ⋃ k, Set.range (m k))
    (a : W ⟶ (Q : Scheme))
    (ha : a ≫ Q.ι = descendedOpenEtaInclusion c bRE bRL h i ≫ pullback.fst c bRL)
    (marking : TameGenericMarking E L g) :
    let _ : Smooth c := SmoothOfRelativeDimension.smooth 1 c
    let hAux := exists_finiteEtale_auxiliaryMark_of_smoothProper R c
    let B := hAux.choose
    let _ : Nonempty B.subscheme := hAux.choose_spec.1
    let _ : IsFiniteEtale (B.subschemeι ≫ c) := hAux.choose_spec.2
    type_of% (completedMarkedPrimaryKernel_iff_inertiaProjection c i V p Q M e j hSquare B
      h m hm hDisj hMarks a ha marking) := by
  intro hSmooth hAux B hN hFinite
  let : Smooth c := hSmooth
  let : Nonempty B.subscheme := hN
  let : IsFiniteEtale (B.subschemeι ≫ c) := hFinite
  exact completedMarkedPrimaryKernel_iff_inertiaProjection c i V p Q M e j hSquare B
    h m hm hDisj hMarks a ha marking

end

end AnabelianGeometry.WeightFiltration
