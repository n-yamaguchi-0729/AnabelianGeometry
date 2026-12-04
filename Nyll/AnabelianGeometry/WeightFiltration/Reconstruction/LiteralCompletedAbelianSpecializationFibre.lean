/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralCompletedAbelianSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRAbelianSpecialization
public import Nyll.EtaleFundamentalGroups.GaloisCovers.RelativeMarkedFibreCurveModel
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Native abelian specialization of the literal completed open fibre -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

variable {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
  (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [HenselianRing R (IsLocalRing.maximalIdeal R)] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Algebra R L] [IsScalarTower R E L]
  (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
  {C : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
  (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyConnected c]
  (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)] [Nonempty I.subscheme]
  (O : C.Opens) [Nonempty O] (hO : (O : Set C) = (I.support : Set C)ᶜ)

local notation "k" => IsLocalRing.ResidueField R
local notation "η" => Spec.algebraMap R L
local notation "s" => Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
local notation "Xη" => Limits.pullback η (O.ι ≫ c)
local notation "Xₛ" => Limits.pullback s (O.ι ≫ c)
local notation "g" => Limits.pullback.snd η (O.ι ≫ c)
local notation "b" => Limits.pullback.snd s (O.ι ≫ c)

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

include I hO in
/-- For the actual completed open, the literal closed fibre supplies its
curve model and the chosen geometric points determine the abelian
specialization. The same full map is surjective with pro-residue-primary kernel. -/
theorem exists_completedDVR_abelianSpecialization_of_literal_closed_fibre
    [ConnectedSpace (Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
    {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ Xη) (y : Spec (.of Λ) ⟶ Xₛ)
    (t : fiber (x ≫ g) ≅ fiber (y ≫ b)) :
    let Z := Limits.pullback c s
    let d := Limits.pullback.snd c s
    let j := coefficientModelMap s c O.ι ≫ (pullbackSymmetry s c).hom
    ∃ (_ : IsIntegral Z) (_ : IsIntegral Xₛ) (_ : SmoothOfRelativeDimension 1 d)
      (_ : IsOpenImmersion j),
    let G := π₁ᵗ(d, j, y)
    ∃ (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ O.ι) →ₜ* AbelianProPQuotient p G),
      (∀ v, r (fundamentalGroupHom b y v) =
        TopologicalAbelianization.mk G (tameProjection d j y v)) ∧
      (∀ v, (primaryQuotientPair p _ (r v)).1 = rₚ (fundamentalGroupHom O.ι (y ≫ b) v)) ∧
      let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
        (fundamentalGroupHom g x)
      let f := TopologicalAbelianization.lift (r.comp α)
      Function.Surjective f ∧ HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) f.ker := by
  intro Z d j
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let : GeometricallyIntegral c := Smooth.geometricallyIntegral_of_geometricallyConnected c
  let : IsIntegral Z := GeometricallyIntegral.isIntegral_of_subsingleton d
  let : IsProper d := inferInstanceAs (IsProper (Limits.pullback.snd c s))
  let hDim : SmoothOfRelativeDimension 1 d :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback c s) inferInstance
  let : Smooth d := hDim.smooth
  let : IsOpenImmersion (coefficientModelMap s c O.ι) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (coefficientBaseChange_isPullback s c O.ι).flip inferInstance
  let : IsOpenImmersion j := by dsimp only [j]; infer_instance
  let : Nonempty (Xₛ : Scheme) := ⟨y (IsLocalRing.closedPoint Λ)⟩
  let : IsIntegral Xₛ := isIntegral_of_isOpenImmersion j
  let : IsNormalIntegral Z := Smooth.isNormalIntegral_of_isIntegral d
  let : IsNormalIntegral Xₛ := IsNormalIntegral.of_isOpenImmersion j
  let : IsLocallyNoetherian Xₛ := LocallyOfFiniteType.isLocallyNoetherian (j ≫ d)
  let : IsNoetherian Z := LocallyOfFiniteType.isNoetherian d
  let : TopologicalSpace.NoetherianSpace (Xₛ : Scheme) :=
    j.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let : Algebra k Z.functionField := (baseToFunctionField d).toAlgebra
  let M := CurveModel.ofSmoothProperCurve d
  let : IsNormalIntegral M.C := inferInstanceAs (IsNormalIntegral Z)
  let e : M.C ≅ Z := Iso.refl _
  let jM : Xₛ ⟶ M.C := j
  let : IsOpenImmersion jM := inferInstanceAs (IsOpenImmersion j)
  let : QuasiCompact jM := inferInstanceAs (QuasiCompact j)
  let : QuasiSeparated jM := inferInstanceAs (QuasiSeparated j)
  have hSquare : b ≫ O.ι = jM ≫ e.hom ≫ Limits.pullback.fst c s := by
    change b ≫ O.ι = (coefficientModelMap s c O.ι ≫ (pullbackSymmetry s c).hom) ≫
      (𝟙 Z) ≫ Limits.pullback.fst c s
    rw [Category.id_comp, Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact (pullback.lift_snd _ _ _).symm
  have hLift := exists_completedDVR_relativeTameAbelianLift_at_geometricPoints
    R p c I O hO M e jM hSquare x y
  obtain ⟨r, rₚ, hr, hp⟩ := hLift
  obtain ⟨hSurj, hP, _⟩ := relativeAbelianSpecialization_primaryKernel
    R p c I O hO x y t d j r rₚ hr hp
  exact ⟨inferInstance, inferInstance, hDim, inferInstance, r, rₚ, hr, hp, hSurj, hP⟩

end AnabelianGeometry.WeightFiltration
