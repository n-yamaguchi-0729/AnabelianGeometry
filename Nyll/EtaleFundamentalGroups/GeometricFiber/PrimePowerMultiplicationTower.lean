/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianUnitMonodromyKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPrimaryTateLinear
public import Nyll.EtaleFundamentalGroups.GeometricFiber.MarkedMultiplicationGalois
public import Nyll.EtaleFundamentalGroups.GeometricFiber.UnitSectionFiberComparison
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.TowerPointComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-! # Prime-power multiplication monodromy along the original coefficient tower -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale NeronModelInfra ProCGroups
open CategoryTheory CategoryTheory.Limits PreGaloisCategory

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

section Tower

variable {R F K : Type u} [CommRing R] [CommRing F] [Field K]
  [Algebra R F] [Algebra R K] [Algebra F K] [IsScalarTower R F K]
  {J : Scheme.{u}} {j : J ⟶ Spec (.of R)}
  (G : RelativeGroupLaw R j)

local notation "bRF" => Spec.algebraMap R F
local notation "bFK" => Spec.algebraMap F K
local notation "bRK" => Spec.algebraMap R K
local notation "jF" => pullback.snd j bRF
local notation "jFK" => pullback.snd jF bFK
local notation "jK" => pullback.snd j bRK
local notation "pF" => pullback.fst j bRF
local notation "pFK" => pullback.fst jF bFK
local notation "pK" => pullback.fst j bRK
local notation "GFK" => RelativeGroupLaw.baseChange bFK (RelativeGroupLaw.baseChange bRF G)
local notation "GK" => RelativeGroupLaw.baseChange bRK G

/-- The pasted coefficient square is the actual pullback over the original
ring and the final coefficient spectrum. -/
theorem relativeGroupBaseChangeTower_isPullback :
    IsPullback (pFK ≫ pF) jFK j bRK := by
  have h : bFK ≫ bRF = bRK :=
    AlgPoints.specMap_comp_algebraMap (IsScalarTower.toAlgHom R F K)
  rw [← h]
  exact (IsPullback.of_hasPullback jF bFK).paste_horiz (IsPullback.of_hasPullback j bRF)

/-- Compare the actual iterated generic group scheme with the direct generic group scheme. -/
def relativeGroupBaseChangeTowerIso :
    Limits.pullback jF bFK ≅ Limits.pullback j bRK :=
  (relativeGroupBaseChangeTower_isPullback (F := F) (K := K) (j := j)).isoPullback

local notation "E" => relativeGroupBaseChangeTowerIso (F := F) (K := K) (j := j)

/-- The comparison preserves the map to the original scheme. -/
theorem relativeGroupBaseChangeTowerIso_fst :
    (E).hom ≫ pK = pFK ≫ pF :=
  (relativeGroupBaseChangeTower_isPullback (F := F) (K := K) (j := j)).isoPullback_hom_fst

/-- The comparison preserves the final coefficient projection. -/
theorem relativeGroupBaseChangeTowerIso_snd :
    (E).hom ≫ jK = jFK :=
  (relativeGroupBaseChangeTower_isPullback (F := F) (K := K) (j := j)).isoPullback_hom_snd

/-- Direct and iterated scalar base change give the same original multiplication morphism. -/
theorem relativeGroupBaseChangeTowerIso_schemeNsmul (n : ℕ) :
    (GFK).schemeNsmul n ≫ (E).hom = (E).hom ≫ (GK).schemeNsmul n := by
  let μ := G.schemeNsmul n
  let μF := (G.baseChange bRF).schemeNsmul n
  let μFK := (GFK).schemeNsmul n
  let μK := (GK).schemeNsmul n
  let e := (E).hom
  have hf : e ≫ pK = pFK ≫ pF := relativeGroupBaseChangeTowerIso_fst
  have hs : e ≫ jK = jFK := relativeGroupBaseChangeTowerIso_snd
  have hF : μF ≫ pF = pF ≫ μ :=
    (baseChange_schemeNsmul_comp_fst_and_eq_pullback_map bRF G n).1
  have hFK := baseChange_schemeNsmul_comp_fst_and_eq_pullback_map bFK (G.baseChange bRF) n
  have hK := baseChange_schemeNsmul_comp_fst_and_eq_pullback_map bRK G n
  have h₁ : μFK ≫ pFK = pFK ≫ μF := hFK.1
  have h₂ : μFK ≫ jFK = jFK := hFK.2.1
  have h₃ : μK ≫ pK = pK ≫ μ := hK.1
  have h₄ : μK ≫ jK = jK := hK.2.1
  apply Limits.pullback.hom_ext
  · change (μFK ≫ e) ≫ pK = (e ≫ μK) ≫ pK
    calc
      _ = μFK ≫ (pFK ≫ pF) :=
        (Category.assoc _ _ _).trans (congrArg (μFK ≫ ·) hf)
      _ = (μFK ≫ pFK) ≫ pF := (Category.assoc _ _ _).symm
      _ = (pFK ≫ μF) ≫ pF := congrArg (· ≫ pF) h₁
      _ = pFK ≫ (pF ≫ μ) :=
        (Category.assoc _ _ _).trans (congrArg (pFK ≫ ·) hF)
      _ = (e ≫ pK) ≫ μ :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ μ) hf.symm)
      _ = e ≫ (μK ≫ pK) :=
        (Category.assoc _ _ _).trans (congrArg (e ≫ ·) h₃.symm)
      _ = _ := (Category.assoc _ _ _).symm
  · change (μFK ≫ e) ≫ jK = (e ≫ μK) ≫ jK
    calc
      _ = μFK ≫ jFK :=
        (Category.assoc _ _ _).trans (congrArg (μFK ≫ ·) hs)
      _ = jFK := h₂
      _ = e ≫ jK := hs.symm
      _ = e ≫ (μK ≫ jK) := congrArg (e ≫ ·) h₄.symm
      _ = _ := (Category.assoc _ _ _).symm

/-- The unit point on the iterated base change of the original group scheme. -/
abbrev relativeGroupBaseChangeTowerIteratedUnit :
    Spec (CommRingCat.of K) ⟶ Limits.pullback jF bFK :=
  Subtype.val (RelativeGroupLaw.one GFK (𝟙 (Spec (CommRingCat.of K))))

/-- The unit point on the direct base change to the final coefficients. -/
abbrev relativeGroupBaseChangeTowerDirectUnit :
    Spec (CommRingCat.of K) ⟶ Limits.pullback j bRK :=
  Subtype.val (RelativeGroupLaw.one GK (𝟙 (Spec (CommRingCat.of K))))

/-- The canonical scheme comparison preserves the actual marked unit point. -/
theorem relativeGroupBaseChangeTowerIso_unit :
    relativeGroupBaseChangeTowerIteratedUnit (F := F) (K := K) G ≫ (E).hom =
      relativeGroupBaseChangeTowerDirectUnit (K := K) G := by
  let e := (E).hom
  let unitR := Subtype.val (G.one (𝟙 (Spec (CommRingCat.of R))))
  let GF := G.baseChange bRF
  let unitF := Subtype.val (GF.one (𝟙 (Spec (CommRingCat.of F))))
  let unitFK := relativeGroupBaseChangeTowerIteratedUnit (F := F) (K := K) G
  let unitK := relativeGroupBaseChangeTowerDirectUnit (K := K) G
  have hbc : bFK ≫ bRF = bRK :=
    AlgPoints.specMap_comp_algebraMap (IsScalarTower.toAlgHom R F K)
  have huF : unitF ≫ pF = bRF ≫ unitR :=
    (baseChange_unit_point_fst G bRF (𝟙 _)).trans
      (congrArg (· ≫ unitR) (Category.id_comp bRF))
  have huFK : unitFK ≫ pFK = bFK ≫ unitF :=
    (baseChange_unit_point_fst GF bFK (𝟙 _)).trans
      (congrArg (· ≫ unitF) (Category.id_comp bFK))
  have huK : unitK ≫ pK = bRK ≫ unitR :=
    (baseChange_unit_point_fst G bRK (𝟙 _)).trans
      (congrArg (· ≫ unitR) (Category.id_comp bRK))
  have hf : e ≫ pK = pFK ≫ pF := relativeGroupBaseChangeTowerIso_fst
  have hs : e ≫ jK = jFK := relativeGroupBaseChangeTowerIso_snd
  apply Limits.pullback.hom_ext
  · change (unitFK ≫ e) ≫ pK = unitK ≫ pK
    calc
      _ = unitFK ≫ (pFK ≫ pF) :=
        (Category.assoc _ _ _).trans (congrArg (unitFK ≫ ·) hf)
      _ = (unitFK ≫ pFK) ≫ pF := (Category.assoc _ _ _).symm
      _ = (bFK ≫ unitF) ≫ pF := congrArg (· ≫ pF) huFK
      _ = bFK ≫ (bRF ≫ unitR) :=
        (Category.assoc _ _ _).trans (congrArg (bFK ≫ ·) huF)
      _ = bRK ≫ unitR :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ unitR) hbc)
      _ = _ := huK.symm
  · change (unitFK ≫ e) ≫ jK = unitK ≫ jK
    rw [Category.assoc, hs]
    exact ((GFK).one (𝟙 (Spec (CommRingCat.of K)))).property.trans
      ((GK).one (𝟙 (Spec (CommRingCat.of K)))).property.symm

-- The intermediate coefficient ring need not be a field.
local instance properTowerProjection [IsProper j] : IsProper (baseChangeStr bRF j) :=
  inferInstanceAs (IsProper (Limits.pullback.snd j bRF))

local instance smoothTowerProjection [Smooth j] : Smooth (baseChangeStr bRF j) :=
  inferInstanceAs (Smooth (Limits.pullback.snd j bRF))

section Monodromy

attribute [local instance] finiteEtaleOverCategory finiteEtaleHasPullbacksAlong
  finiteEtaleIsStableUnderBaseChangeAlong

open UnitMultiplication

variable [IsSepClosed K] [IsProper j] [Smooth j]
  (hc : G.IsCommutative) (a : unitIndices K)

local notation "hcFK" =>
  IsCommutative.baseChange bFK (IsCommutative.baseChange bRF hc)
local notation "hcK" => IsCommutative.baseChange bRK hc
local notation "unitFK" => relativeGroupBaseChangeTowerIteratedUnit (F := F) (K := K) G
local notation "unitK" => relativeGroupBaseChangeTowerDirectUnit (K := K) G
local notation "WFK" => cover GFK hcFK a
local notation "WK" => cover GK hcK a

/-- Actual multiplication covers commute with the two-step generic base change. -/
def relativeGroupTowerCoverMap : WFK ⟶ (FiniteEtale.pullback (E).hom).obj WK :=
  MorphismProperty.Over.homMk
    (pullback.lift (E).hom ((GFK).schemeNsmul (a.val : ℕ))
      (relativeGroupBaseChangeTowerIso_schemeNsmul G (a.val : ℕ)).symm)
    (pullback.lift_snd _ _ _)

/-- The actual monodromy point of the direct multiplication cover is the
image of the iterated monodromy point under the canonical scheme comparison. -/
theorem relativeGroupTowerCover_monodromy_toPoint (γ : π₁ᵉᵗ(unitFK)) :
    let g := pointedFundamentalGroupHom (E).hom unitFK unitK
      (relativeGroupBaseChangeTowerIso_unit G)
    (AlgPoints.toPoint (monodromy GK hcK a (g γ)).val).val =
      (AlgPoints.toPoint (monodromy GFK hcFK a γ).val).val ≫ (E).hom := by
  intro g
  let W := WFK
  let e := (E).hom
  let h := relativeGroupBaseChangeTowerIso_unit (F := F) (K := K) G
  let v := relativeGroupTowerCoverMap (F := F) (K := K) G hc a
  let τ (z : (fiber unitFK).obj W) : (fiber unitK).obj WK :=
    pointedPullbackFiberPoint e unitFK unitK h WK ((fiber unitFK).map v z)
  have hv (z : (fiber unitFK).obj W) :
      (fiberObjEquivHom unitK WK (τ z)).left =
        (fiberObjEquivHom unitFK W z).left ≫ e := by
    have hm := pointedPullbackFiberPoint_left e unitFK unitK h WK ((fiber unitFK).map v z)
    have hmap := congrArg
      (fun q : Over.mk unitFK ⟶ ((FiniteEtale.pullback e).obj WK).toComma => q.left)
      (fiberObjEquivHom_naturality unitFK v z)
    have hproj : v.left ≫ pullback.fst (WK).hom e = e := pullback.lift_fst _ _ _
    exact hm.trans ((congrArg (· ≫ pullback.fst (WK).hom e) hmap.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hproj)))
  have hτ0 : τ (unit GFK hcFK a) = unit GK hcK a := by
    apply (fiberObjEquivHom unitK WK).injective
    apply Over.OverMorphism.ext
    rw [hv, unit_eq_liftedPoint, unit_eq_liftedPoint, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact h
  have hτγ : τ (γ • unit GFK hcFK a) = g γ • τ (unit GFK hcFK a) := by
    change pointedPullbackFiberPoint e unitFK unitK h WK
      ((fiber unitFK).map v (γ • unit GFK hcFK a)) = _
    rw [← mulAction_naturality (fiber unitFK) γ v (unit GFK hcFK a)]
    exact pointedPullbackFiberPoint_smul e unitFK unitK h WK
      ((fiber unitFK).map v (unit GFK hcFK a)) γ
  change (AlgPoints.toPoint (fiberEquivTorsion GK hcK a (g γ • unit GK hcK a)).val).val =
    (AlgPoints.toPoint (fiberEquivTorsion GFK hcFK a (γ • unit GFK hcFK a)).val).val ≫ e
  rw [fiberEquivTorsion_toPoint, fiberEquivTorsion_toPoint, ← hτ0, ← hτγ]
  exact hv _

end Monodromy

end Tower

section PrimePower

open UnitMultiplication

attribute [local instance] properTowerProjection smoothTowerProjection

variable {R F K : Type} [CommRing R] [CommRing F] [Field K]
  [Algebra R F] [Algebra R K] [Algebra F K] [IsScalarTower R F K]
  {J : Scheme} {j : J ⟶ Spec (.of R)} [IsProper j] [Smooth j]
  (G : RelativeGroupLaw R j) (hc : G.IsCommutative)
  [IsSepClosed K] [CharZero K]

local notation "bRF" => Spec.algebraMap R F
local notation "bFK" => Spec.algebraMap F K
local notation "bRK" => Spec.algebraMap R K
local notation "jF" => Limits.pullback.snd j bRF
local notation "pF" => Limits.pullback.fst j bRF
local notation "pFK" => Limits.pullback.fst jF bFK
local notation "pK" => Limits.pullback.fst j bRK
local notation "GFK" => RelativeGroupLaw.baseChange bFK (RelativeGroupLaw.baseChange bRF G)
local notation "GK" => RelativeGroupLaw.baseChange bRK G
local notation "E" => relativeGroupBaseChangeTowerIso (F := F) (K := K) (j := j)
local notation "hcFK" => IsCommutative.baseChange bFK (IsCommutative.baseChange bRF hc)
local notation "hcK" => IsCommutative.baseChange bRK hc
local notation "unitFK" => relativeGroupBaseChangeTowerIteratedUnit (F := F) (K := K) G
local notation "unitK" => relativeGroupBaseChangeTowerDirectUnit (K := K) G

/-- The literal Tate monodromy after the intermediate change of base agrees
with the direct literal Tate monodromy after projecting to original points. -/
theorem originalPrimePowerTateHom_baseChangeTower (p : ℕ) [Fact p.Prime]
    (γ : π₁ᵉᵗ(unitFK)) :
    let g := pointedFundamentalGroupHom (E).hom unitFK unitK
      (relativeGroupBaseChangeTowerIso_unit G)
    let GF : RelativeGroupLaw F jF := RelativeGroupLaw.baseChange bRF G
    let hcF : GF.IsCommutative := IsCommutative.baseChange bRF hc
    let P : RelativeGroupLaw.AlgPoints GF hcF K ≃+ G.AlgPoints hc K :=
      G.algPointsBaseChangeEquivOfTower (S := F) hc
    (originalPrimePowerTateHom G hc p (g γ)).toAdd =
      TateModule.congr p P (originalPrimePowerTateHom GF hcF p γ).toAdd := by
  intro g GF hcF P
  rw [originalPrimePowerTateHom_apply, originalPrimePowerTateHom_apply]
  apply Subtype.ext
  funext m
  let n := primePowerUnitIndex p
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) : IsUnit (p : K)) m
  let I := GF.algPointsBaseChangeEquiv hcF GFK hcFK (fun _ _ _ => rfl)
  let D := G.algPointsBaseChangeEquiv hc GK hcK (fun _ _ _ => rfl)
  let aDirect := monodromy GK hcK n (g γ)
  let aIter := monodromy GFK hcFK n γ
  change D aDirect.val = P (I aIter.val)
  apply AlgPoints.toPoint_injective
  apply Subtype.ext
  have hD := G.algPointsBaseChangeEquiv_toPoint hc GK hcK
    (fun _ _ _ => rfl) aDirect.val
  have hI := GF.algPointsBaseChangeEquiv_toPoint hcF GFK hcFK
    (fun _ _ _ => rfl) aIter.val
  have hP := G.algPointsBaseChangeEquivOfTower_toPoint hc (I aIter.val)
  have hM := relativeGroupTowerCover_monodromy_toPoint G hc n γ
  change (AlgPoints.toPoint (D aDirect.val)).val =
    (AlgPoints.toPoint (P (I aIter.val))).val
  rw [hD, hP, hI]
  change (AlgPoints.toPoint aDirect.val).val ≫ pK =
    ((AlgPoints.toPoint aIter.val).val ≫ pFK) ≫ pF
  have hM' : (AlgPoints.toPoint aDirect.val).val =
      (AlgPoints.toPoint aIter.val).val ≫ (E).hom := hM
  let point := (AlgPoints.toPoint aIter.val).val
  have hproj : (E).hom ≫ pK = pFK ≫ pF := relativeGroupBaseChangeTowerIso_fst
  exact (congrArg (· ≫ pK) hM').trans ((Category.assoc _ _ _).trans
    ((congrArg (point ≫ ·) hproj).trans (Category.assoc _ _ _).symm))

end PrimePower

end GoodReductionJacobian.RelativeGroupLaw
