module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryCount
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameBoundaryInertiaBasic
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameBoundaryInertiaFamily
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaLiteralAction
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaIntrinsicAction

/-! # The original geometric cusp points and their closed tame inertia groups -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale
open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration
open SchemeTheory ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open EtaleFundamentalGroups.Inertia

namespace EtaleFundamentalGroups.Tame

private theorem map_subgroup_of_intertwining {G H : Type*} [Group G] [Group H]
    (e : G →* H) (a : G →* G) (b : H →* H) (I J : Subgroup G)
    (he : ∀ x, b (e x) = e (a x)) (hI : I.map a = J) : (I.map e).map b = J.map e := by
  rw [Subgroup.map_map, show b.comp e = e.comp a from MonoidHom.ext he,
    ← Subgroup.map_map, hI]

private theorem map_intrinsicBoundary_of_lift
    (sigma sigma' : Set ℕ)
    {P Γ B : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [T2Space P] [TotallyDisconnectedSpace P] [Group Γ] [TopologicalSpace Γ]
    [MulAction Γ B] (projection : P →ₜ* Γ) [CompactSpace projection.toMonoidHom.ker]
    (surjectiveProjection : Function.Surjective projection)
    (inertia : B → Subgroup (AbelianProSigmaQuotient sigma' projection.toMonoidHom.ker))
    (conjugation : ∀ (a : P) (s : B),
      (inertia s).map (abelianConjugation sigma' projection.toMonoidHom.ker a).toMonoidHom =
        inertia (projection a • s))
    (g : Γ) (s : B) :
    let comparison := TwoPrimeSet.arithmeticAbelianGeometricEquiv sigma sigma' projection
    let action :=
      TwoPrimeSet.abelianFirstGaloisConjugation sigma sigma' projection surjectiveProjection
    ((inertia s).map comparison.toMonoidHom).map (action g).toMonoidHom =
      (inertia (g • s)).map comparison.toMonoidHom := by
  intro comparison action
  obtain ⟨a, rfl⟩ := surjectiveProjection g
  exact map_subgroup_of_intertwining comparison.toMonoidHom
    (abelianConjugation sigma' projection.toMonoidHom.ker a).toMonoidHom
    (action (projection a)).toMonoidHom
    (inertia s) (inertia (projection a • s))
    (TwoPrimeSet.abelianFirstGaloisConjugation_arithmeticAbelianGeometricEquiv
      sigma sigma' projection surjectiveProjection a)
    (conjugation a s)

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C X : Scheme} [IsIntegral C] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
  (c : C ⟶ Spec (.of k)) [IsProper c] [GeometricallyIntegral c]
  [SmoothOfRelativeDimension 1 c] (j : X ⟶ C) [IsOpenImmersion j]

local notation "b" => Spec.algebraMap k κ
local notation "Y" => (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)
local notation "F" => Scheme.functionField Y
local notation "p" => Limits.pullback.snd b (j ≫ c)
local notation "M" => originalGeometricOpenPairModel k κ c j
local notation "i" => coefficientModelMap b c j
local notation "S" => CurveModel.openBoundaryPlaces M i
local notation "B" => GeometricBoundaryPoint k κ c j
local notation "E" => originalGeometricBoundaryEquiv k κ c j

variable (Ω : Type) [Field Ω]
  [Algebra (Limits.pullback (Spec.algebraMap k κ) (j ≫ c)).functionField Ω]
  [IsSepClosure (Limits.pullback (Spec.algebraMap k κ) (j ≫ c)).functionField Ω] [IsSepClosed Ω]
  [∀ v : OriginalGeometricBoundaryPlace k κ c j, Algebra v.val.toValuationSubring Ω]
  [∀ v : OriginalGeometricBoundaryPlace k κ c j, IsScalarTower v.val.toValuationSubring
    (Limits.pullback (Spec.algebraMap k κ) (j ≫ c)).functionField Ω]
  (Q : ∀ v : OriginalGeometricBoundaryPlace k κ c j,
    Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))

local notation "y" => Scheme.genericExtensionMorphism Y Ω
local notation "x" => y ≫ p
local notation "π" => tameArithmeticProjection k κ c j x
local notation "D" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π)

variable (sigma sigma' : Set ℕ)

local notation "T" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (TwoPrimeSet.arithmeticAbelianProjection sigma sigma' π))
local notation "eA" => TwoPrimeSet.arithmeticAbelianGeometricEquiv sigma sigma' π

/-- The same subgroup in the intrinsic first arithmetic quotient. -/
def intrinsicGeometricBoundaryInertia (s : B) : ClosedSubgroup T := by
  let H := originalGeometricBoundaryInertia k κ c j Ω Q sigma' s
  exact ⟨(H : Subgroup _).map (eA).toMonoidHom,
    (eA).toHomeomorph.isClosedMap _ H.isClosed'⟩

/-- Intrinsic boundary inertia is the image of the original inertia subgroup. -/
theorem intrinsicGeometricBoundaryInertia_toSubgroup (s : B) :
    (intrinsicGeometricBoundaryInertia k κ c j Ω Q sigma sigma' s : Subgroup T) =
      (originalGeometricBoundaryInertia k κ c j Ω Q sigma' s : Subgroup _).map (eA).toMonoidHom :=
  rfl

/-- In the first arithmetic quotient each inertia representative is mapped
by the original geometric tame projection followed by the first projection. -/
theorem intrinsicGeometricBoundaryInertia_subgroup (s : B) :
    (intrinsicGeometricBoundaryInertia k κ c j Ω Q sigma sigma' s : Subgroup T) =
      (genericPlaceInertia Y (E s).val (Q (E s))).map
        ((TwoPrimeSet.abelianFirstGeometricMap sigma sigma' π).comp
          (geometricTameArithmeticProjection k κ c j y)).toMonoidHom := by
  let q := geometricTameArithmeticProjection k κ c j y
  let m := (AbelianProSigmaQuotient.mk sigma' D).comp q
  let H : Subgroup π₁ᵉᵗ(y) := genericPlaceInertia Y (E s).val (Q (E s))
  change (H.map m.toMonoidHom).map (eA).toMonoidHom = _
  rw [Subgroup.map_map]
  congr 1

variable [∀ v, (Q v).IsMaximal]

omit [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsIntegral C]
  [CompactSpace X] [QuasiSeparatedSpace X] in
private theorem originalGeometricBoundary_modelField
    (a : F) : (i).denseFieldMap (Scheme.Hom.denseRange_of_isOpenImmersion i)
      ((M).ffEquiv a) = a := by
  exact (i).functionFieldRingEquivOfIsOpenImmersion.apply_symm_apply a

variable [IsCurveOver κ (Limits.pullback (Spec.algebraMap k κ) (j ≫ c)).functionField]
  [CompactSpace (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  [Algebra κ Ω] [∀ v : OriginalGeometricBoundaryPlace k κ c j,
    IsScalarTower κ v.val.toValuationSubring Ω]

/-- A retained invertible prime separates all the original cusps once
the original geometric boundary has at least three points. -/
theorem intrinsicGeometricBoundaryInertia_injective
    (ℓ : ℕ) [Fact ℓ.Prime] (hm : ℓ ∈ sigma') (hℓ : IsUnit (ℓ : k))
    (hcard : 3 ≤ Nat.card B) : Function.Injective (fun s : B =>
      (intrinsicGeometricBoundaryInertia k κ c j Ω Q sigma sigma' s : Subgroup T)) := by
  let : Finite B := finite_geometricBoundaryPoint k κ c j
  let : Finite S := Finite.of_equiv B E
  have hcard' : 3 ≤ Nat.card S := (Nat.card_congr E) ▸ hcard
  have hfield : algebraMap F F = ((i).denseFieldMap
      (Scheme.Hom.denseRange_of_isOpenImmersion i)).comp (M).ffEquiv.toRingHom := by
    ext a
    exact (originalGeometricBoundary_modelField k κ c j a).symm
  let iM : Y ⟶ (M).C := i
  let : IsOpenImmersion iM := inferInstanceAs (IsOpenImmersion i)
  have hinj := boundaryInertiaProSigma_injective k κ c j M iM Q sigma'
    (Scheme.Hom.denseRange_of_isOpenImmersion i) hfield ℓ hm hℓ hcard'
  intro s t h
  apply (E).injective
  apply hinj
  exact Subgroup.map_injective (f := (eA).toMonoidHom) (eA).injective h

variable [Algebra k Ω] [IsScalarTower k κ Ω]

omit [IsCurveOver κ (Limits.pullback (Spec.algebraMap k κ) (j ≫ c)).functionField]
  [CompactSpace (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  [∀ v : OriginalGeometricBoundaryPlace k κ c j, IsScalarTower κ v.val.toValuationSubring Ω] in
/-- On the native abelian quotient a lift acts on the inertia family by
the actual Galois action of its original arithmetic label. -/
theorem originalGeometricBoundaryInertia_conjugation
    (hcoef : y ≫ Limits.pullback.fst b (j ≫ c) = ξ κ Ω)
    (hactual : x ≫ (j ≫ c) = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
      ((nonempty_fiber_iso (x ≫ (j ≫ c)) (ξ k κ)).some).symm)
    (a : π₁ᵗ(c, j, x)) (s : B) :
    let : MulAction Gal(κ/k) B := geometricBoundaryAction k κ c j
    let I := originalGeometricBoundaryInertia k κ c j Ω Q sigma'
    (I s : Subgroup _).map (abelianConjugation sigma' D a).toMonoidHom =
      (I (π a • s) : Subgroup _) := by
  intro act I
  let Cg := originalGeometricOpenPairModelIso k κ c j
  have hCg : Cg.hom ≫ Limits.pullback.snd c b = (M).toBase :=
    pullbackSymmetry_hom_comp_snd b c
  let iM : Y ⟶ (M).C := i
  let : IsOpenImmersion iM := inferInstanceAs (IsOpenImmersion i)
  have hpr : Cg.hom ≫ Limits.pullback.fst c b = Limits.pullback.snd b c :=
    pullbackSymmetry_hom_comp_fst b c
  have hproj : iM ≫ Cg.hom ≫ Limits.pullback.fst c b = p ≫ j :=
    (congrArg (fun f : (M).C ⟶ C => iM ≫ f) hpr).trans
      (originalGeometricOpen_projection k κ c j)
  have hbase : iM ≫ (M).toBase = Limits.pullback.fst b (j ≫ c) :=
    originalGeometricOpen_structure k κ c j
  have hrange : Set.range iM = (Cg.hom ≫ Limits.pullback.fst c b) ⁻¹' Set.range j :=
    (range_originalGeometricOpen k κ c j).trans
      (congrArg (fun f : (M).C ⟶ C => f ⁻¹' Set.range j) hpr).symm
  exact literalBoundaryInertia_tameProSigma_galois k κ c j M Cg hCg iM
    (Scheme.Hom.denseRange_of_isOpenImmersion iM) hproj hbase hrange
    (originalGeometricBoundary_modelField k κ c j) Ω Q sigma' hcoef hactual halign a s

-- The subgroup maps use the original profinite and quotient topologies.
omit [IsCurveOver κ (Limits.pullback (Spec.algebraMap k κ) (j ≫ c)).functionField]
  [CompactSpace (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  [∀ v : OriginalGeometricBoundaryPlace k κ c j, IsScalarTower κ v.val.toValuationSubring Ω] in
/-- The intrinsic marked Galois action sends each original cusp inertia
subgroup to the subgroup at the actual conjugate cusp. -/
theorem intrinsicGeometricBoundaryInertia_galois
    (hsurj : Function.Surjective π)
    (hcoef : y ≫ Limits.pullback.fst b (j ≫ c) = ξ κ Ω)
    (hactual : x ≫ (j ≫ c) = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
      ((nonempty_fiber_iso (x ≫ (j ≫ c)) (ξ k κ)).some).symm) :
    let : MulAction Gal(κ/k) B := geometricBoundaryAction k κ c j
    let action : Gal(κ/k) →* MulAut T :=
      TwoPrimeSet.abelianFirstGaloisConjugation sigma sigma' π hsurj
    let inertia : B → Subgroup T :=
      fun s => intrinsicGeometricBoundaryInertia k κ c j Ω Q sigma sigma' s
    ∀ (g : Gal(κ/k)) (s : B), (inertia s).map (action g).toMonoidHom = inertia (g • s) := by
  intro boundaryAction action inertia g s
  let I := originalGeometricBoundaryInertia k κ c j Ω Q sigma'
  have hI (a : π₁ᵗ(c, j, x)) (t : B) :=
    originalGeometricBoundaryInertia_conjugation k κ c j Ω Q sigma' hcoef hactual halign a t
  exact map_intrinsicBoundary_of_lift sigma sigma' π hsurj
    (fun t : B => (I t).toSubgroup) hI g s

end EtaleFundamentalGroups.Tame
