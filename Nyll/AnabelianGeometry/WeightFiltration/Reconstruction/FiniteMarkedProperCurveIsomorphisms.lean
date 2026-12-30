/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusIso
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusOriginalBase
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.AffineMarkedPoleComplement
public import Nyll.AlgebraicCurves.Cohomology.ModulesInvertibleFiniteSections
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleBasisGeneration
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleBasisActualRigidity
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FiniteMarkedSinglePoleAlgebraIsomorphisms
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleChartTransport

/-! # Finiteness of marked proper geometric curve isomorphisms -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.TwoAffineOpenCover
open AlgebraicCurve AlgebraicCurves.RelativeDivisors CategoryTheory

namespace AnabelianGeometry.WeightFiltration

universe u

private theorem remainingMark_lies_in_poleComplement
    {K M : Type u} [Field K] {X : Scheme.{u}} (c : X ⟶ Spec (.of K)) [IsSeparated c]
    (s : M → (Spec (.of K) ⟶ X)) (hs : ∀ i, s i ≫ c = 𝟙 _)
    (hDistinct : Function.Injective (fun i => s i (IsLocalRing.closedPoint K)))
    (m : M) (n : ℕ) (hn : n ≠ 0) (j : {i // i ≠ m}) :
    ⊤ ≤ (s j.val) ⁻¹ᵁ ((s m).ker ^ n).supportComplement := by
  let : IsClosedImmersion (s m) := isClosedImmersion_of_comp_eq_id c (s m) (hs m)
  intro z _
  change s j.val z ∉ (((s m).ker ^ n).support : Set X)
  rw [Scheme.IdealSheafData.support_pow _ n hn, Scheme.Hom.support_ker,
    (s m).isClosedEmbedding.isClosed_range.closure_eq]
  rintro ⟨w, hw⟩
  apply j.property
  apply hDistinct
  calc
    s j.val (IsLocalRing.closedPoint K) = s j.val z := congrArg (s j.val) (Subsingleton.elim _ _)
    _ = s m w := hw.symm
    _ = s m (IsLocalRing.closedPoint K) := congrArg (s m) (Subsingleton.elim _ _)

/-- There are only finitely many actual coefficient-linear isomorphisms of
these split marked proper geometric curves preserving all the given marks. -/
theorem finite_markedProperCurveIso_of_hyperbolic
    {K M : Type u} [Field K] [IsAlgClosed K] [CharZero K] [Fintype M]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (c : X ⟶ Spec (.of K)) (d : Y ⟶ Spec (.of K)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (s : M → (Spec (.of K) ⟶ X)) (t : M → (Spec (.of K) ⟶ Y))
    (hs : ∀ i, s i ≫ c = 𝟙 _) (ht : ∀ i, t i ≫ d = 𝟙 _)
    (hDistinctS : Function.Injective (fun i => s i (IsLocalRing.closedPoint K)))
    (hDistinctT : Function.Injective (fun i => t i (IsLocalRing.closedPoint K)))
    (m : M)
    (hHyper : 2 < 2 * SmoothProperCurve.geometricGenus K c + Fintype.card M)
    [Nonempty (s m).ker.supportComplement] [Nonempty (t m).ker.supportComplement] :
    Finite {E : Y ≅ X // E.hom ≫ c = d ∧ ∀ i, t i ≫ E.hom = s i} := by
  by_cases h : ∃ E : Y ≅ X, E.hom ≫ c = d
  case neg =>
    have : IsEmpty {E : Y ≅ X // E.hom ≫ c = d ∧ ∀ i, t i ≫ E.hom = s i} :=
      ⟨fun a => h ⟨a.val, a.property.1⟩⟩
    infer_instance
  obtain ⟨E₀, hE₀⟩ := h
  let SX := (s m).ker.supportComplement
  let TY := (t m).ker.supportComplement
  have hSX : IsAffineOpen SX := by
    simpa only [SX, pow_one] using isAffineOpen_markedPoleComplement c (s m) (hs m) 1 one_ne_zero
  have hTY : IsAffineOpen TY := by
    simpa only [TY, pow_one] using isAffineOpen_markedPoleComplement d (t m) (ht m) 1 one_ne_zero
  obtain ⟨N₁, hGen₁⟩ := exists_markedPoleBasis_affinePresentation c (s m) (hs m) hSX
  obtain ⟨N₂, hGen₂⟩ := exists_markedPoleBasis_affinePresentation d (t m) (ht m) hTY
  let : Algebra K X.functionField := (baseToFunctionField c).toAlgebra
  let : Algebra K Y.functionField := (baseToFunctionField d).toAlgebra
  let n := N₁ + N₂ + 2 * genusFF K X.functionField + 2 * genusFF K Y.functionField + 1
  have hn : 0 < n := by dsimp only [n]; omega
  let I := (s m).ker ^ n
  let J := (t m).ker ^ n
  let U := I.supportComplement
  let V := J.supportComplement
  have hUeq : U = SX := by
    change ((s m).ker ^ n).support.compl = (s m).ker.support.compl
    rw [Scheme.IdealSheafData.support_pow _ n hn.ne']
  have hVeq : V = TY := by
    change ((t m).ker ^ n).support.compl = (t m).ker.support.compl
    rw [Scheme.IdealSheafData.support_pow _ n hn.ne']
  let : Nonempty U := hUeq.symm ▸ (inferInstance : Nonempty SX)
  let : Nonempty V := hVeq.symm ▸ (inferInstance : Nonempty TY)
  have hU : IsAffineOpen U := hUeq.symm ▸ hSX
  have hV : IsAffineOpen V := hVeq.symm ▸ hTY
  let : Algebra K Γ(X, U) := algebraOfHom c U
  let : Algebra K Γ(Y, V) := algebraOfHom d V
  let : Module K Γ(I.invModule, ⊤) := moduleSectionsOfHom c I.invModule ⊤
  let : Module K Γ(J.invModule, ⊤) := moduleSectionsOfHom d J.invModule ⊤
  have hI : I.IsInvertible := (Scheme.Hom.isInvertible_ker_of_comp_eq_id (s m) (hs m)).pow n
  have hJ : J.IsInvertible := (Scheme.Hom.isInvertible_ker_of_comp_eq_id (t m) (ht m)).pow n
  let : Module.Finite K Γ(I.invModule, ⊤) :=
    Scheme.Modules.IsInvertible.finite_sections_of_isProper K c I.invModule
      hI.isInvertible_invModule
  let : Module.Finite K Γ(J.invModule, ⊤) :=
    Scheme.Modules.IsInvertible.finite_sections_of_isProper K d J.invModule
      hJ.isInvertible_invModule
  let B := ULift.{u} (Fin (Module.finrank K Γ(I.invModule, ⊤)))
  let B' := ULift.{u} (Fin (Module.finrank K Γ(J.invModule, ⊤)))
  let b : Module.Basis B K Γ(I.invModule, ⊤) :=
    (Module.finBasis K Γ(I.invModule, ⊤)).reindex Equiv.ulift.symm
  let b' : Module.Basis B' K Γ(J.invModule, ⊤) :=
    (Module.finBasis K Γ(J.invModule, ⊤)).reindex Equiv.ulift.symm
  let a i := markedPoleSectionFunction I hI (b i)
  let a' i := markedPoleSectionFunction J hJ (b' i)
  have hN₁ : N₁ ≤ n := by dsimp only [n]; omega
  have hN₂ : N₂ ≤ n := by dsimp only [n]; omega
  obtain ⟨ra, ha, hka⟩ := hGen₁ n hN₁ hn.ne' B hI b
  obtain ⟨rb, hb, hkb⟩ := hGen₂ n hN₂ hn.ne' B' hJ b'
  obtain ⟨P, _, hP, hli, _⟩ := markedPoleSectionBasis_affineChart c (s m) (hs m) n hn.ne' I rfl hI b
  obtain ⟨Q, _, hQ, hli', _⟩ :=
    markedPoleSectionBasis_affineChart d (t m) (ht m) n hn.ne' J rfl hJ b'
  let inU := remainingMark_lies_in_poleComplement c s hs hDistinctS m n hn.ne'
  let inV := remainingMark_lies_in_poleComplement d t ht hDistinctT m n hn.ne'
  let p (i : {j // j ≠ m}) := affineMarkedSectionEvaluation c (s i.val) (hs i.val) U (inU i)
  let q (i : {j // j ≠ m}) := affineMarkedSectionEvaluation d (t i.val) (ht i.val) V (inV i)
  have hLargeX : 2 * genusFF K X.functionField ≤ n := by dsimp only [n]; omega
  have hLargeY : 2 * genusFF K Y.functionField ≤ n := by dsimp only [n]; omega
  have hgX : SmoothProperCurve.geometricGenus K c = genusFF K X.functionField :=
    SmoothProperCurve.geometricGenus_eq_nativeFunctionField K c
  have hgY : SmoothProperCurve.geometricGenus K c = genusFF K Y.functionField :=
    (SmoothProperCurve.geometricGenus_eq_of_iso K d c E₀ hE₀).symm.trans
      (SmoothProperCurve.geometricGenus_eq_nativeFunctionField K d)
  have hStableX : 0 < (Fintype.card M : ℤ) + 2 * (genusFF K X.functionField : ℤ) - 2 := by omega
  have hStableY : 0 < (Fintype.card M : ℤ) + 2 * (genusFF K Y.functionField : ℤ) - 2 := by omega
  have hDX := derivation_eq_zero_of_actual_markedPoleBasis c s hs hDistinctS m n hn
    I rfl hI hU inU hLargeX hStableX b
  have hDY := derivation_eq_zero_of_actual_markedPoleBasis d t ht hDistinctT m n hn
    J rfl hJ hV inV hLargeY hStableY b'
  let ChartIso := {E : Γ(X, U) ≃ₐ[K] Γ(Y, V) //
    (∀ i, (q i).comp E.toAlgHom = p i) ∧
    (∀ i, E (a i) ∈ Submodule.span K (Set.range a')) ∧
    ∀ i, E.symm (a' i) ∈ Submodule.span K (Set.range a)}
  have hFinite : Finite ChartIso := finite_markedSinglePoleAlgebraIsomorphisms
    c d U V hU hV P Q hP hQ a a' ra rb p q ha hb hka hkb hli hli' hDX hDY
  let ModelIso := {E : Y ≅ X // E.hom ≫ c = d ∧ ∀ i, t i ≫ E.hom = s i}
  have hChoice (F : ModelIso) := exists_markedPoleChartAlgEquiv_of_iso c d F.val F.property.1
    s t hs ht F.property.2 m n hI hJ b b' inU inV
  choose hChart e hMap hMarks hFwd hInv using hChoice
  let map (F : ModelIso) : ChartIso := ⟨e F, hMarks F, hFwd F, hInv F⟩
  refine Finite.of_injective map fun F G hFG => ?_
  have hMaps : F.val.hom.appLE U V (hChart F).ge = G.val.hom.appLE U V (hChart G).ge := by
    apply CommRingCat.hom_ext
    ext x
    exact (hMap F x).symm.trans ((congrArg (fun l : ChartIso => l.val x) hFG).trans (hMap G x))
  have hDense : IsDominant hV.fromSpec := by
    constructor
    change Dense (Set.range hV.fromSpec)
    rw [hV.range_fromSpec]
    obtain ⟨x⟩ : Nonempty V := inferInstance
    exact V.isOpen.dense ⟨x.val, x.property⟩
  apply Subtype.ext
  apply Iso.ext
  apply ext_of_isDominant_of_isSeparated c (F.property.1.trans G.property.1.symm) hV.fromSpec
  rw [← hU.SpecMap_appLE_fromSpec F.val.hom hV (hChart F).ge,
    ← hU.SpecMap_appLE_fromSpec G.val.hom hV (hChart G).ge, hMaps]

/-- There are only finitely many actual coefficient-linear isomorphisms of
these split marked proper geometric curves preserving all the given marks. -/
theorem finite_markedProperCurveIso
    {K M : Type u} [Field K] [IsAlgClosed K] [CharZero K] [Fintype M]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (c : X ⟶ Spec (.of K)) (d : Y ⟶ Spec (.of K)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (s : M → (Spec (.of K) ⟶ X)) (t : M → (Spec (.of K) ⟶ Y))
    (hs : ∀ i, s i ≫ c = 𝟙 _) (ht : ∀ i, t i ≫ d = 𝟙 _)
    (hDistinctS : Function.Injective (fun i => s i (IsLocalRing.closedPoint K)))
    (hDistinctT : Function.Injective (fun i => t i (IsLocalRing.closedPoint K)))
    (m : M) (hCard : 3 ≤ Fintype.card M)
    [Nonempty (s m).ker.supportComplement] [Nonempty (t m).ker.supportComplement] :
    Finite {E : Y ≅ X // E.hom ≫ c = d ∧ ∀ i, t i ≫ E.hom = s i} := by
  exact finite_markedProperCurveIso_of_hyperbolic c d s t hs ht hDistinctS hDistinctT m
    (by omega)

end AnabelianGeometry.WeightFiltration
