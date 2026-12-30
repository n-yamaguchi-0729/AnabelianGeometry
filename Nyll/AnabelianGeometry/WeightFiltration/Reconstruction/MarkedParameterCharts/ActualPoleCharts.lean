/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ChosenPlaceMarkedModels
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CommonMarkedPoleCoefficientAlgebra
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitMarkedOpenModel
public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral
public import Mathlib.RingTheory.Adjoin.Tower

/-! # Common affine marked pole charts for both number-field curves -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicCurves.RelativeDivisors CategoryTheory CategoryTheory.Limits
open AnabelianGeometry.WeightFiltration EtaleFundamentalGroups

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

/-- A split marked model carrying the actual comparison with the original proper and open
curves. The labels are the given marks on the original curve. -/
structure MarkedOpenModel
    (R : Type) [CommRing R] {E : Type} [Field E] [Algebra R E]
    {C X : Scheme} (c : C ⟶ Spec (.of E)) (j : X ⟶ C)
    {M : Type} (s : M → (Spec (.of E) ⟶ C)) where
  /-- The proper total scheme of the model. -/
  total : Scheme
  /-- The model's structure map. -/
  base : total ⟶ Spec (.of R)
  /-- The comparison from the literal proper curve. -/
  comparison : C ⟶ total
  /-- The sections indexed by the original marks. -/
  marks : M → (Spec (.of R) ⟶ total)
  /-- The ideal sheaf defining the marked divisor. -/
  boundary : total.IdealSheafData
  /-- The comparison from the literal open curve. -/
  openComparison : X ⟶ (boundary.supportComplement : Scheme)
  /-- Properness of the model. -/
  proper : IsProper base
  /-- Smoothness of relative dimension one. -/
  smooth : SmoothOfRelativeDimension 1 base
  /-- Geometric connectedness of the fibres. -/
  connected : GeometricallyConnected base
  /-- The Cartesian comparison square for the proper curve. -/
  properSquare : IsPullback comparison c base (Spec.algebraMap R E)
  /-- Each mark is a section over the coefficient ring. -/
  markSection : ∀ m, marks m ≫ base = 𝟙 _
  /-- The marked sections are distinct in every fibre. -/
  marksDistinct : ∀ z : Spec (.of R), Function.Injective (fun m => marks m z)
  /-- The sections restrict to the specified original marks. -/
  marksCompare : ∀ m, s m ≫ comparison = Spec.algebraMap R E ≫ marks m
  /-- The marked divisor is finite étale over the coefficient ring. -/
  boundaryFiniteEtale : IsFiniteEtale (boundary.subschemeι ≫ base)
  /-- The support of the divisor is the union of the marked sections. -/
  boundarySupport : (boundary.support : Set total) = ⋃ m, Set.range (marks m)
  /-- The open and proper comparisons commute with the open immersions. -/
  openSquareComm : openComparison ≫ boundary.supportComplement.ι = j ≫ comparison
  /-- The Cartesian comparison square for the open curve. -/
  openSquare : IsPullback (j ≫ c) openComparison (Spec.algebraMap R E)
    (boundary.supportComplement.ι ≫ base)

section OneCurve

variable {E R : Type} [Field E] [CommRing R] [Algebra R E] {C X : Scheme}
  (c : C ⟶ Spec (.of E)) (j : X ⟶ C) [IsOpenImmersion j]
  {I : Type} [Finite I] (s : I → (Spec (.of E) ⟶ C))
  (hs : ∀ m, s m ≫ c = 𝟙 _) (hX : (Set.range j)ᶜ = ⋃ m, Set.range (s m))

include hX in
private theorem nonempty_markedOpenModel
    (hModel : HasSplitMarkedProperCurveModel (L := E) (R := R) c s hs) :
    Nonempty (MarkedOpenModel R c j s) := by
  obtain ⟨Y, f, a, q, D, v, hp, hsm, hc, hP, hq, hN, hSec, hFin, hD, hv, hU⟩ :=
    exists_splitMarkedOpenModel_of_splitMarkedProperCurveModel c j s hs hX hModel
  exact ⟨⟨Y, f, a, q, D, v, hp, hsm, hc, hP, hq, hN, hSec, hFin, hD, hv, hU⟩⟩

omit [IsOpenImmersion j] [Finite I] in
private theorem markedOpenModel_nonempty_singlePoleComplement [Nonempty X]
    (M : MarkedOpenModel R c j s) (m : I) :
    Nonempty (M.marks m).ker.supportComplement := by
  let : IsProper M.base := M.proper
  let : IsClosedImmersion (M.marks m ≫ M.base) := by
    rw [M.markSection]
    infer_instance
  let : IsClosedImmersion (M.marks m) := IsClosedImmersion.of_comp (M.marks m) M.base
  let p := M.openComparison (Nonempty.some (inferInstance : Nonempty X))
  let z := M.boundary.supportComplement.ι p
  have hz : z ∈ (M.boundary.supportComplement : Set M.total) := by
    rw [← Scheme.Opens.range_ι]
    exact ⟨p, rfl⟩
  refine ⟨⟨z, ?_⟩⟩
  change z ∉ ((M.marks m).ker.support : Set M.total)
  rw [Scheme.Hom.support_ker, (M.marks m).isClosedEmbedding.isClosed_range.closure_eq]
  intro hm
  apply hz
  rw [M.boundarySupport]
  exact Set.mem_iUnion.mpr ⟨m, hm⟩

include hs hX in
private theorem exists_markedOpenModel_after_baseChange
    (M : MarkedOpenModel R c j s) (S : Type) [CommRing S]
    [Algebra R S] [Algebra S E] [IsScalarTower R S E]
    (hAff : ∀ m, IsAffineOpen
      (markedSectionAfterBaseChange (S := S) M.base (M.marks m)
        (M.markSection m)).ker.supportComplement) :
    ∃ M' : MarkedOpenModel S c j s,
      ∀ m, IsAffineOpen (M'.marks m).ker.supportComplement := by
  let β := Spec.algebraMap R S
  let Y := pullback M.base β
  let f := pullback.snd M.base β
  let q (m : I) := baseChangeBoundarySection M.base β (M.marks m) (M.markSection m)
  have hq (m : I) : q m ≫ f = 𝟙 _ :=
    baseChangeBoundarySection_snd M.base β (M.marks m) (M.markSection m)
  let : IsProper M.base := M.proper
  let : SmoothOfRelativeDimension 1 M.base := M.smooth
  let : GeometricallyConnected M.base := M.connected
  have hψ : (algebraMap S E).comp (algebraMap R S) = algebraMap R E :=
    (IsScalarTower.algebraMap_eq R S E).symm
  obtain ⟨a, D, v, hfProper, hfSmooth, hfConn, _, hP, hqDistinct, hqCompare, hFin, hD, hv, hU⟩ :=
    exists_originalMarkedOpen_after_chosenCoefficientMap (algebraMap R S) hψ c M.base j
      M.comparison M.properSquare s hs hX M.marks M.markSection M.marksDistinct M.marksCompare
  refine ⟨⟨Y, f, a, q, D, v, hfProper, hfSmooth, hfConn, hP, hq, hqDistinct, hqCompare,
    hFin, hD, hv, hU⟩, ?_⟩
  intro m
  change IsAffineOpen (q m).ker.supportComplement
  have hqDef : q m = markedSectionAfterBaseChange (S := S) M.base (M.marks m)
      (M.markSection m) := by
    apply pullback.hom_ext
    · exact (baseChangeBoundarySection_fst M.base β (M.marks m) (M.markSection m)).trans
        (pullback.lift_fst _ _ _).symm
    · exact (hq m).trans (pullback.lift_snd _ _ _).symm
  rw [hqDef]
  exact hAff m

end OneCurve

/-- The two actual split marked opens have models over one coefficient enlargement with
affine nonempty single-pole complements at every mark. The inherited ring is finitely
generated over ℤ, has the original fraction field, and preserves the unit modulus. -/
theorem exists_common_markedPoleModels
    {E : Type} [Field E] (R : Subalgebra ℤ E) (hR : R.FG) [IsFractionRing R E]
    {C D X Y : Scheme} [Nonempty X] [Nonempty Y]
    (c : C ⟶ Spec (.of E)) (d : D ⟶ Spec (.of E))
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    {I J : Type} [Finite I] [Finite J]
    (s : I → (Spec (.of E) ⟶ C)) (t : J → (Spec (.of E) ⟶ D))
    (hs : ∀ m, s m ≫ c = 𝟙 _) (ht : ∀ m, t m ≫ d = 𝟙 _)
    (hX : (Set.range j)ᶜ = ⋃ m, Set.range (s m))
    (hY : (Set.range i)ᶜ = ⋃ m, Set.range (t m))
    (hC : HasSplitMarkedProperCurveModel (L := E) (R := R) c s hs)
    (hD : HasSplitMarkedProperCurveModel (L := E) (R := R) d t ht)
    (n : ℕ) (hn : IsUnit (n : R)) (F : Finset E) :
    ∃ T : Subalgebra R E, T.FG ∧ R ≤ T.restrictScalars ℤ ∧
      (T.restrictScalars ℤ).FG ∧ (↑F : Set E) ⊆ T ∧
      IsFractionRing T E ∧ IsUnit (n : T) ∧
      ∃ (M : MarkedOpenModel T c j s) (N : MarkedOpenModel T d i t),
        (∀ m, IsAffineOpen (M.marks m).ker.supportComplement ∧
          Nonempty (M.marks m).ker.supportComplement) ∧
        (∀ m, IsAffineOpen (N.marks m).ker.supportComplement ∧
          Nonempty (N.marks m).ker.supportComplement) := by
  obtain ⟨M⟩ := nonempty_markedOpenModel c j s hs hX hC
  obtain ⟨N⟩ := nonempty_markedOpenModel d i t ht hY hD
  let : Algebra.FiniteType ℤ R := R.fg_iff_finiteType.mp hR
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let : IsProper M.base := M.proper
  let : IsProper N.base := N.proper
  let : SmoothOfRelativeDimension 1 M.base := M.smooth
  let : SmoothOfRelativeDimension 1 N.base := N.smooth
  let : Smooth M.base := SmoothOfRelativeDimension.smooth 1 M.base
  let : Smooth N.base := SmoothOfRelativeDimension.smooth 1 N.base
  let : GeometricallyConnected M.base := M.connected
  let : GeometricallyConnected N.base := N.connected
  let : GeometricallyIntegral M.base :=
    Smooth.geometricallyIntegral_of_geometricallyConnected M.base
  let : GeometricallyIntegral N.base :=
    Smooth.geometricallyIntegral_of_geometricallyConnected N.base
  let : IsLocallyNoetherian M.total := LocallyOfFiniteType.isLocallyNoetherian M.base
  let : IsLocallyNoetherian N.total := LocallyOfFiniteType.isLocallyNoetherian N.base
  obtain ⟨T, hT, hF, hM, hN⟩ := exists_common_fg_affine_markedPoleComplements
    M.base N.base M.marks N.marks M.markSection N.markSection F
  obtain ⟨M', hM'⟩ := exists_markedOpenModel_after_baseChange c j s hs hX M T hM
  obtain ⟨N', hN'⟩ := exists_markedOpenModel_after_baseChange d i t ht hY N T hN
  have hFrac : IsFractionRing T E := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R z
    exact ⟨algebraMap R T a, algebraMap R T b, by
      simp only [← IsScalarTower.algebraMap_apply R T E]⟩
  have hUnit : IsUnit (n : T) := by
    simpa only [map_natCast] using hn.map (algebraMap R T)
  have hTower : IsScalarTower ℤ R T := IsScalarTower.of_algebraMap_eq fun z => by
    change (z : T) = algebraMap R T (z : R)
    rw [map_intCast]
  have hTℤ : (T.restrictScalars ℤ).FG :=
    (T.restrictScalars ℤ).fg_top.mp
      (@Algebra.fg_trans' ℤ R T _ _ _ _ _ _ hTower (R.fg_top.mpr hR) (T.fg_top.mpr hT))
  have hRT : R ≤ T.restrictScalars ℤ := fun x hx ↦ T.algebraMap_mem (⟨x, hx⟩ : R)
  exact ⟨T, hT, hRT, hTℤ, hF, hFrac, hUnit,
    M', N', fun m => ⟨hM' m, markedOpenModel_nonempty_singlePoleComplement c j s M' m⟩,
    fun m => ⟨hN' m, markedOpenModel_nonempty_singlePoleComplement d i t N' m⟩⟩

/-- The literal coefficient open is the required open immersion into the corresponding
proper pullback. -/
theorem markedCoefficientOpen_isOpenImmersion {S T C X : Scheme.{u}}
    (b : T ⟶ S) (c : C ⟶ S) (j : X ⟶ C) [IsOpenImmersion j] :
    IsOpenImmersion (coefficientModelMap b c j ≫ (pullbackSymmetry b c).hom) := by
  let : IsOpenImmersion (coefficientModelMap b c j) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (coefficientBaseChange_isPullback b c j).flip inferInstance
  infer_instance

/-- The literal coefficient extension of a nonempty open curve is nonempty. -/
theorem markedCoefficientOpen_nonempty {k E : Type u} [Field k] [Field E] [Algebra k E]
    {X : Scheme.{u}} [Nonempty X] (f : X ⟶ Spec (.of k)) :
    Nonempty (pullback (Spec.algebraMap k E) f : Scheme) := by
  let b := Spec.algebraMap k E
  let : Surjective b := by
    constructor
    intro z
    refine ⟨IsLocalRing.closedPoint E, ?_⟩
    exact Subsingleton.elim (α := PrimeSpectrum k) _ _
  obtain ⟨z, _⟩ := (pullback.snd b f).surjective (Nonempty.some (inferInstance : Nonempty X))
  exact ⟨z⟩

end AnabelianGeometry.ArithmeticIsomorphisms
