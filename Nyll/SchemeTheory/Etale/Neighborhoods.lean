/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.RingTheory.Unramified.Locus
public import Nyll.SchemeTheory.RingTheory.Smooth.AlgebraFormallyEtaleFormallySmooth
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite
import StacksFrontier.AlgebraicGeometry.F6Rank128.FiberResidueField
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Basic
import StacksFrontier.AlgebraicGeometry.Variety.SmoothOverField.DenseSeparableClosedPoints

/-! # Finite étale fibers and separable points on smooth schemes -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace SchemeTheory.EtaleNeighborhoods.FiniteEtale

/-- Over an Artinian field spectrum the quasi-compact étale locus is finite. -/
theorem isFinite_of_etale {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [Etale f] [QuasiCompact f] : IsFinite f := by
  have : IsLocallyArtinian (Spec (CommRingCat.of k)) :=
    Scheme.isLocallyArtinianScheme_Spec.mpr (inferInstanceAs (IsArtinianRing k))
  have hq : LocallyQuasiFinite f := (locallyQuasiFinite_of_etale f).2
  exact IsFinite.of_locallyQuasiFinite f

end SchemeTheory.EtaleNeighborhoods.FiniteEtale

namespace AlgebraicGeometry

/-- A quasi-compact smooth scheme of relative dimension zero over a field is finite. -/
theorem IsFinite.of_smoothOfRelativeDimension_zero_of_field
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [SmoothOfRelativeDimension 0 f] [QuasiCompact f] : IsFinite f := by
  let : Etale f := (Etale.iff_smoothOfRelativeDimension_zero (f := f)).mpr inferInstance
  exact SchemeTheory.EtaleNeighborhoods.FiniteEtale.isFinite_of_etale f

/-- A nonempty smooth scheme over a field has a point over a finite separable extension. -/
theorem exists_isSeparable_specMap_comp_eq_of_smooth_of_nonempty
    (K : Type u) [Field K] {V : Scheme.{u}} (g : V ⟶ Spec (CommRingCat.of K)) [Smooth g]
    [Nonempty V] :
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K') (_ : FiniteDimensional K K')
      (_ : Algebra.IsSeparable K K') (P : Spec (CommRingCat.of K') ⟶ V),
      P ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K K')) := by
  obtain ⟨x, -, hfin, hsep⟩ :=
    (dense_closedPoints_with_finite_separable_residueField_of_smooth g).nonempty
  let alg : Algebra K (V.residueField x) :=
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appTop ≫ V.Γevaluation x).hom.toAlgebra
  have : Module.Finite K (V.residueField x) := hfin
  exact ⟨V.residueField x, inferInstance, alg, inferInstance, hsep, V.fromSpecResidueField x,
    (SpecMap_algebraMap_residueField g x).symm⟩

end AlgebraicGeometry

namespace SchemeTheory.EtaleNeighborhoods.UnramifiedCharts

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

lemma appLE_comp_algebraMap_basicOpen {U : Y.Opens} {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U) (r : Γ(X, V)) :
    (algebraMap Γ(X, V) Γ(X, X.basicOpen r)).comp (f.appLE U V e).hom =
      (f.appLE U (X.basicOpen r) ((X.basicOpen_le r).trans e)).hom := by
  exact congrArg CommRingCat.Hom.hom (f.appLE_map e (homOfLE (X.basicOpen_le r)).op)

lemma mem_basicOpen_of_not_mem {V : X.Opens} (hV : IsAffineOpen V) {x : X} (hx : x ∈ V)
    (r : Γ(X, V)) (hr : r ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal) : x ∈ X.basicOpen r := by
  exact (hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hx⟩ r).2 hr

lemma isUnramifiedAt_of_formallyUnramified_stalkMap {x : X} (U : Y.Opens)
    (hU : IsAffineOpen U) (V : X.Opens) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V)
    (H : (f.stalkMap x).hom.FormallyUnramified) :
    let _ : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
    Algebra.IsUnramifiedAt Γ(Y, U) (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  exact (formallyUnramified_stalkMap_iff U hU V hV hVU hx).mp H

/-- Every point of a principal open lying in the unramified locus has the
same stalk criterion on that smaller chart. -/
lemma exists_basicOpen_formallyUnramified_appLE [LocallyOfFiniteType f] {x : X} (U : Y.Opens)
    (hU : IsAffineOpen U) (V : X.Opens) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V)
    (H : (f.stalkMap x).hom.FormallyUnramified) :
    ∃ r : Γ(X, V), x ∈ X.basicOpen r ∧
      (f.appLE U (X.basicOpen r) ((X.basicOpen_le r).trans hVU)).hom.FormallyUnramified := by
  have := f.finiteType_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  have hp : hV.primeIdealOf ⟨x, hx⟩ ∈ Algebra.unramifiedLocus Γ(Y, U) Γ(X, V) :=
    (formallyUnramified_stalkMap_iff U hU V hV hVU hx).mp H
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hr, sub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp Algebra.isOpen_unramifiedLocus
  refine ⟨r, mem_basicOpen_of_not_mem hV hx r hr, ?_⟩
  let W := X.basicOpen r
  have hW : IsAffineOpen W := hV.basicOpen r
  let e : W ≤ f ⁻¹ᵁ U := (X.basicOpen_le r).trans hVU
  let : Algebra Γ(Y, U) Γ(X, W) := (f.appLE U W e).hom.toAlgebra
  change Algebra.FormallyUnramified Γ(Y, U) Γ(X, W)
  rw [← Algebra.unramifiedLocus_eq_univ_iff, Set.eq_univ_iff_forall]
  intro q
  let y : W := (Scheme.homeoOfIso hW.isoSpec).symm q
  have he : hW.primeIdealOf y = q := (Scheme.homeoOfIso hW.isoSpec).apply_symm_apply q
  erw [← he, ← formallyUnramified_stalkMap_iff U hU W hW e y.property]
  have hy : y.val ∈ V := X.basicOpen_le r y.property
  apply (formallyUnramified_stalkMap_iff U hU V hV hVU hy).mpr
  exact sub ((hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨y.val, hy⟩ r).mp y.property)

private lemma standard_restriction (n : ℕ) {U : Y.Opens} {V : X.Opens}
    (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U)
    (h : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n) (r : Γ(X, V)) :
    RingHom.IsStandardSmoothOfRelativeDimension n
      (f.appLE U (X.basicOpen r) ((X.basicOpen_le r).trans e)).hom := by
  have := hV.isLocalization_basicOpen r
  rw [← appLE_comp_algebraMap_basicOpen]
  · exact (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway
      n).right _ r _ h
  · exact e

end SchemeTheory.EtaleNeighborhoods.UnramifiedCharts

namespace AlgebraicGeometry

open SchemeTheory.EtaleNeighborhoods.UnramifiedCharts

/-- Equal-dimensional smooth charts reduce étaleness to the unramified stalk test. -/
theorem exists_etale_opensInclusion_comp_of_formallyUnramified_stalkMap_of_smoothOfRelativeDimension
    {k : Type u} [Field k] {X Y : Scheme.{u}} (n : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [SmoothOfRelativeDimension n fX] [SmoothOfRelativeDimension n fY]
    (φ : X ⟶ Y) (hφ : φ ≫ fY = fX) (x : X) (hx : (φ.stalkMap x).hom.FormallyUnramified) :
    ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ φ) := by
  subst fX
  have hs : Smooth (φ ≫ fY) := SmoothOfRelativeDimension.smooth n (φ ≫ fY)
  have : LocallyOfFiniteType φ := locallyOfFiniteType_of_comp φ fY
  obtain ⟨B, _, U, hU, hy, eU, stdU⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := fY) (φ x)
  obtain ⟨C, _, V, hV, hxV, eV, stdV⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := n) (f := φ ≫ fY) x
  have hCB : C = B := by
    apply TopologicalSpace.Opens.ext
    ext z
    rw [Subsingleton.elim z ((φ ≫ fY) x)]
    exact iff_of_true (eV hxV) (eU hy)
  subst C
  obtain ⟨r, er, hxr⟩ := hV.exists_basicOpen_le (V := φ ⁻¹ᵁ U) ⟨x, hy⟩ hxV
  obtain ⟨s, hxs, unram⟩ := exists_basicOpen_formallyUnramified_appLE φ U hU _
    (hV.basicOpen r) er hxr hx
  have stdR := standard_restriction (φ ≫ fY) n hV eV stdV r
  have stdS := standard_restriction (φ ≫ fY) n (hV.basicOpen r) _ stdR s
  let W := X.basicOpen s
  have e : W ≤ φ ⁻¹ᵁ U := (X.basicOpen_le s).trans er
  have base : W ≤ (φ ≫ fY) ⁻¹ᵁ B := (X.basicOpen_le s).trans ((X.basicOpen_le r).trans eV)
  change (φ.appLE U W e).hom.FormallyUnramified at unram
  change ((φ ≫ fY).appLE B W base).hom.IsStandardSmoothOfRelativeDimension n at stdS
  have et : (φ.appLE U W e).hom.Etale := by
    algebraize [(fY.appLE B U eU).hom, (φ.appLE U W e).hom, ((φ ≫ fY).appLE B W base).hom]
    have : IsScalarTower Γ(Spec (CommRingCat.of k), B) Γ(Y, U) Γ(X, W) :=
      IsScalarTower.of_algebraMap_eq' (by
        simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp,
          Scheme.Hom.appLE_comp_appLE])
    exact Algebra.Etale.of_formallyUnramified_of_isStandardSmoothOfRelativeDimension
      (R := Γ(Spec (CommRingCat.of k), B)) n
  have : Etale (φ.resLE U W e) :=
    etale_resLE_of_appLE_etale φ W ((hV.basicOpen r).basicOpen s) U hU e et
  refine ⟨W, hxs, ?_⟩
  rw [← Scheme.Hom.resLE_comp_ι φ e]
  infer_instance

end AlgebraicGeometry
