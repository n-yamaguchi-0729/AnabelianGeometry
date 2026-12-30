/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.Topology.QuasiSeparated
public import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso
import StacksFrontier.AlgebraicGeometry.Limits.ChowLemmaNoetherian0200
import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Variety
import StacksFrontier.AlgebraicGeometry.Segre.Basic
import StacksFrontier.AlgebraicGeometry.SegreProdIso.Main

/-!
# Integral Chow modifications over an arbitrary affine base

The chart and gluing lemmas for Stacks Tag 0200 work over any base.
Here integrality gives a common generic point and quasi-separatedness
makes the common open quasi-compact. The glued modification is open
in an integral scheme-theoretic image and proper over the base.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjSpace

open Stacks.AlgebraicGeometry.ProjBaseChange

variable (R : Type u) [CommRing R]

/-- The Stacks comparison respects the structure morphism used in NYLL. -/
theorem polynomialComparison_over (n : ℕ) :
    (polynomialComparison R n).iso.hom ≫ π R n =
      (projectiveSpaceOver n (Spec (.of R)) ↘ Spec (.of R)) := by
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
  let : GradedAlgebra A := MvPolynomial.gradedAlgebra
  have eq : (GradedRing.projZeroRingHom' A).comp
      (algebraMap R (MvPolynomial (Fin (n + 1)) R)) = (grad0Equiv R n).toRingHom := by
    apply RingHom.ext
    intro r
    exact GradedRing.projZeroRingHom'_apply_coe A (grad0Equiv R n r)
  rw [π, ← eq]
  exact (polynomialComparison R n).toBase

end ProjSpace

private theorem commonAffineCharts (X : Scheme.{u}) [IsIntegral X]
    [CompactSpace X] [QuasiSeparatedSpace X] :
    ∃ (F : Finset X) (W : F → X.Opens) (U : X.Opens),
      (∀ i, IsAffineOpen (W i)) ∧ (∀ x : X, ∃ i, x ∈ W i) ∧
      (∀ i, U ≤ W i) ∧ Dense (U : Set X) ∧ IsCompact (U : Set X) := by
  classical
  have localChart (x : X) : ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V := by
    obtain ⟨V, hV, hx, _⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ (⊤ : X.Opens) from trivial)
    exact ⟨V, hV, hx⟩
  choose A hA hx using localChart
  obtain ⟨F, cover⟩ := isCompact_univ.elim_finite_subcover (fun x => (A x : Set X))
    (fun x => (A x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let W (i : F) := A i.val
  refine ⟨F, W, ⨅ i, W i, fun i => hA i.val, ?_, fun i => iInf_le W i, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ x))
    exact ⟨⟨y, hy⟩, hxy⟩
  · apply (⨅ i, W i).isOpen.dense
    refine ⟨genericPoint X, ?_⟩
    change genericPoint X ∈ ((⨅ i, W i : X.Opens) : Set X)
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.mpr fun i =>
      (genericPoint_specializes i.val).mem_open (W i).isOpen (hx i.val)
  · rw [Opens.coe_iInf, ← Set.sInter_range]
    apply QuasiSeparatedSpace.isCompact_sInter (Set.finite_range _)
    · rintro _ ⟨i, rfl⟩
      exact Or.inl (W i).isOpen
    · rintro _ ⟨i, rfl⟩
      exact (hA i.val).isCompact

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

/-- A proper integral scheme has a surjective integral modification
embedded in a single projective space over the original ring. -/
theorem ChowDatumProj.exists_integral [IsProper π] [IsIntegral V] :
    ∃ D : ChowDatumProj π, IsIntegral D.V' ∧ Surjective D.p := by
  classical
  let S := Spec (.of R)
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace π
  have : QuasiSeparatedSpace V := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨F, W, U, affine, cover, sub, dense, compact⟩ := commonAffineCharts V
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp compact
  have : Nonempty U.toScheme := dense.nonempty.to_subtype
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have : Nonempty ↥F := ⟨(cover (genericPoint V)).choose⟩
  choose n j hj w using fun i : F =>
    hasAffineProjectiveImmersions_of_isAffine S _ ((W i).ι ≫ π) (affine i) inferInstance
  have : ∀ i, IsImmersion (j i) := hj
  let factor (i : F) : ProjectiveFactor (U.ι ≫ π) :=
    { n := n i
      map := V.homOfLE (sub i) ≫ j i
      isImmersion := inferInstance
      commutes := by rw [Category.assoc, w, Scheme.homOfLE_ι_assoc] }
  let L := F.attach.toList.map factor
  have mem (i : F) : factor i ∈ L :=
    List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (F.mem_attach i), rfl⟩
  have ne : L ≠ [] := by
    intro h
    have hmem := mem (Classical.choice inferInstance)
    rw [h] at hmem
    exact List.not_mem_nil hmem
  have segre : HasSegreEmbeddings S := fun a b =>
    ⟨a * b + a + b, Stacks.AlgebraicGeometry.SegreProdIso.exists_segreEmbedding a b S⟩
  obtain ⟨N, e, he, we⟩ := exists_isClosedImmersion_relativeProjectiveProduct segre L ne
  let q := relativeProjectiveProductBase L
  have : IsProper q := by
    change IsProper (relativeProjectiveProductBase L)
    rw [← we]
    infer_instance
  have : QuasiSeparatedSpace (relativeProjectiveProduct L) :=
    quasiSeparatedSpace_of_quasiSeparated q
  let a := (relativeProjectiveProductMap (U.ι ≫ π) L).val
  have : IsImmersion a := isImmersion_relativeProjectiveProductMap _ L ne
  have : QuasiCompact a := inferInstance
  have : QuasiCompact (a.toImage ≫ a.imageι) := by
    rw [a.toImage_imageι]
    infer_instance
  have : QuasiCompact a.toImage := QuasiCompact.of_comp a.toImage a.imageι
  have : IsOpenImmersion a.toImage := isOpenImmersion_toImage a (.inl inferInstance)
  have : IsSchemeTheoreticallyDominant a.toImage :=
    isSchemeTheoreticallyDominant_toImage_of_quasiCompact a
  have chart (i : F) :
      ∃ (T : Scheme.{u}) (k : T ⟶ a.image) (p : T ⟶ (W i).toScheme) (s : U.toScheme ⟶ T),
        IsOpenImmersion k ∧ IsProper p ∧ s ≫ k = a.toImage ∧
        s ≫ p = V.homOfLE (sub i) ∧ k ≫ a.imageι ≫ q = p ≫ (W i).ι ≫ π := by
    have : IsAffine (W i).toScheme := affine i
    have : QuasiSeparatedSpace (ProjectiveSpace (n i) S) :=
      quasiSeparatedSpace_of_quasiSeparated (ProjectiveSpace (n i) S ↘ S)
    obtain ⟨r, hr, ar⟩ := exists_relativeProjectiveProductProjection _ L (factor i) (mem i)
    exact exists_chart_of_image' π q U (W i) (sub i) a (n i) (j i) (w i) r hr ar
  choose T k p s hk hp sk sp base using chart
  have : ∀ i, IsOpenImmersion (k i) := hk
  have : ∀ i, IsProper (p i) := hp
  obtain ⟨Y, b, g, t, hb, hg, wb, _, wt, iso⟩ :=
    exists_modification_of_dense_charts π (a.imageι ≫ q) U a.toImage W cover sub
      T k p s sk sp base
  have : Nonempty Y := ⟨t (Classical.choice inferInstance)⟩
  have : IsIntegral Y := isIntegral_of_isOpenImmersion b
  let c := (Stacks.AlgebraicGeometry.ProjBaseChange.polynomialComparison R N).iso
  let i := b ≫ a.imageι ≫ e ≫ c.hom
  have wi : i ≫ ProjSpace.π R N = g ≫ π := by
    have hc : c.hom ≫ ProjSpace.π R N = (ProjectiveSpace N S ↘ S) :=
      ProjSpace.polynomialComparison_over R N
    dsimp only [i]
    erw [Category.assoc b, Category.assoc a.imageι, Category.assoc e, hc, we]
    exact wb
  have : Mono b := inferInstance
  have : Mono e := inferInstance
  have : Mono c.hom := inferInstance
  have : Mono i := by
    constructor
    intro Z x y hxy
    apply (cancel_mono b).mp
    apply (cancel_mono a.imageι).mp
    apply (cancel_mono e).mp
    apply (cancel_mono c.hom).mp
    simp only [Category.assoc]
    exact hxy
  have closed := isClosedImmersion_of_mono_of_isProper_of_comp (g ≫ π) (ProjSpace.π R N) i wi
  have pb : IsIso (pullback.snd g U.ι) := by
    rw [← (isPullback_morphismRestrict g U).flip.isoPullback_inv_snd]
    infer_instance
  exact ⟨⟨⟨Y, g, U, dense⟩, N, i, hg, closed, wi, pb⟩, inferInstanceAs (IsIntegral Y),
    surjective_of_isProper_of_dense g U t wt dense⟩

/-- Regard the projective embedding as a one-factor product embedding. -/
theorem ChowDatum.exists_integral [IsProper π] [IsIntegral V] :
    ∃ D : ChowDatum π, IsIntegral D.V' ∧ Surjective D.p := by
  obtain ⟨D, hint, hsurj⟩ := ChowDatumProj.exists_integral π
  let r := pullback.fst (ProjSpace.π R D.Nd) (𝟙 (Spec (.of R)))
  have : IsIso r := by unfold r; infer_instance
  let j := inv r
  have : IsClosedImmersion (D.ιN ≫ j) := IsClosedImmersion.comp D.ιN j
  refine ⟨⟨D.toChowModificationData, 1, fun _ => D.Nd, D.ιN ≫ j, D.hp_proper,
    ‹IsClosedImmersion (D.ιN ≫ j)›, ?_, D.hp_isoU⟩, hint, hsurj⟩
  change (D.ιN ≫ inv r) ≫ r ≫ ProjSpace.π R D.Nd = D.p ≫ π
  rw [Category.assoc, IsIso.inv_hom_id_assoc, D.hoverN]

theorem ChowDatum.nonempty [IsProper π] [IsIntegral V] : Nonempty (ChowDatum π) := by
  obtain ⟨D, _⟩ := ChowDatum.exists_integral π
  exact ⟨D⟩

end AlgebraicGeometry
