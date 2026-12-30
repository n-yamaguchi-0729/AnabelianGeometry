/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Descent.FgSubalgebraHomPullback
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.FieldTheory.Galois.GaloisClosure
import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeDoubledLineRepresentable

/-! # Spreading split boundary points over an arithmetic coefficient ring -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.SubalgebraStages

namespace AnabelianGeometry.WeightFiltration

/-- A finite family of points over a field spreads to one finitely generated
enlargement of the given coefficient ring. -/
theorem exists_fg_subalgebra_boundaryPoints
    {R K : Type} [CommRing R] [Field K] [Algebra R K] (T₀ : Subalgebra R K) (hT₀ : T₀.FG)
    {Y : Scheme} (f : Y ⟶ Spec (.of T₀)) [LocallyOfFinitePresentation f]
    {ι : Type*} [Finite ι] (s : ι → (Spec (.of K) ⟶ Y))
    (hs : ∀ i, s i ≫ f = Spec.map (CommRingCat.ofHom T₀.val.toRingHom)) :
    ∃ (T : Subalgebra R K) (hle : T₀ ≤ T), T.FG ∧
      ∃ q : ι → (Spec (.of T) ⟶ Y),
        (∀ i, q i ≫ f = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom)) ∧
        ∀ i, Spec.map (CommRingCat.ofHom T.val.toRingHom) ≫ q i = s i := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let J := {T : Subalgebra R K // T.FG ∧ T₀ ≤ T}
  let base : J := ⟨T₀, hT₀, le_rfl⟩
  let : Nonempty J := ⟨base⟩
  let : IsDirected J (· ≤ ·) := ⟨fun a b =>
    ⟨⟨a.val ⊔ b.val, a.property.1.sup b.property.1, a.property.2.trans le_sup_left⟩,
      (le_sup_left : a.val ≤ a.val ⊔ b.val), (le_sup_right : b.val ≤ a.val ⊔ b.val)⟩⟩
  let S : J →o Subalgebra R K := ⟨Subtype.val, fun _ _ h => h⟩
  have hS (x : K) : ∃ j, x ∈ S j := by
    let T := T₀ ⊔ Algebra.adjoin R ({x} : Set K)
    have hf : (Algebra.adjoin R ({x} : Set K)).FG := by
      simpa only [Finset.coe_singleton] using Subalgebra.fg_adjoin_finset (R := R) ({x} : Finset K)
    exact ⟨⟨T, hT₀.sup hf, le_sup_left⟩,
      (show Algebra.adjoin R ({x} : Set K) ≤ T from le_sup_right)
        (Algebra.subset_adjoin (Set.mem_singleton x))⟩
  let hc := SubalgebraStages.spectrumLimit S hS
  have hbase (j : J) : base ≤ j := j.property.2
  let t : specDiagram S ⟶ (Functor.const Jᵒᵖ).obj (Spec (.of T₀)) :=
    { app := fun j => specTrans S (hbase j.unop)
      naturality := fun {i j} a => by
        change specTrans S a.unop.le ≫ specTrans S (hbase j.unop) =
          specTrans S (hbase i.unop) ≫ 𝟙 (Spec (.of T₀))
        let m : Spec (.of (S i.unop)) ⟶ Spec (.of T₀) := specTrans S (hbase i.unop)
        exact (specTrans_comp S (hbase j.unop) a.unop.le).trans (Category.comp_id m).symm }
  have : ∀ {i j : Jᵒᵖ} (f : i ⟶ j), IsAffineHom ((specDiagram S).map f) := by
    intro i j f
    change IsAffineHom (specTrans S f.unop.le)
    unfold specTrans
    infer_instance
  have : ∀ i, CompactSpace ((specDiagram S).obj i) := fun i =>
    inferInstanceAs (CompactSpace (Spec (.of (S i.unop))))
  have : ∀ i, QuasiSeparatedSpace ((specDiagram S).obj i) := fun i =>
    inferInstanceAs (QuasiSeparatedSpace (Spec (.of (S i.unop))))
  have hfactor (i : ι) := by
    refine Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
      (specDiagram S) t f (specCone S) hc (s i) ?_
    ext j
    change (specLeg S j.unop) ≫ specTrans S (hbase j.unop) = s i ≫ f
    exact (specLeg_specTrans S (hbase j.unop)).trans (hs i).symm
  choose j q hq hqf using hfactor
  let b : Finset ι := Finset.univ
  let T := T₀ ⊔ b.sup fun i => S (j i).unop
  have hT : T.FG := hT₀.sup (Finset.sup_induction Subalgebra.fg_bot
    (fun _ ha _ hb => ha.sup hb) (fun i _ => (j i).unop.property.1))
  let top : J := ⟨T, hT, le_sup_left⟩
  have hle (i : ι) : (j i).unop ≤ top :=
    (Finset.le_sup (f := fun k => S (j k).unop) (Finset.mem_univ i)).trans le_sup_right
  refine ⟨T, le_sup_left, hT, fun i => specTrans S (hle i) ≫ q i, ?_, ?_⟩
  · intro i
    rw [Category.assoc, hqf i]
    exact specTrans_comp S (hbase (j i).unop) (hle i)
  · intro i
    change specLeg S top ≫ (specTrans S (hle i) ≫ q i) = s i
    rw [← Category.assoc, specLeg_specTrans]
    exact hq i

/-- Finitely many specified geometric points of a scheme of finite presentation
descend to one finite Galois field inside the chosen closure. -/
theorem exists_finiteGaloisField_lifting_rationalPoints
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsGalois k K]
    {X : Scheme} (f : X ⟶ Spec (.of k)) [LocallyOfFinitePresentation f]
    {ι : Type} [Finite ι] (s : ι → (Spec (.of K) ⟶ X))
    (hs : ∀ i, s i ≫ f = Spec.algebraMap k K) :
    ∃ (L : FiniteGaloisIntermediateField k K) (q : ι → (Spec (.of L) ⟶ X)),
      (∀ i, q i ≫ f = Spec.algebraMap k L) ∧
      ∀ i, Spec.algebraMap L K ≫ q i = s i := by
  classical
  let B : Subalgebra k K := ⊥
  let e := Algebra.botEquiv k K
  let I := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  let b : Spec (.of k) ⟶ Spec (.of B) := I.hom
  have hBase : Spec.algebraMap k K ≫ b = Spec.map (CommRingCat.ofHom B.val.toRingHom) := by
    change Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫
      Spec.map (CommRingCat.ofHom e.toRingHom) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply RingHom.ext
    intro z
    exact congrArg Subtype.val (e.symm_apply_apply z)
  let _ : IsIso b := inferInstanceAs (IsIso I.hom)
  let f₀ := f ≫ b
  let _ : LocallyOfFinitePresentation f₀ := inferInstanceAs (LocallyOfFinitePresentation (f ≫ b))
  have hs₀ (i : ι) : s i ≫ f₀ = Spec.map (CommRingCat.ofHom B.val.toRingHom) := by
    rw [← Category.assoc, hs, hBase]
  obtain ⟨T, hBT, hT, q, hq, hqK⟩ :=
    exists_fg_subalgebra_boundaryPoints B Subalgebra.fg_bot f₀ s hs₀
  obtain ⟨w, hw⟩ := hT
  let L := FiniteGaloisIntermediateField.adjoin k (↑w : Set K)
  have hL : T ≤ L.toIntermediateField.toSubalgebra :=
    hw ▸ Algebra.adjoin_le (FiniteGaloisIntermediateField.subset_adjoin k (↑w : Set K))
  let m := (Subalgebra.inclusion hL).toRingHom
  let u := Spec.map (CommRingCat.ofHom m)
  let qL (i : ι) := u ≫ q i
  have hRing : (algebraMap k L).comp e.toRingHom =
      m.comp (Subalgebra.inclusion hBT).toRingHom := by
    apply RingHom.ext
    intro z
    apply Subtype.ext
    change algebraMap k K (e z) = (z : K)
    exact congrArg (fun a : B => (a : K)) (e.symm_apply_apply z)
  have hSpec : Spec.algebraMap k L ≫ b =
      u ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hBT).toRingHom) := by
    change Spec.map (CommRingCat.ofHom (algebraMap k L)) ≫
      Spec.map (CommRingCat.ofHom e.toRingHom) = _
    rw [show u = Spec.map (CommRingCat.ofHom m) from rfl,
      ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hRing]
  refine ⟨L, qL, ?_, ?_⟩
  · intro i
    apply (cancel_mono b).mp
    change (u ≫ q i) ≫ f ≫ b = _
    rw [Category.assoc, hq i, hSpec]
  · intro i
    change Spec.algebraMap L K ≫ (u ≫ q i) = _
    rw [← Category.assoc]
    have hu : Spec.algebraMap L K ≫ u = Spec.map (CommRingCat.ofHom T.val.toRingHom) := by
      change Spec.map (CommRingCat.ofHom (algebraMap L K)) ≫
        Spec.map (CommRingCat.ofHom m) = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    rw [hu, hqK]

/-- Distinct sections at the generic point of an integral affine base are
simultaneously distinct on a principal open neighbourhood of that point. -/
theorem exists_nonzero_of_generically_distinct_boundarySections
    {R : Type} [CommRing R] [IsDomain R]
    {Y : Scheme} (f : Y ⟶ Spec (.of R)) [IsSeparated f]
    {ι : Type*} [Finite ι] (s : ι → (Spec (.of R) ⟶ Y)) (hs : ∀ i, s i ≫ f = 𝟙 _)
    (hinj : Function.Injective (fun i => s i (⊥ : PrimeSpectrum R))) :
    ∃ d : R, d ≠ 0 ∧ ∀ x : PrimeSpectrum R, d ∉ x.asIdeal →
      Function.Injective (fun i => s i x) := by
  classical
  have hsection (i : ι) (x : PrimeSpectrum R) : f (s i x) = x :=
    congrArg (fun a : Spec (.of R) ⟶ Spec (.of R) => a x) (hs i)
  have hclosed (i j : ι) : IsClosed {x : PrimeSpectrum R | s i x = s j x} := by
    have hcomp : IsClosedImmersion (s j ≫ f) := by rw [hs]; infer_instance
    have hj : IsClosedImmersion (s j) := IsClosedImmersion.of_comp (s j) f
    have he : {x : PrimeSpectrum R | s i x = s j x} =
        (s i) ⁻¹' (Set.range (s j)) := by
      ext x
      refine ⟨fun h => ⟨x, h.symm⟩, fun ⟨y, h⟩ => ?_⟩
      have hxy : y = x := (hsection j y).symm.trans ((congrArg f h).trans (hsection i x))
      exact hxy ▸ h.symm
    rw [he]
    exact (s j).isClosedEmbedding.isClosed_range.preimage (s i).continuous
  let P := {ij : ι × ι // ij.1 ≠ ij.2}
  let : Fintype P := Fintype.ofFinite P
  have hex (a : P) : ∃ d : R, d ≠ 0 ∧ ∀ x : PrimeSpectrum R,
      s a.val.1 x = s a.val.2 x → d ∈ x.asIdeal := by
    obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp (hclosed a.val.1 a.val.2)
    have hη : (⊥ : PrimeSpectrum R) ∉ PrimeSpectrum.zeroLocus (I : Set R) := by
      rw [← hI]
      exact fun h => a.property (hinj h)
    rw [PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.asIdeal_bot, Set.not_subset] at hη
    obtain ⟨d, hd, hn⟩ := hη
    exact ⟨d, fun h => hn (h ▸ Ideal.zero_mem _), fun x hx =>
      (PrimeSpectrum.mem_zeroLocus _ _).mp (hI ▸ hx) hd⟩
  choose d hd hmem using hex
  refine ⟨∏ a : P, d a, Finset.prod_ne_zero_iff.mpr (fun a _ => hd a), fun x hx i j hij => ?_⟩
  by_contra hne
  exact hx (Ideal.IsPrime.prod_mem_iff.mpr ⟨⟨(i, j), hne⟩, Finset.mem_univ _, hmem _ x hij⟩)

/-- The lift of a section through a Cartesian square has range the preimage
of the original section, including over residue field extensions. -/
theorem range_section_of_baseChange
    {X X' B B' : Scheme} {a : X' ⟶ X} {c : X' ⟶ B'} {f : X ⟶ B} {b : B' ⟶ B}
    (sq : IsPullback a c f b) {s : B ⟶ X} {s' : B' ⟶ X'}
    (hs : s ≫ f = 𝟙 B) (hs' : s' ≫ c = 𝟙 B') (h : s' ≫ a = b ≫ s) :
    Set.range s' = a ⁻¹' Set.range s := by
  have ho : IsPullback (s' ≫ c) b b (s ≫ f) := by
    rw [hs', hs]
    exact IsPullback.id_horiz b
  exact Stacks.Hilbert.DoubledLine.range_fst_of_isPullback (ho.of_right h sq.flip)

/-- Distinct labels after a base change imply distinct labels at the image
of the base point. Section ranges give the same conclusion for non-rational
points of the base. -/
theorem injective_boundarySections_of_baseChange
    {X X' B B' : Scheme} {a : X' ⟶ X} {c : X' ⟶ B'} {f : X ⟶ B} {b : B' ⟶ B}
    (sq : IsPullback a c f b) {ι : Type*}
    (s : ι → (B ⟶ X)) (s' : ι → (B' ⟶ X'))
    (hs : ∀ i, s i ≫ f = 𝟙 B) (hs' : ∀ i, s' i ≫ c = 𝟙 B')
    (h : ∀ i, s' i ≫ a = b ≫ s i) (x : B')
    (hinj : Function.Injective (fun i => s' i x)) :
    Function.Injective (fun i => s i (b x)) := by
  intro i j hij
  apply hinj
  have hm : s' i x ∈ Set.range (s' j) := by
    rw [range_section_of_baseChange sq (hs j) (hs' j) (h j)]
    exact ⟨b x, hij.symm.trans (congrArg (fun m : B' ⟶ X => m x) (h i)).symm⟩
  obtain ⟨y, hy⟩ := hm
  have hbase (k : ι) (z : B') : c (s' k z) = z :=
    congrArg (fun m : B' ⟶ B' => m z) (hs' k)
  have hxy : y = x := (hbase j y).symm.trans ((congrArg c hy).trans (hbase i x))
  exact (hxy ▸ hy).symm

end AnabelianGeometry.WeightFiltration
