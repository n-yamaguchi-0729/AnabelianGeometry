/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.FiniteType.FiniteBySections
import Nyll.SchemeTheory.Modules.OpenImmersionUnit
import Nyll.SchemeTheory.Modules.Localization.SectionLocalization
import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
import Mathlib.Tactic.Choose

/-! # Extending a cover by maximal affine frame opens

Clearing denominators extends each coordinate of a local presentation.
An extra factor of the denominator excludes every point off the chosen
principal open from its frame locus. Thus the *maximal* frame domains
are precisely the images of the original affine charts.
-/

public section
universe u
open CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one)
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsFrameOn_pullbackLocalSection.PicTanH
  (isFrameOn_of_map isFrameOn_of_restrict_unit isFrameOn_of_map_iso
    pullbackLocalSection_openImmersion)
namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance] MvPolynomial.gradedAlgebra

namespace PrincipalFrame
variable {X Y : Scheme.{u}} {M : X.Modules}
open LocalTrivialization (rM rO rM_smul)

/-- A scalar factor of a generator of a free rank-one module is a unit. -/
private theorem bound (r : Γ(X, ⊤)) (x : Γ(M, ⊤)) {U : X.Opens}
    (frame : IsFrameOn (r • x) U) : U ≤ X.basicOpen r := by
  let i : U ≤ ⊤ := le_top
  have free := frame.bijective i le_rfl
  change Function.Bijective (fun a : Γ(X, U) => a • rM M i (r • x)) at free
  rw [rM_smul] at free
  obtain ⟨a, ha⟩ := free.surjective (rM M i x)
  have unit : IsUnit (rO i r) := by
    apply isUnit_of_dvd_one
    refine ⟨a, free.injective ?_⟩
    change (1 : Γ(X, U)) • rO i r • rM M i x = (rO i r * a) • rO i r • rM M i x
    dsimp only at ha
    rw [one_smul, mul_smul, ha]
  have eq := X.basicOpen_of_isUnit unit
  change X.basicOpen (X.presheaf.map (homOfLE i).op r) = U at eq
  rw [Scheme.basicOpen_res] at eq
  exact eq.ge.trans inf_le_right

private theorem unit_action {D U : X.Opens} (s : Γ(M, D)) {a : Γ(X, D)} (ha : IsUnit a) :
    IsFrameOn (a • s) U ↔ IsFrameOn s U := by
  have test (W : X.Opens) (i : W ≤ D) :
      Function.Bijective (fun b : Γ(X, W) => b • rM M i (a • s)) ↔
      Function.Bijective (fun b : Γ(X, W) => b • rM M i s) := by
    have u : IsUnit (rO i a) := ha.map (X.presheaf.map (homOfLE i).op).hom
    rw [rM_smul]
    simp only [← mul_smul]
    exact Function.Bijective.of_comp_iff (fun b : Γ(X, W) => b • rM M i s)
      (IsUnit.isUnit_iff_mulRight_bijective.mp u)
  exact ⟨fun h W i j => (test W i).mp (h i j), fun h W i j => (test W i).mpr (h i j)⟩

private theorem extend [CompactSpace X] [QuasiSeparatedSpace X] [M.IsQuasicoherent]
    (r : Γ(X, ⊤)) (p : Y ⟶ X) [IsOpenImmersion p] (range : p.opensRange = X.basicOpen r)
    (s : Γ((Modules.pullback p).obj M, ⊤)) (W : Y.Opens) (fr : IsFrameOn s W)
    (maximal : ∀ V, IsFrameOn s V → V ≤ W) :
    ∃ m : Γ(M, ⊤), IsFrameOn m (p ''ᵁ W) ∧ ∀ U, IsFrameOn m U → U ≤ p ''ᵁ W := by
  let D := X.basicOpen r
  let j := X.basicOpen_le r
  have full : p ⁻¹ᵁ D = ⊤ := by
    change p ⁻¹ᵁ X.basicOpen r = ⊤
    rw [← range]
    exact Scheme.Hom.preimage_opensRange p
  let N := (Modules.pullback p).obj M
  obtain ⟨t, ht⟩ := (bijective_unit_app_of_le_opensRange p M D range.ge).surjective
    (rM N (le_top : p ⁻¹ᵁ D ≤ ⊤) s)
  change pullbackLocalSection p t = N.presheaf.map (homOfLE le_top).op s at ht
  have compact : IsCompact ((⊤ : X.Opens) : Set X) := isCompact_univ
  have qs : IsQuasiSeparated ((⊤ : X.Opens) : Set X) := isQuasiSeparated_univ
  obtain ⟨n, x, hx⟩ := (basicOpenLocalization_of_isQuasicoherent_of_qcqs M compact qs r).1 t
  have unit : IsUnit (rO j r) := RingedSpace.isUnit_res_basicOpen X.toRingedSpace r
  have power : IsUnit (rO j (r ^ n)) := by
    rw [show rO j (r ^ n) = rO j r ^ n from map_pow (X.presheaf.map (homOfLE j).op).hom _ _]
    exact unit.pow n
  have iff (U : X.Opens) : IsFrameOn (rM M j (r • x)) U ↔ IsFrameOn t U := by
    rw [rM_smul, unit_action _ unit]
    change IsFrameOn (M.presheaf.map (homOfLE j).op x) U ↔ _
    rw [hx]
    exact unit_action _ power
  refine ⟨r • x, ?_, ?_⟩
  · have source : IsFrameOn (pullbackLocalSection p t) W := by
      rw [ht]
      exact fr.map (homOfLE le_top)
    rw [pullbackLocalSection_openImmersion] at source
    have model := isFrameOn_of_map_iso ((restrictFunctorIsoPullback p).app M) source
    have domain := isFrameOn_of_restrict_unit p M t model
    exact isFrameOn_of_map j ((p.image_le_opensRange W).trans range.le) ((iff _).mpr domain)
  · intro U hu
    have inside : U ≤ p.opensRange := (bound r x hu).trans range.ge
    have pulled := ((iff U).mp (hu.map (homOfLE j))).pullbackLocalSection p
    rw [ht] at pulled
    have incl := maximal _ (isFrameOn_of_map le_top ((le_top : p ⁻¹ᵁ U ≤ ⊤).trans full.ge) pulled)
    exact (inf_eq_right.mpr inside).ge.trans
      ((p.image_preimage_eq_opensRange_inf U).ge.trans (p.image_mono incl))

end PrincipalFrame

theorem FiniteBySections.of_forall_mem_finset_away
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f]
    (M : X.Modules) (hinv : Scheme.Modules.IsInvertible M)
    (s : Finset R) (hs : Ideal.span (s : Set R) = ⊤)
    (h : ∀ g ∈ s, Scheme.Modules.FiniteBySections
        ((Scheme.Modules.pullback (Limits.pullback.fst f
            (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g)))))).obj M)
        (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away
            g)))))) :
    Scheme.Modules.FiniteBySections M f := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : M.IsQuasicoherent := M.isQuasicoherent_of_locallyTrivial hinv.exists_trivialization
  let j (g : s) := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g.val)))
  let p (g : s) := Limits.pullback.fst f (j g)
  let r (g : s) := f.appTop ((Scheme.ΓSpecIso (.of R)).inv g.val)
  have range (g : s) : (p g).opensRange = f ⁻¹ᵁ PrimeSpectrum.basicOpen g.val := by
    ext1
    rw [Scheme.Hom.coe_opensRange, Scheme.Pullback.range_fst]
    have eq : ⇑(j g).base = PrimeSpectrum.comap (algebraMap R (Localization.Away g.val)) := by
      unfold j
      rw [Spec.map_base]
      rfl
    erw [eq, PrimeSpectrum.localization_away_comap_range (Localization.Away g.val) g.val]
    rfl
  have basic (g : s) : (p g).opensRange = X.basicOpen (r g) := by
    rw [range, ← basicOpen_eq_of_affine (R := .of R)]
    exact Scheme.preimage_basicOpen_top f _
  choose n d finite using fun g : s => h g.val g.property
  let I := Σ g : s, Fin (n g + 1)
  let U (k : I) := p k.1 ''ᵁ (d k.1).chartOpen k.2
  have chart (k : I) : ∃ m : Γ(M, ⊤), IsFrameOn m (U k) ∧
      (∀ V, IsFrameOn m V → V ≤ U k) ∧ IsAffineOpen (U k) := by
    obtain ⟨m, frame, bound⟩ := PrincipalFrame.extend (M := M) (r k.1) (p k.1) (basic k.1)
      ((d k.1).σ k.2) _ ((d k.1).framing k.2) (fun _ hV => (d k.1).le_chartOpen hV)
    have : IsFinite (d k.1).toProj := finite k.1
    exact ⟨m, frame, bound, (p k.1).isAffineOpen_iff_of_isOpenImmersion.mpr
      ((Proj.isAffineOpen_basicOpen _ _ (X_mem_one _ _ k.2) one_pos).preimage (d k.1).toProj)⟩
  let V : Option I → X.Opens := fun i => i.elim ⊥ U
  have data (i : Option I) : ∃ m : Γ(M, ⊤), IsFrameOn m (V i) ∧
      (∀ A, IsFrameOn m A → A ≤ V i) ∧ IsAffineOpen (V i) := by
    cases i with
    | some k => exact chart k
    | none =>
      refine ⟨(0 : Γ(X, ⊤)) • (0 : Γ(M, ⊤)), ?_, ?_, isAffineOpen_bot X⟩
      · exact (IsFrameOn.of_iSup (fun _ : Empty => (⊥ : X.Opens))
          (fun i => i.elim)).mono bot_le
      · intro A hA
        have zero := PrincipalFrame.bound _ _ hA
        rw [Scheme.basicOpen_zero] at zero
        exact zero
  choose m frame maximal affine using data
  have size : Fintype.card (Option I) = Fintype.card I + 1 := Fintype.card_option
  let e := Fintype.equivFinOfCardEq size
  refine finiteBySections_of_frameCover (f := f) (m ∘ e.symm) (V ∘ e.symm) ?_
    (fun i => frame _) (fun i => maximal _) (fun i => affine _)
  have base : ⨆ g : s, PrimeSpectrum.basicOpen g.val = ⊤ := by
    rw [PrimeSpectrum.iSup_basicOpen_eq_top_iff, Subtype.range_coe_subtype]
    exact hs
  apply top_unique
  intro x _
  obtain ⟨g, hg⟩ := Opens.mem_iSup.mp (base.ge (show f.base x ∈ ⊤ from trivial))
  have member : x ∈ (p g).opensRange := (range g).ge hg
  change x ∈ Set.range (p g).base at member
  obtain ⟨y, rfl⟩ := member
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp ((d g).chartOpen_cover.ge (show y ∈ ⊤ from trivial))
  refine Opens.mem_iSup.mpr ⟨e (some ⟨g, a⟩), ?_⟩
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  exact ⟨y, ha, rfl⟩

end AlgebraicGeometry.Scheme.Modules
