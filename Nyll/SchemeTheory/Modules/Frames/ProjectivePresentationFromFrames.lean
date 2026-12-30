/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.SchemeTheory.Modules.Frames.FrameDescent
public import Nyll.SchemeTheory.Modules.Frames.FrameLocality
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackIsoUnit
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Basic
public import StacksFrontier.AlgebraicGeometry.ProjGlobalSectionsAppTop.Consumers
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.Preimage

import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
import StacksFrontier.AlgebraicGeometry.ModuleDescent.InvertibleInput

/-! # Relative projective coordinates from local frames

The nonvanishing opens and the normalized tuples come from Stacks. Evaluating
the coefficients through the base morphism extends this construction to
projective space over an arbitrary commutative ring.
-/

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one)

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.ProjectiveFromSections
open Stacks.ProjGlobalSectionsAppTop

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.ProjectivePresentation
namespace AlgebraicGeometry.Scheme.Modules.LinSys

theorem eval₂_mul_of_isHomogeneous {R ι S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (g : ι → S) (c : S) {p : MvPolynomial ι R} {n : ℕ}
    (hp : p.IsHomogeneous n) :
    MvPolynomial.eval₂ φ (fun k => c * g k) p = c ^ n * MvPolynomial.eval₂ φ g p :=
  hp.eval₂_const_mul φ g c

variable {X : Scheme.{u}} {M : X.Modules} {N : ℕ}

variable (σ : Fin (N + 1) → Γ(M, ⊤))

private def Umax (i : Fin (N + 1)) : X.Opens :=
  sSup {V | _root_.AlgebraicGeometry.Scheme.Modules.FramesBelow (σ i) V}

private theorem maximalFrame (i : Fin (N + 1)) :
    _root_.AlgebraicGeometry.Scheme.Modules.IsFrameOn (σ i) (Umax σ i) := by
  unfold Umax
  rw [sSup_eq_iSup']
  exact _root_.AlgebraicGeometry.Scheme.Modules.IsFrameOn.of_iSup _
    (fun V W _ j => V.property W j)

private theorem invertible (h : IsOpenCover (Umax σ)) :
    Stacks.Ample.IsInvertibleModule X M := by
  refine Stacks.ModuleDescent.isInvertible_of_isFiniteLocallyFreeOfRank_one X M
    (M.isFiniteLocallyFreeOfRank_one_of_locallyTrivial ?_)
  intro x
  have hx : x ∈ ⨆ i, Umax σ i := by
    rw [show iSup (Umax σ) = ⊤ from h]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨_, hi, (maximalFrame σ i).nonempty_pullback_iso_unit _ le_top le_rfl⟩

section Relative

variable {R : Type u} [CommRing R] (f : X ⟶ Spec (.of R))
variable [Stacks.Ample.IsInvertibleModule X M]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R

private theorem coverBound (i : Fin (N + 1)) : Umax σ i ≤ nvCover σ i := by
  intro x hx
  exact (Stacks.NonvanishingOpen.mem_nonvanishingOpen X M (σ i) x).mpr
    (_root_.AlgebraicGeometry.Scheme.Modules.nonvanishing_of_frame (maximalFrame σ i) hx)

private theorem nvFull (h : IsOpenCover (Umax σ)) : IsOpenCover (nvCover σ) :=
  top_le_iff.mp ((show iSup (Umax σ) = ⊤ from h).ge.trans (iSup_mono (coverBound σ)))

private def coefficients {Y : Scheme.{u}} (p : Y ⟶ Spec (.of R)) : R →+* Γ(Y, ⊤) :=
  p.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom

private def evaluate (i : Fin (N + 1)) :
    MvPolynomial (Fin (N + 1)) R →+* Γ((nvCover σ i).toScheme, ⊤) :=
  MvPolynomial.eval₂Hom (coefficients ((nvCover σ i).ι ≫ f)) (chartRatio σ i)

private theorem variableValue (i k : Fin (N + 1)) :
    evaluate σ f i (MvPolynomial.X k) = chartRatio σ i k :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem spans (i : Fin (N + 1)) :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map (evaluate σ f i) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have hx := HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 one_pos (X_mem_one R N i)
  simpa only [variableValue, chartRatio_self] using Ideal.mem_map_of_mem (evaluate σ f i) hx

private def patch (i : Fin (N + 1)) : (nvCover σ i).toScheme ⟶ Proj 𝒜 :=
  Proj.fromOfGlobalSections 𝒜 (evaluate σ f i) (spans σ f i)

private theorem patchOver (i : Fin (N + 1)) :
    patch σ f i ≫ ProjSpace.π R N = (nvCover σ i).ι ≫ f := by
  let p := (nvCover σ i).ι ≫ f
  have hc : ((evaluate σ f i).comp (algebraMap (𝒜 0) (MvPolynomial (Fin (N + 1)) R))).comp
      (ProjSpace.grad0Equiv R N).toRingHom = coefficients p := by
    ext r
    change MvPolynomial.eval₂Hom (coefficients p) (chartRatio σ i) (MvPolynomial.C r) = _
    rw [MvPolynomial.eval₂Hom_C]
  rw [patch, ProjSpace.π, ← Category.assoc, Proj.fromOfGlobalSections_toSpecZero,
    Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hc]
  change (nvCover σ i).toScheme.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop) = p
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

private theorem restrictEval (i : Fin (N + 1)) {W : X.Opens} (h : W ≤ nvCover σ i) :
    (X.homOfLE h).appTop.hom.comp (evaluate σ f i) =
      MvPolynomial.eval₂Hom (coefficients (W.ι ≫ f))
        (fun k => (X.homOfLE h).appTop (chartRatio σ i k)) := by
  have hc : (X.homOfLE h).appTop.hom.comp (coefficients ((nvCover σ i).ι ≫ f)) =
      coefficients (W.ι ≫ f) := by
    change coefficients (X.homOfLE h ≫ (nvCover σ i).ι ≫ f) = _
    rw [Scheme.homOfLE_ι_assoc]
  rw [evaluate, MvPolynomial.comp_eval₂Hom, hc]

private theorem agree (i j : Fin (N + 1)) :
    pullback.fst (nvCover σ i).ι (nvCover σ j).ι ≫ patch σ f i =
      pullback.snd (nvCover σ i).ι (nvCover σ j).ι ≫ patch σ f j := by
  rw [← cancel_epi (isPullback_opens_inf (nvCover σ i) (nvCover σ j)).isoPullback.hom,
    IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
  let a := X.homOfLE (inf_le_left : nvCover σ i ⊓ nvCover σ j ≤ nvCover σ i)
  let b := X.homOfLE (inf_le_right : nvCover σ i ⊓ nvCover σ j ≤ nvCover σ j)
  refine (Proj.comp_fromOfGlobalSections 𝒜 a _ (spans σ f i)
    (Proj.map_irrelevant_comp_appTop_eq_top _ _ _ (spans σ f i))).trans ?_
  refine Eq.trans ?_ (Proj.comp_fromOfGlobalSections 𝒜 b _ (spans σ f j)
    (Proj.map_irrelevant_comp_appTop_eq_top _ _ _ (spans σ f j))).symm
  symm
  refine Proj.fromOfGlobalSections_congr_unit _ _ _ (chartTransUnit σ i j) ?_ _ _
  intro d p hp
  unfold a b
  rw [restrictEval, restrictEval]
  have hscale : (fun k => a.appTop (chartRatio σ i k)) =
      fun k => (chartTransUnit σ i j : Γ((nvCover σ i ⊓ nvCover σ j : X.Opens).toScheme, ⊤)) *
        b.appTop (chartRatio σ j k) := funext (chartRatio_agree σ i j)
  rw [hscale]
  exact ((MvPolynomial.mem_homogeneousSubmodule d p).mp hp).eval₂Hom_const_mul _ _ _

variable (h : IsOpenCover (nvCover σ))

private def glued : X ⟶ Proj 𝒜 :=
  (X.openCoverOfIsOpenCover _ h).glueMorphisms (patch σ f) (agree σ f)

private theorem onPatch (i : Fin (N + 1)) :
    (nvCover σ i).ι ≫ glued σ f h = patch σ f i :=
  (X.openCoverOfIsOpenCover _ h).ι_glueMorphisms (patch σ f) (agree σ f) i

private theorem overBase : glued σ f h ≫ ProjSpace.π R N = f := by
  refine Scheme.Cover.hom_ext (X.openCoverOfIsOpenCover _ h) _ _ ?_
  intro i
  change (nvCover σ i).ι ≫ _ = (nvCover σ i).ι ≫ f
  erw [← Category.assoc, onPatch, patchOver]

private theorem principal (i j : Fin (N + 1)) :
    X.basicOpen (ratio σ i j) = nvCover σ i ⊓ nvCover σ j := by
  have hf : _root_.AlgebraicGeometry.Scheme.Modules.IsFrameOn (σ i) (nvCover σ i) :=
    fun _ _ e => Stacks.NonvanishingSpelling.bijective_smul X M _ e
  let t := hf.toTrivialization (W := nvCover σ i) le_top le_rfl
  have value : Stacks.NonvanishingOpen.trivTop t (σ j) = ratio σ i j := by
    let e := hf.parametrization (W := nvCover σ i) le_top le_rfl
    change e.symm (M.presheaf.map (homOfLE le_top).op (σ j)) = _
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (ratio_smul σ i j).symm
  have test (x : X) (hx : x ∈ nvCover σ i) :
      x ∈ X.basicOpen (ratio σ i j) ↔ x ∈ nvCover σ j := by
    rw [Scheme.mem_basicOpen _ _ x hx, ← value]
    exact (Stacks.NonvanishingOpen.mem_nonvanishingLocus_iff_isUnit t (σ j) hx).symm.trans
      (Stacks.NonvanishingOpen.mem_nonvanishingOpen X M (σ j) x).symm
  ext x
  exact ⟨fun hx => ⟨X.basicOpen_le _ hx, (test x (X.basicOpen_le _ hx)).mp hx⟩,
    fun hx => (test x hx.1).mpr hx.2⟩

private theorem inverseChart (j : Fin (N + 1)) :
    glued σ f h ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X j) = nvCover σ j := by
  let B := glued σ f h ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X j)
  have localEq (i : Fin (N + 1)) : nvCover σ i ⊓ B = nvCover σ i ⊓ nvCover σ j := by
    refine Eq.trans ((congrArg (· ⊓ B) (Scheme.Opens.opensRange_ι (nvCover σ i)).symm).trans
      (Scheme.Hom.image_preimage_eq_opensRange_inf (nvCover σ i).ι B).symm) ?_
    unfold B
    rw [← Scheme.Hom.comp_preimage, onPatch, patch,
      Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 _ _ one_pos (X_mem_one R N j),
      variableValue, chartRatio, Scheme.Opens.ι_image_basicOpen_topIso_inv, principal]
  ext x
  have hx : x ∈ ⨆ i, nvCover σ i := by
    rw [show iSup (nvCover σ) = ⊤ from h]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨fun e => (show x ∈ nvCover σ i ⊓ nvCover σ j from
      (localEq i) ▸ (show x ∈ nvCover σ i ⊓ B from ⟨hi, e⟩)).2,
    fun e => (show x ∈ nvCover σ i ⊓ B from
      (localEq i).symm ▸ (show x ∈ nvCover σ i ⊓ nvCover σ j from ⟨hi, e⟩)).2⟩

/-- On any normalized tuple the degree-zero fraction reads off the numerator. -/
theorem readNormalized {Y : Scheme.{u}}
    (q : MvPolynomial (Fin (N + 1)) R →+* Γ(Y, ⊤))
    (hq : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map q = ⊤)
    (i j : Fin (N + 1)) (hi : q (MvPolynomial.X i) = 1)
    (full : ⊤ ≤ Proj.fromOfGlobalSections 𝒜 q hq ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X i)) :
    (Proj.fromOfGlobalSections 𝒜 q hq).appLE _ ⊤ full
      (Proj.awayToSection 𝒜 _ (ProjSpace.ratio R N i j)) = q (MvPolynomial.X j) := by
  have d := X_mem_one R N i
  let B := Y.basicOpen (q (MvPolynomial.X i))
  have e := toBasicOpenOfGlobalSections_appTop 𝒜 q one_pos d
  rw [← Proj.fromOfGlobalSections_resLE 𝒜 q hq one_pos d, topIso_inv_resLE_appTop,
    ← Category.assoc, cancel_mono] at e
  have v := ConcreteCategory.congr_hom e (ProjSpace.ratio R N i j)
  have t : resTop B (q (MvPolynomial.X i)) * (1 : Γ(Y, B)) = 1 := by
    rw [hi, map_one, mul_one]
  have frac : projAwayHom 𝒜 q (ProjSpace.ratio R N i j) = resTop B (q (MvPolynomial.X j)) := by
    rw [ProjSpace.ratio, projAwayHom_apply_mk_of_mul_eq_one 𝒜 q d _ _ _ t, one_pow, mul_one]
  suffices ∀ (U : Y.Opens) (_ : U = ⊤)
      (l : U ≤ Proj.fromOfGlobalSections 𝒜 q hq ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X i)),
      (Proj.fromOfGlobalSections 𝒜 q hq).appLE _ U l
        (Proj.awayToSection 𝒜 _ (ProjSpace.ratio R N i j)) = resTop U (q (MvPolynomial.X j)) →
      (Proj.fromOfGlobalSections 𝒜 q hq).appLE _ ⊤ full
        (Proj.awayToSection 𝒜 _ (ProjSpace.ratio R N i j)) = q (MvPolynomial.X j) by
    exact this B (by unfold B; rw [hi, Scheme.basicOpen_one])
      (Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 q hq one_pos d).ge (v.trans frac)
  intro U hu l hv
  subst U
  refine hv.trans ?_
  change Y.presheaf.map (𝟙 _) (q (MvPolynomial.X j)) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

private theorem appAlongEqual {Y : Scheme.{u}} {a b : X ⟶ Y} (e : a = b)
    (D : Y.Opens) (W : X.Opens) (r : W ≤ a ⁻¹ᵁ D) (s : W ≤ b ⁻¹ᵁ D) :
    a.appLE D W r = b.appLE D W s := by
  subst b
  rfl

private theorem readRatio (i j : Fin (N + 1)) :
    (glued σ f h).appLE _ _ (inverseChart σ f h i).ge
      (Proj.awayToSection 𝒜 _ (ProjSpace.ratio R N i j)) = ratio σ i j := by
  let V := nvCover σ i
  have full : ⊤ ≤ patch σ f i ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X i) := by
    rw [← onPatch σ f h, Scheme.Hom.comp_preimage, inverseChart, Scheme.Opens.ι_preimage_self]
  have lift : V.topIso.inv = V.ι.appLE V ⊤ V.ι_preimage_self.ge := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  apply (ConcreteCategory.bijective_of_isIso V.topIso.inv).injective
  change V.topIso.inv _ = chartRatio σ i j
  rw [lift, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE,
    appAlongEqual (onPatch σ f h i) _ ⊤ _ full]
  exact (readNormalized (evaluate σ f i) (spans σ f i) i j
    ((variableValue σ f i i).trans (chartRatio_self σ i)) full).trans (variableValue σ f i j)

private def presentation : M.ProjPresentation f N where
  σ := σ
  toProj := glued σ f h
  toProj_π := overBase σ f h
  frame := fun i _ l => Stacks.NonvanishingSpelling.bijective_smul X M (σ i)
    (l.trans (inverseChart σ f h i).le)
  app_ratio_smul := by
    intro i j
    rw [Scheme.Hom.app_eq_appLE]
    suffices ∀ (W : X.Opens) (_ : W = nvCover σ i)
        (l : W ≤ glued σ f h ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X i)),
        (glued σ f h).appLE _ W l (Proj.awayToSection 𝒜 _ (ProjSpace.ratio R N i j)) •
          M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (σ i) =
            M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (σ j) from
      this _ (inverseChart σ f h i) le_rfl
    intro W hw l
    subst W
    rw [readRatio]
    exact ratio_smul σ i j

end Relative

theorem _root_.AlgebraicGeometry.Scheme.Modules.exists_projPresentation_of_iSup_eq_top
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (M : X.Modules)
    (N : ℕ) (σ : Fin (N + 1) → Γ(M, ⊤))
    (U : Fin (N + 1) → X.Opens) (hU : iSup U = ⊤)
    (hframe : ∀ i (V : X.Opens), V ≤ U i →
       Function.Bijective fun g : Γ(X, V) => g • (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (σ
         i) : Γ(M, V))) :
    ∃ 𝔓 : M.ProjPresentation f N, 𝔓.σ = σ ∧ ∀ i, U i ≤ 𝔓.toProj ⁻¹ᵁ Proj.basicOpen _
      (MvPolynomial.X i) := by
  have contained (i : Fin (N + 1)) : U i ≤ Umax σ i := le_sSup (hframe i)
  have hc : IsOpenCover (Umax σ) := top_le_iff.mp (hU.ge.trans (iSup_mono contained))
  have := invertible σ hc
  let h := nvFull σ hc
  exact ⟨presentation σ f h, rfl, fun i =>
    (contained i).trans ((coverBound σ i).trans (inverseChart σ f h i).ge)⟩

end AlgebraicGeometry.Scheme.Modules.LinSys
end AlgebraicCurves.Geometry.Sheaves.Proofs.ProjectivePresentation

end
