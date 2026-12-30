/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Descent.AlgebraDirectLimit
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import StacksFrontier.AlgebraicGeometry.LimitDescent.BaseChangeLimit

/-!
# Sections and equality of sections in an affine inverse limit

A ring direct limit gives a scheme inverse limit by taking spectra. The
base-changed schemes form a limit cone with affine transition maps, so the
structure-sheaf case of Stacks 01Z0 applies to their compact opens.
The same diagrams detect when an open cover already covers a stage.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

universe u

open AlgebraicGeometry.LimitDescent

namespace AlgebraicGeometry.Scheme.SectionDirectLimit

variable {ι : Type u} [Preorder ι]
  {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
  [DirectedSystem G fun i j h => ⇑(φ i j h)]

variable {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
  (hR : StagePresentation (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))

variable [Nonempty ι] [IsDirected ι (· ≤ ·)]

/-- The inverse diagram of spectra associated to the ring system. -/
def specDiagram : ιᵒᵖ ⥤ Scheme.{u} :=
  (ringDiagram φ).op ⋙ Scheme.Spec

scoped instance specDiagram_map_isAffine {j k : ιᵒᵖ} (f : j ⟶ k) :
    IsAffineHom ((specDiagram φ).map f) :=
  inferInstanceAs (IsAffineHom (Spec.map ((ringDiagram φ).map f.unop)))

/-- The cone induced by the structure maps of the ring colimit. -/
def specCone : Cone (specDiagram φ) :=
  Scheme.Spec.mapCone (ringCocone φ g hR).op

/-- The universal property of the cone of spectra. -/
def isLimitSpecCone : IsLimit (specCone φ g hR) :=
  isLimitOfPreserves Scheme.Spec (isColimitRingCocone φ g hR).op

/-- If two sections become equal after base change to the limit, they agree at
a common later stage. -/
theorem _root_.AlgebraicGeometry.Scheme.exists_app_eq_app_of_isCompact_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : StagePresentation (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX]
      [QuasiSeparated fX]
    (W : X.Opens) (hW : IsCompact (W : Set X)) (j : ι) (hij : i ≤ j)
    (t t' : Γ(Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij))), (Limits.pullback.fst
      fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W))
    (h : ∀ (c : Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i))) ⟶ Limits.pullback fX
      (Spec.map (CommRingCat.ofHom (φ i j hij)))),
        c ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = Limits.pullback.fst
          fX (Spec.map (CommRingCat.ofHom (g i))) →
        c ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = Limits.pullback.snd
          fX (Spec.map (CommRingCat.ofHom (g i))) ≫ Spec.map (CommRingCat.ofHom (g j)) →
        c.app ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W) t = c.app
          ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W) t') :
    ∃ (j' : ι) (hjj' : j ≤ j'),
      ∀ (c : Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j' (hij.trans hjj')))) ⟶
        Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij)))),
        c ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = Limits.pullback.fst
          fX (Spec.map (CommRingCat.ofHom (φ i j' (hij.trans hjj')))) →
        c ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = Limits.pullback.snd
          fX (Spec.map (CommRingCat.ofHom (φ i j' (hij.trans hjj')))) ≫ Spec.map (CommRingCat.ofHom
          (φ j j' hjj')) →
        c.app ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W) t = c.app
          ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W) t' := by
  let D := specDiagram φ
  let B := specCone φ g hR
  let P := bcDiagram D (op i) (Over.mk fX)
  let C := bcCone D B (op i) (Over.mk fX)
  let a : Over (op i) := Over.mk (homOfLE hij).op
  let U : (P.obj a).Opens := Limits.pullback.fst fX (D.map a.hom) ⁻¹ᵁ W
  let : IsAffineHom (Limits.pullback.fst fX (D.map a.hom)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback fX (D.map a.hom)).flip
      (specDiagram_map_isAffine φ a.hom)
  have hU : IsCompact (U : Set (P.obj a)) :=
    (Limits.pullback.fst fX (D.map a.hom)).isCompact_preimage hW
  have hEq : (C.π.app a).app U t = (C.π.app a).app U t' :=
    h (C.π.app a) (bcπ_fst D B (op i) (Over.mk fX) a)
      (bcπ_snd D B (op i) (Over.mk fX) a)
  let affineChangeTransitions : ∀ {j k : Over (op i)} (f : j ⟶ k), IsAffineHom (P.map f) :=
    fun f => isAffineHom_bcDiagram_map D (op i) (Over.mk fX) f
  obtain ⟨b, f, eqAtStage⟩ := @exists_app_map_eq_map_of_isLimit _ _ P C
    (isLimitBcCone D B (op i) (Over.mk fX) (isLimitSpecCone φ g hR)) inferInstance
    affineChangeTransitions a U hU t t' hEq
  refine ⟨b.left.unop, leOfHom f.left.unop, fun c hc₁ hc₂ => ?_⟩
  have hc : c = P.map f := Limits.pullback.hom_ext
    (hc₁.trans (bcMap_fst D (op i) (Over.mk fX) f).symm)
    (hc₂.trans (bcMap_snd D (op i) (Over.mk fX) f).symm)
  rw [hc]
  exact eqAtStage

private def sectionsOfOpenEq {X : Scheme.{u}} {U V : X.Opens} (h : U = V) :
    Γ(U.toScheme, ⊤) ≅ Γ(X, V) :=
  h ▸ U.topIso

private theorem app_resLE_sections {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U₀ U : Y.Opens} {V₀ V : X.Opens} (hU : U₀ = U) (hV : V₀ = V)
    (h : V₀ ≤ f ⁻¹ᵁ U₀) (e : V = f ⁻¹ᵁ U) (t : Γ(U₀.toScheme, ⊤)) :
    (sectionsOfOpenEq hV).hom ((f.resLE U₀ V₀ h).appTop t) =
      X.presheaf.map (eqToHom e).op (f.app U ((sectionsOfOpenEq hU).hom t)) := by
  subst U₀
  subst V₀
  subst V
  have comp : (f.resLE U (f ⁻¹ᵁ U) h).app ⊤ ≫ (f ⁻¹ᵁ U).topIso.hom =
      U.topIso.hom ≫ f.app U ≫ X.presheaf.map (eqToHom rfl).op := by
    rw [Scheme.Hom.resLE_app_top, ← Scheme.Hom.app_eq_appLE]
    change (U.topIso.hom ≫ f.app U ≫ (f ⁻¹ᵁ U).topIso.inv) ≫ (f ⁻¹ᵁ U).topIso.hom =
      U.topIso.hom ≫ f.app U ≫ X.presheaf.map (eqToHom (rfl : f ⁻¹ᵁ U = f ⁻¹ᵁ U)).op
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [eqToHom_refl, op_id, X.presheaf.map_id, Category.comp_id]
  exact congrArg (fun m : Γ(U.toScheme, ⊤) ⟶ Γ(X, f ⁻¹ᵁ U) => m t) comp

/-- A section on the preimage of a compact open in the limit comes from a
section at a later stage. -/
theorem _root_.AlgebraicGeometry.Scheme.exists_app_eq_of_isCompact_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : StagePresentation (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX]
      [QuasiSeparated fX]
    (W : X.Opens) (hW : IsCompact (W : Set X))
    (s : Γ(Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i))), (Limits.pullback.fst fX
      (Spec.map (CommRingCat.ofHom (g i)))) ⁻¹ᵁ W)) :
    ∃ (j : ι) (hij : i ≤ j) (t : Γ(Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij))),
      (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W)),
      ∀ (c : Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i))) ⟶ Limits.pullback fX (Spec.map
        (CommRingCat.ofHom (φ i j hij)))),
        c ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = Limits.pullback.fst
          fX (Spec.map (CommRingCat.ofHom (g i))) →
        c ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = Limits.pullback.snd
          fX (Spec.map (CommRingCat.ofHom (g i))) ≫ Spec.map (CommRingCat.ofHom (g j)) →
        ∀ e : (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i)))) ⁻¹ᵁ W = c ⁻¹ᵁ
          ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W),
          (Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i)))).presheaf.map (eqToHom e).op
            (c.app ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W) t) =
            s := by
  let D := specDiagram φ
  let B := specCone φ g hR
  let P := bcDiagram D (op i) (Over.mk fX)
  let C := bcCone D B (op i) (Over.mk fX)
  let a : Over (op i) := Over.mk (𝟙 (op i))
  let U : (P.obj a).Opens := Limits.pullback.fst fX (D.map a.hom) ⁻¹ᵁ W
  let Q := opensDiagram P a U
  let L := opensCone P C a U
  let affineChangeTransitions : ∀ {j k : Over (op i)} (f : j ⟶ k), IsAffineHom (P.map f) :=
    fun f => isAffineHom_bcDiagram_map D (op i) (Over.mk fX) f
  let hC := isLimitBcCone D B (op i) (Over.mk fX) (isLimitSpecCone φ g hR)
  have stageOpen (b : Over a) : (P.map b.hom) ⁻¹ᵁ U =
      Limits.pullback.fst fX (D.map b.left.hom) ⁻¹ᵁ W := by
    change (P.map b.hom) ⁻¹ᵁ Limits.pullback.fst fX (D.map a.hom) ⁻¹ᵁ W = _
    exact (Scheme.Hom.comp_preimage (P.map b.hom)
      (Limits.pullback.fst fX (D.map a.hom)) W).symm.trans
      (congrArg (fun m : P.obj b.left ⟶ X => m ⁻¹ᵁ W)
        (bcMap_fst D (op i) (Over.mk fX) b.hom))
  have limitOpen : (C.π.app a) ⁻¹ᵁ U = Limits.pullback.fst fX (B.π.app (op i)) ⁻¹ᵁ W := by
    exact (Scheme.Hom.comp_preimage (C.π.app a)
      (Limits.pullback.fst fX (D.map a.hom)) W).symm.trans
      (congrArg (fun m : C.pt ⟶ X => m ⁻¹ᵁ W)
        (bcπ_fst D B (op i) (Over.mk fX) a))
  let compactOpenStages (b : Over a) : CompactSpace (Q.obj b) := by
    let : IsAffineHom (Limits.pullback.fst fX (D.map b.left.hom)) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback fX (D.map b.left.hom)).flip
        (specDiagram_map_isAffine φ b.left.hom)
    change CompactSpace ↥((P.map b.hom) ⁻¹ᵁ U).toScheme
    rw [stageOpen b]
    exact isCompact_iff_compactSpace.mp ((Limits.pullback.fst fX
      (D.map b.left.hom)).isCompact_preimage hW)
  let quasiSeparatedStages (b : Over a) : QuasiSeparatedSpace (Q.obj b) := by
    have : QuasiSeparatedSpace X :=
      (quasiSeparated_iff_quasiSeparatedSpace fX).mp ‹QuasiSeparated fX›
    let p := Limits.pullback.fst fX (D.map b.left.hom)
    let : IsAffineHom p :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback fX (D.map b.left.hom)).flip
        (specDiagram_map_isAffine φ b.left.hom)
    have : QuasiSeparatedSpace (P.obj b.left) :=
      (quasiSeparated_iff_quasiSeparatedSpace p).mp (inferInstance : QuasiSeparated p)
    exact ((P.map b.hom) ⁻¹ᵁ U).isOpen.isOpenEmbedding_subtypeVal.quasiSeparatedSpace
  let s₀ : Γ(L.pt, ⊤) := (sectionsOfOpenEq limitOpen).inv s
  obtain ⟨b, t₀, htb⟩ := exists_appTop_π_eq_of_isLimit Q L (isLimitOpensCone P C hC a U) s₀
  refine ⟨b.left.left.unop, leOfHom b.left.hom.unop, (sectionsOfOpenEq (stageOpen b)).hom t₀,
    fun c hc₁ hc₂ e => ?_⟩
  have hc : c = C.π.app b.left := Limits.pullback.hom_ext
    (hc₁.trans (bcπ_fst D B (op i) (Over.mk fX) b.left).symm)
    (hc₂.trans (bcπ_snd D B (op i) (Over.mk fX) b.left).symm)
  subst c
  have result := congrArg ((sectionsOfOpenEq limitOpen).hom) htb
  change (sectionsOfOpenEq limitOpen).hom ((sectionsOfOpenEq limitOpen).inv s) = _ at result
  have cancel : (sectionsOfOpenEq limitOpen).hom ((sectionsOfOpenEq limitOpen).inv s) = s :=
    Iso.inv_hom_id_apply (sectionsOfOpenEq limitOpen) s
  have le : (C.π.app a) ⁻¹ᵁ U ≤ (C.π.app b.left) ⁻¹ᵁ ((P.map b.hom) ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, C.w b.hom]
  exact ((cancel.symm.trans result).trans
    (app_resLE_sections _ (stageOpen b) limitOpen le e t₀)).symm


/-- An open cover after base change to the limit already covers a later stage. -/
theorem _root_.AlgebraicGeometry.Scheme.exists_iSup_preimage_eq_top_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : StagePresentation (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX]
      [QuasiSeparated fX]
    {κ : Type u} (W : κ → X.Opens)
    (hcov : (⨆ k, (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i)))) ⁻¹ᵁ W k) = ⊤) :
    ∃ (j : ι) (hij : i ≤ j), (⨆ k, (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j
      hij)))) ⁻¹ᵁ W k) = ⊤ := by
  let D := specDiagram φ
  let B := specCone φ g hR
  let P := bcDiagram D (op i) (Over.mk fX)
  let C := bcCone D B (op i) (Over.mk fX)
  let a : Over (op i) := Over.mk (𝟙 (op i))
  let U : (P.obj a).Opens := Limits.pullback.fst fX (D.map a.hom) ⁻¹ᵁ iSup W
  let affineChangeTransitions : ∀ {j k : Over (op i)} (f : j ⟶ k), IsAffineHom (P.map f) :=
    fun f => isAffineHom_bcDiagram_map D (op i) (Over.mk fX) f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace fX
  let compactStages (b : Over (op i)) : CompactSpace (P.obj b) :=
    @compactSpace_bcDiagram_obj _ _ D (op i) (Over.mk fX) inferInstance ‹CompactSpace X› b
  have coversUnion : Limits.pullback.fst fX (B.π.app (op i)) ⁻¹ᵁ iSup W = ⊤ :=
    ((Limits.pullback.fst fX (B.π.app (op i))).preimage_iSup W).trans hcov
  have coverAtLimit : (C.π.app a) ⁻¹ᵁ U = ⊤ :=
    (Scheme.Hom.comp_preimage (C.π.app a) (Limits.pullback.fst fX (D.map a.hom))
      (iSup W)).symm.trans
      ((congrArg (fun p : C.pt ⟶ X => p ⁻¹ᵁ iSup W)
        (bcπ_fst D B (op i) (Over.mk fX) a)).trans coversUnion)
  obtain ⟨b, f, coverAtStage⟩ := @exists_map_eq_top _ _ P C
    (isLimitBcCone D B (op i) (Over.mk fX) (isLimitSpecCone φ g hR)) inferInstance
    affineChangeTransitions compactStages a U coverAtLimit
  refine ⟨b.left.unop, leOfHom b.hom.unop, ?_⟩
  have comm := congrArg (fun p : P.obj b ⟶ X => p ⁻¹ᵁ iSup W)
    (bcMap_fst D (op i) (Over.mk fX) f)
  exact ((Limits.pullback.fst fX (D.map b.hom)).preimage_iSup W).symm.trans
    (comm.symm.trans
      ((Scheme.Hom.comp_preimage (P.map f) (Limits.pullback.fst fX (D.map a.hom)) (iSup W)).trans
        coverAtStage))

end AlgebraicGeometry.Scheme.SectionDirectLimit
