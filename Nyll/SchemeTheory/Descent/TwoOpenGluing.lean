/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Nyll.SchemeTheory.Gluing.TwoOpenOverlap
public import Mathlib.Tactic.CategoryTheory.Reassoc

/-! # Descent by gluing two charts

Use the open-immersion pushout both for the model and for the
given scheme. The comparison is the induced arrow between these
pushouts. Its restriction to either chart is Cartesian by the
overlap criterion, reducing the base-change test to the given squares.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace exists_isPullback_glue_of_isPullback_of_isOpenImmersion

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace TwoOpenGlue

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {U₀ V₀ W₀ : Scheme.{u}} (u₀ : U₀ ⟶ Spec (CommRingCat.of R)) (v₀ : V₀ ⟶ Spec (CommRingCat.of R))
  (ia : W₀ ⟶ U₀) (ib : W₀ ⟶ V₀) [IsOpenImmersion ia] [IsOpenImmersion ib] (hab : ia ≫ u₀ = ib ≫ v₀)

/-- The two opens form a cover indexed by the two truth values. -/
noncomputable def coverX {X U V : Scheme.{u}} (jU : U ⟶ X) (jV : V ⟶ X)
    [IsOpenImmersion jU] [IsOpenImmersion jV]
    (hcov : Set.range jU.base ∪ Set.range jV.base = Set.univ) : X.OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun b => cond b U V) (fun b => b.rec jV jU)
    (fun x => by
      have hx := (Set.eq_univ_iff_forall.mp hcov) x
      exact Or.elim hx (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩))
    (fun b => by
      cases b
      · exact inferInstanceAs (IsOpenImmersion jV)
      · exact inferInstanceAs (IsOpenImmersion jU))

/-- Model obtained from the span of open immersions. -/
noncomputable abbrev X₀ := pushout ia ib

/-- Left chart. -/
noncomputable abbrev iU : U₀ ⟶ X₀ ia ib := pushout.inl ia ib

/-- Right chart. -/
noncomputable abbrev iV : V₀ ⟶ X₀ ia ib := pushout.inr ia ib

theorem ia_iU_eq_ib_iV : ia ≫ iU ia ib = ib ≫ iV ia ib := pushout.condition

/-- Structure morphism given by the pushout universal property. -/
noncomputable def f₀ : X₀ ia ib ⟶ Spec (CommRingCat.of R) :=
  pushout.desc u₀ v₀ hab

theorem iU_f₀ : iU ia ib ≫ f₀ u₀ v₀ ia ib hab = u₀ := pushout.inl_desc _ _ _
theorem iV_f₀ : iV ia ib ≫ f₀ u₀ v₀ ia ib hab = v₀ := pushout.inr_desc _ _ _

theorem cover (x : ↥(X₀ ia ib)) :
    x ∈ Set.range (iU ia ib).base ∨ x ∈ Set.range (iV ia ib).base :=
  pushout_jointly_surjective ia ib x

theorem range_union : Set.range (iU ia ib).base ∪ Set.range (iV ia ib).base = Set.univ :=
  Set.eq_univ_of_forall (pushout_jointly_surjective ia ib)

theorem preimage_iV_iU : iV ia ib ⁻¹ᵁ (iU ia ib).opensRange = ib.opensRange :=
  preimage_opensRange_pushout_inl ia ib

theorem isPullback_charts : IsPullback ia ib (iU ia ib) (iV ia ib) :=
  isPullback_pushout_inl_inr ia ib

/-- The pushout cover has no additional overlap index. -/
noncomputable def coverX₀ : (X₀ ia ib).OpenCover :=
  coverX (iU ia ib) (iV ia ib) (range_union ia ib)

section props
variable [QuasiCompact u₀] [QuasiSeparated u₀] [LocallyOfFinitePresentation u₀]
  [QuasiCompact v₀] [QuasiSeparated v₀] [LocallyOfFinitePresentation v₀] [QuasiCompact (ia ≫ u₀)]

omit [QuasiCompact u₀] [QuasiSeparated u₀] [QuasiCompact v₀] [QuasiSeparated v₀]
  [QuasiCompact (ia ≫ u₀)] in
theorem lfp : LocallyOfFinitePresentation (f₀ u₀ v₀ ia ib hab) := by
  have : IsZariskiLocalAtSource (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFinitePresentation)
    (coverX₀ ia ib)).mpr
  intro b
  cases b
  · change LocallyOfFinitePresentation (iV ia ib ≫ f₀ u₀ v₀ ia ib hab)
    rw [iV_f₀]
    infer_instance
  · change LocallyOfFinitePresentation (iU ia ib ≫ f₀ u₀ v₀ ia ib hab)
    rw [iU_f₀]
    infer_instance

omit [QuasiSeparated u₀] [LocallyOfFinitePresentation u₀] [QuasiSeparated v₀]
  [LocallyOfFinitePresentation v₀] [QuasiCompact (ia ≫ u₀)] in
theorem qc : QuasiCompact (f₀ u₀ v₀ ia ib hab) := by
  have : CompactSpace U₀ := QuasiCompact.compactSpace_of_compactSpace u₀
  have : CompactSpace V₀ := QuasiCompact.compactSpace_of_compactSpace v₀
  apply (quasiCompact_iff_compactSpace _).mpr
  refine ⟨?_⟩
  exact (range_union ia ib) ▸
    (isCompact_range (iU ia ib).base.hom.continuous).union
      (isCompact_range (iV ia ib).base.hom.continuous)

end props

namespace QSGlue

local instance : IsZariskiLocalAtTarget (@QuasiCompact : MorphismProperty Scheme.{u}) :=
  @HasAffineProperty.instIsZariskiLocalAtTarget _ _
    instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat

variable {S Y' : Scheme.{u}} (f' : Y' ⟶ S)

/-- The graph of the overlap in the relative product. -/
noncomputable abbrev δ {P Q : Scheme.{u}} (jP : P ⟶ Y') (jQ : Q ⟶ Y') :
    pullback jP jQ ⟶ pullback (jP ≫ f') (jQ ≫ f') :=
  pullback.mapDesc jP jQ f'

theorem property_δ_of_isPullback (M : MorphismProperty Scheme.{u}) [M.RespectsIso]
    {P Q U : Scheme.{u}} (jA : P ⟶ Y') (jB : Q ⟶ Y')
    (uA : U ⟶ P) (uB : U ⟶ Q) (hsq : IsPullback uA uB jA jB)
    (hΓ : M (pullback.lift uA uB
      (by rw [← Category.assoc, hsq.w, Category.assoc]) : U ⟶ pullback (jA ≫ f') (jB ≫ f'))) :
    M (δ f' jA jB) := by
  apply (MorphismProperty.cancel_left_of_respectsIso M hsq.isoPullback.hom _).mp
  have eq : hsq.isoPullback.hom ≫ δ f' jA jB =
      pullback.lift uA uB (by rw [← Category.assoc, hsq.w, Category.assoc]) := by
    apply pullback.hom_ext <;>
      simp only [δ, pullback.mapDesc, pullback.map, Category.assoc, pullback.lift_fst,
        pullback.lift_snd, Category.comp_id, hsq.isoPullback_hom_fst, hsq.isoPullback_hom_snd]
  exact eq.symm ▸ hΓ

theorem property_δ_self (Q : MorphismProperty Scheme.{u}) [Q.RespectsIso]
    {P : Scheme.{u}} (j : P ⟶ Y') [Mono j]
    (hj : Q (pullback.diagonal (j ≫ f'))) : Q (δ f' j j) := by
  have sq : IsPullback (𝟙 P) (𝟙 P) j j := IsPullback.of_horiz_isIso_mono ⟨rfl⟩
  exact property_δ_of_isPullback f' Q j j _ _ sq hj

theorem property_δ_symm (M : MorphismProperty Scheme.{u}) [M.RespectsIso]
    {P Q : Scheme.{u}} (jA : P ⟶ Y') (jB : Q ⟶ Y')
    (hδ : M (δ f' jA jB)) : M (δ f' jB jA) := by
  have sq := (IsPullback.of_hasPullback jA jB).flip
  apply property_δ_of_isPullback f' M jB jA _ _ sq
  let e := pullbackSymmetry (jA ≫ f') (jB ≫ f')
  have eq : δ f' jA jB ≫ e.hom =
      pullback.lift (pullback.snd jA jB) (pullback.fst jA jB)
        (by rw [← Category.assoc, sq.w, Category.assoc]) := by
    apply pullback.hom_ext <;>
      simp only [e, Category.assoc, pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd,
        δ, pullback.mapDesc, pullback.map, pullback.lift_fst, pullback.lift_snd, Category.comp_id]
  rw [← eq, MorphismProperty.cancel_right_of_respectsIso M]
  exact hδ

/-- Test a diagonal property on the four products of the two charts. -/
theorem property_diagonal_glue (M : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget M] {P Q U : Scheme.{u}}
    (jA : P ⟶ Y') (jB : Q ⟶ Y') [IsOpenImmersion jA] [IsOpenImmersion jB]
    (hcov : Set.range jA.base ∪ Set.range jB.base = Set.univ)
    (hA : M (pullback.diagonal (jA ≫ f'))) (hB : M (pullback.diagonal (jB ≫ f')))
    (uA : U ⟶ P) (uB : U ⟶ Q) (hsq : IsPullback uA uB jA jB)
    (hΓ : M (pullback.lift uA uB
      (by rw [← Category.assoc, hsq.w, Category.assoc]) : U ⟶ pullback (jA ≫ f') (jB ≫ f'))) :
    M (pullback.diagonal f') := by
  let D := coverX jA jB hcov
  have cross := property_δ_of_isPullback f' M jA jB uA uB hsq hΓ
  have localGraph (i j : Bool) : M (δ f' (D.f i) (D.f j)) := by
    cases i <;> cases j
    · exact property_δ_self f' M jB hB
    · exact property_δ_symm f' M jA jB cross
    · exact cross
    · exact property_δ_self f' M jA hA
  apply IsZariskiLocalAtTarget.of_openCover (P := M)
    (Scheme.Pullback.openCoverOfLeftRight D D f' f')
  rintro ⟨i, j⟩
  have sq := pullback_map_diagonal_isPullback (D.f i) (D.f j) f'
  apply (MorphismProperty.cancel_left_of_respectsIso M sq.isoPullback.hom _).mp
  erw [sq.isoPullback_hom_snd]
  exact localGraph i j

local instance : MorphismProperty.RespectsIso (@QuasiCompact : MorphismProperty Scheme.{u}) :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f hf =>
    have : IsIso f := hf
    inferInstance

theorem quasiCompact_δ_self {P : Scheme.{u}} (j : P ⟶ Y') [Mono j] [QuasiSeparated (j ≫ f')] :
    QuasiCompact (δ f' j j) :=
  property_δ_self f' @QuasiCompact j inferInstance

theorem quasiCompact_δ_of_isPullback {P Q U : Scheme.{u}} (jA : P ⟶ Y') (jB : Q ⟶ Y')
    (uA : U ⟶ P) (uB : U ⟶ Q) (hsq : IsPullback uA uB jA jB)
    (hΓ : QuasiCompact (pullback.lift uA uB
      (by rw [← Category.assoc, hsq.w, Category.assoc]) : U ⟶ pullback (jA ≫ f') (jB ≫ f'))) :
    QuasiCompact (δ f' jA jB) :=
  property_δ_of_isPullback f' @QuasiCompact jA jB uA uB hsq hΓ

theorem quasiCompact_δ_symm {P Q : Scheme.{u}} (jA : P ⟶ Y') (jB : Q ⟶ Y')
    [QuasiCompact (δ f' jA jB)] : QuasiCompact (δ f' jB jA) :=
  property_δ_symm f' @QuasiCompact jA jB inferInstance

theorem quasiSeparated_glue {P Q U : Scheme.{u}}
    (jA : P ⟶ Y') (jB : Q ⟶ Y') [IsOpenImmersion jA] [IsOpenImmersion jB]
    (hcov : Set.range jA.base ∪ Set.range jB.base = Set.univ)
    [QuasiSeparated (jA ≫ f')] [QuasiSeparated (jB ≫ f')]
    (uA : U ⟶ P) (uB : U ⟶ Q) (hsq : IsPullback uA uB jA jB)
    (hΓ : QuasiCompact (pullback.lift uA uB
      (by rw [← Category.assoc, hsq.w, Category.assoc]) : U ⟶ pullback (jA ≫ f') (jB ≫ f'))) :
    QuasiSeparated f' :=
  ⟨property_diagonal_glue f' @QuasiCompact jA jB hcov inferInstance inferInstance
    uA uB hsq hΓ⟩

/-- Separatedness of the two charts and closedness of their common graph
give separatedness of the actual glued scheme. -/
theorem separated_glue {P Q U : Scheme.{u}}
    (jA : P ⟶ Y') (jB : Q ⟶ Y') [IsOpenImmersion jA] [IsOpenImmersion jB]
    (hcov : Set.range jA.base ∪ Set.range jB.base = Set.univ)
    [IsSeparated (jA ≫ f')] [IsSeparated (jB ≫ f')]
    (uA : U ⟶ P) (uB : U ⟶ Q) (hsq : IsPullback uA uB jA jB)
    (hΓ : IsClosedImmersion (pullback.lift uA uB
      (by rw [← Category.assoc, hsq.w, Category.assoc]) : U ⟶ pullback (jA ≫ f') (jB ≫ f'))) :
    IsSeparated f' :=
  ⟨property_diagonal_glue f' @IsClosedImmersion jA jB hcov inferInstance inferInstance
    uA uB hsq hΓ⟩

end QSGlue

section props2
variable [QuasiCompact u₀] [QuasiSeparated u₀] [LocallyOfFinitePresentation u₀]
  [QuasiCompact v₀] [QuasiSeparated v₀] [LocallyOfFinitePresentation v₀] [QuasiCompact (ia ≫ u₀)]

omit [QuasiCompact u₀] [LocallyOfFinitePresentation u₀]
  [QuasiCompact v₀] [LocallyOfFinitePresentation v₀] in
theorem qs : QuasiSeparated (f₀ u₀ v₀ ia ib hab) := by
  let p := iU ia ib ≫ f₀ u₀ v₀ ia ib hab
  let q := iV ia ib ≫ f₀ u₀ v₀ ia ib hab
  have hp : QuasiSeparated p := by
    unfold p
    rw [iU_f₀]
    infer_instance
  have hq : QuasiSeparated q := by
    unfold q
    rw [iV_f₀]
    infer_instance
  apply QSGlue.quasiSeparated_glue (f₀ u₀ v₀ ia ib hab) (iU ia ib) (iV ia ib)
    (range_union ia ib) ia ib (isPullback_charts ia ib)
  let d : W₀ ⟶ pullback p q := pullback.lift ia ib
    (by unfold p q; rw [iU_f₀, iV_f₀, hab])
  have hd : d ≫ pullback.fst p q ≫ p = ia ≫ u₀ := by
    rw [← Category.assoc, show d ≫ pullback.fst p q = ia from pullback.lift_fst _ _ _]
    exact congrArg (ia ≫ ·) (iU_f₀ u₀ v₀ ia ib hab)
  have : QuasiCompact (d ≫ pullback.fst p q ≫ p) := hd.symm ▸ ‹QuasiCompact (ia ≫ u₀)›
  exact QuasiCompact.of_comp d (pullback.fst p q ≫ p)

end props2

section compare
variable {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of A))
  {U V W : Scheme.{u}} (jU : U ⟶ X) (jV : V ⟶ X) [IsOpenImmersion jU] [IsOpenImmersion jV]
  (hcov : Set.range jU.base ∪ Set.range jV.base = Set.univ)
  (kU : W ⟶ U) (kV : W ⟶ V) (hW : IsPullback kU kV jU jV)
  (πU : U ⟶ U₀) (πV : V ⟶ V₀) (πW : W ⟶ W₀) (hWU : IsPullback kU πW πU ia) (hWV : IsPullback kV πW
    πV ib)

include hWU hWV in
theorem kU_kV_compat : kU ≫ πU ≫ iU ia ib = kV ≫ πV ≫ iV ia ib := by
  rw [reassoc_of% hWU.w, reassoc_of% hWV.w, ia_iU_eq_ib_iV]

/-- Comparison induced by the pushout description of the original scheme. -/
noncomputable def π : X ⟶ X₀ ia ib :=
  (isPushout_of_covering_open_pair jU jV hcov kU kV hW).desc
    (πU ≫ iU ia ib) (πV ≫ iV ia ib) (kU_kV_compat ia ib kU kV πU πV πW hWU hWV)

@[reassoc] theorem jU_π : jU ≫ π ia ib jU jV hcov kU kV hW πU πV πW hWU hWV = πU ≫ iU ia ib :=
  (isPushout_of_covering_open_pair jU jV hcov kU kV hW).inl_desc _ _ _

@[reassoc] theorem jV_π : jV ≫ π ia ib jU jV hcov kU kV hW πU πV πW hWU hWV = πV ≫ iV ia ib :=
  (isPushout_of_covering_open_pair jU jV hcov kU kV hW).inr_desc _ _ _

variable (hU : IsPullback πU (jU ≫ g) u₀ (Spec.map (CommRingCat.ofHom (algebraMap R A))))
  (hV : IsPullback πV (jV ≫ g) v₀ (Spec.map (CommRingCat.ofHom (algebraMap R A))))

local notation "ιR" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "PI" => π ia ib jU jV hcov kU kV hW πU πV πW hWU hWV

theorem π_f₀_of_comp (g₀ : X ⟶ Spec (CommRingCat.of R))
    (hU₀ : πU ≫ u₀ = jU ≫ g₀) (hV₀ : πV ≫ v₀ = jV ≫ g₀) :
    PI ≫ f₀ u₀ v₀ ia ib hab = g₀ := by
  apply (isPushout_of_covering_open_pair jU jV hcov kU kV hW).hom_ext
  · rw [jU_π_assoc, iU_f₀, hU₀]
  · rw [jV_π_assoc, iV_f₀, hV₀]

include hU hV in
theorem π_f₀ : PI ≫ f₀ u₀ v₀ ia ib hab = g ≫ ιR := by
  apply π_f₀_of_comp u₀ v₀ ia ib hab jU jV hcov kU kV hW πU πV πW hWU hWV
  · exact hU.w.trans (Category.assoc _ _ _)
  · exact hV.w.trans (Category.assoc _ _ _)

theorem preimage_π_iU : PI ⁻¹ᵁ (iU ia ib).opensRange = jU.opensRange := by
  apply TopologicalSpace.Opens.ext
  exact range_of_two_open_gluing _ _ _ _ (isPullback_charts ia ib) πU πV kU kV πW hWV
    jU jV PI hW.w
    (jU_π ia ib jU jV hcov kU kV hW πU πV πW hWU hWV)
    (jV_π ia ib jU jV hcov kU kV hW πU πV πW hWU hWV) (Set.eq_univ_iff_forall.mp hcov)

theorem preimage_π_iV : PI ⁻¹ᵁ (iV ia ib).opensRange = jV.opensRange := by
  apply TopologicalSpace.Opens.ext
  exact range_of_two_open_gluing _ _ _ _ (isPullback_charts ia ib).flip πV πU kV kU πW hWU
    jV jU PI hW.w.symm
    (jV_π ia ib jU jV hcov kU kV hW πU πV πW hWU hWV)
    (jU_π ia ib jU jV hcov kU kV hW πU πV πW hWU hWV) (fun z => Or.symm
      (Set.eq_univ_iff_forall.mp hcov z))

theorem sqU : IsPullback πU jU (iU ia ib) PI :=
  IsOpenImmersion.isPullback _ _ _ _
    (jU_π ia ib jU jV hcov kU kV hW πU πV πW hWU hWV)
    (preimage_π_iU ia ib jU jV hcov kU kV hW πU πV πW hWU hWV)

theorem sqV : IsPullback πV jV (iV ia ib) PI :=
  IsOpenImmersion.isPullback _ _ _ _
    (jV_π ia ib jU jV hcov kU kV hW πU πV πW hWU hWV)
    (preimage_π_iV ia ib jU jV hcov kU kV hW πU πV πW hWU hWV)

end compare

/-- Replace a chart by the chosen pullback representing it. -/
theorem chart_square {X Y U V S T : Scheme.{u}} {j : U ⟶ X} {q : U ⟶ V}
    {i : V ⟶ Y} {p : X ⟶ Y} {g : X ⟶ S} {s : S ⟶ T} {u : V ⟶ T} {h : Y ⟶ T}
    (e : i ≫ h = u) (sq : IsPullback q j i p) (base : IsPullback q (j ≫ g) u s) :
    IsPullback (pullback.snd p i) (pullback.fst p i ≫ g) (i ≫ h) s := by
  rw [e]
  refine base.of_iso sq.flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id, sq.flip.isoPullback_hom_snd]
  · rw [Iso.refl_hom, Category.comp_id, ← Category.assoc, sq.flip.isoPullback_hom_fst]
  · erw [Iso.refl_hom, Category.comp_id]
  · erw [Iso.refl_hom, Category.comp_id]

end TwoOpenGlue

open TwoOpenGlue in
theorem _root_.AlgebraicGeometry.exists_isPullback_glue_of_isPullback_of_isOpenImmersion
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {U₀ V₀ W₀ : Scheme.{u}} (u₀ : U₀ ⟶ Spec (CommRingCat.of R)) (v₀ : V₀ ⟶ Spec (CommRingCat.of R))
    (a : W₀ ⟶ U₀) (b : W₀ ⟶ V₀) [IsOpenImmersion a] [IsOpenImmersion b] (hab : a ≫ u₀ = b ≫ v₀)
    [QuasiCompact u₀] [QuasiSeparated u₀] [LocallyOfFinitePresentation u₀]
    [QuasiCompact v₀] [QuasiSeparated v₀] [LocallyOfFinitePresentation v₀] [QuasiCompact (a ≫ u₀)]
    {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of A))
    {U V W : Scheme.{u}} (jU : U ⟶ X) (jV : V ⟶ X) [IsOpenImmersion jU] [IsOpenImmersion jV]
    (hcov : Set.range jU.base ∪ Set.range jV.base = Set.univ)
    (kU : W ⟶ U) (kV : W ⟶ V) (hW : IsPullback kU kV jU jV)
    (πU : U ⟶ U₀) (hU : IsPullback πU (jU ≫ g) u₀ (Spec.map (CommRingCat.ofHom (algebraMap R A))))
    (πV : V ⟶ V₀) (hV : IsPullback πV (jV ≫ g) v₀ (Spec.map (CommRingCat.ofHom (algebraMap R A))))
    (πW : W ⟶ W₀) (hWU : IsPullback kU πW πU a) (hWV : IsPullback kV πW πV b) :
    ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of R)) (π : X ⟶ X₀) (iU : U₀ ⟶ X₀) (iV : V₀ ⟶
      X₀),
      IsOpenImmersion iU ∧ IsOpenImmersion iV ∧ iU ≫ f₀ = u₀ ∧ iV ≫ f₀ = v₀ ∧ a ≫ iU = b ≫ iV ∧
      Set.range iU.base ∪ Set.range iV.base = Set.univ ∧ IsPullback a b iU iV ∧
      πU ≫ iU = jU ≫ π ∧ πV ≫ iV = jV ≫ π ∧
      QuasiCompact f₀ ∧ QuasiSeparated f₀ ∧ LocallyOfFinitePresentation f₀ ∧
      IsPullback π g f₀ (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
  let p := π a b jU jV hcov kU kV hW πU πV πW hWU hWV
  have l : jU ≫ p = πU ≫ iU a b := jU_π a b jU jV hcov kU kV hW πU πV πW hWU hWV
  have r : jV ≫ p = πV ≫ iV a b := jV_π a b jU jV hcov kU kV hW πU πV πW hWU hWV
  have globalSquare : IsPullback p g (f₀ u₀ v₀ a b hab)
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
    apply Scheme.isPullback_of_openCover _ _ _ _ (coverX₀ a b)
    intro t
    cases t
    · exact chart_square (iV_f₀ u₀ v₀ a b hab)
        (sqV a b jU jV hcov kU kV hW πU πV πW hWU hWV) hV
    · exact chart_square (iU_f₀ u₀ v₀ a b hab)
        (sqU a b jU jV hcov kU kV hW πU πV πW hWU hWV) hU
  exact ⟨X₀ a b, f₀ u₀ v₀ a b hab, p, iU a b, iV a b, inferInstance, inferInstance,
    iU_f₀ u₀ v₀ a b hab,
    iV_f₀ u₀ v₀ a b hab, pushout.condition, range_union a b, isPullback_charts a b,
    l.symm, r.symm, qc u₀ v₀ a b hab, qs u₀ v₀ a b hab, lfp u₀ v₀ a b hab, globalSquare⟩

end AlgebraicCurves.Geometry.Schemes.Proofs.exists_isPullback_glue_of_isPullback_of_isOpenImmersion
end ProofImplementation
