/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.SchemeTheory.CategoryTheory.OverTotalPresheaf
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.Schemes.Limits.AffineLimit
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Descent.FGSubalgebra
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceIffEulerCharSectionsOfEq
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineCoverFibreLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineCoverFibreFinrankH0EqFinrankH1Eq
public import Nyll.AlgebraicCurves.Geometry.Picard.LFPFgIsoPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.IsOpenSetOfAlgebraicEquivalenceFibre
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Opposites
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! Spreading out points of Picard zero. -/

public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite NeronModelInfra AlgebraicGeometry.AffineLimit

namespace AlgebraicGeometry.RelPicard

section

variable {R : Type u} [CommRing R] {C T : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {t : T ⟶ Spec (.of R)}

theorem finiteStageSpec (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr ‹Algebra.FiniteType R A›)

theorem fibreZeroTransport {D : Scheme.{u}} {d : D ⟶ Spec (.of R)}
    (L : RigidifiedLineBundle c ε t) (ψ : SchemeHomOver d t)
    {k : Type u} [Field k] (s : Spec (.of k) ⟶ D) :
    IsAlgEquivZero (fibreAt c t (s ≫ ψ.val)) (fibreModule c t (s ≫ ψ.val) L.L) ↔
      IsAlgEquivZero (fibreAt c d s) (fibreModule c d s (L.pullbackAlong ψ).L) := by
  have sq := (IsPullback.of_hasPullback (pullback.snd c d) s).paste_horiz
    (isPullback_baseChangeSnd c ψ)
  let F := pullback.fst (pullback.snd c d) s
  let G := pullback.fst (pullback.snd c t) (s ≫ ψ.val)
  constructor
  · intro h
    exact IsAlgEquivZero.of_iso
      ((Stacks.Modules.pullbackSquareIso (baseChangeSnd c ψ) sq.isoPullback.hom G F
        sq.isoPullback_hom_fst.symm).app L.L) (h.pullback _ sq.isoPullback_hom_snd)
  · intro h
    let i := sq.isoPullback.inv
    refine IsAlgEquivZero.of_iso ?_ (h.pullback i sq.isoPullback_inv_snd)
    have eq : (i ≫ F) ≫ baseChangeSnd c ψ = G :=
      (Category.assoc _ _ _).trans sq.isoPullback_inv_fst
    exact (Scheme.Modules.pullbackComp i F).app _ ≪≫
      (Scheme.Modules.pullbackComp (i ≫ F) (baseChangeSnd c ψ)).app L.L ≪≫
      (Scheme.Modules.pullbackCongr eq).app L.L

/-- The two integers depend only on the base point, even when the test fields differ. -/
theorem fibreZeroValues (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (t : T ⟶ Spec (.of R)) [IsLocallyNoetherian T]
    (V : C.TwoAffineOpenCover) {M : (pullback c t).Modules}
    (line : Scheme.Modules.IsInvertible M) (x : T) :
    ∃ a b : ℤ, ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ T),
      Set.range s ⊆ {x} → (IsAlgEquivZero (fibreAt c t s) (fibreModule c t s M) ↔ a = b) := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  obtain ⟨_, a, _, xu, u⟩ := localFibreEuler c t V line x
  obtain ⟨_, b, _, xv, v⟩ := localFibreEuler c t V (Scheme.Modules.IsInvertible.unit _) x
  refine ⟨a, b, ?_⟩
  intro k _ _ s h
  have hs : s (IsLocalRing.closedPoint k) = x := h ⟨_, rfl⟩
  obtain ⟨⟨W⟩, hu⟩ := u k s (by rw [hs]; exact xu)
  have hv := (v k s (by rw [hs]; exact xv)).2 W
  erw [fibreEulerCriterion c t line s W, hu W, hv]

end

theorem isLFPSurj_zero_of_affine_tests
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    (𝒱 : C.TwoAffineOpenCover)
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hopen : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
      (L : RigidifiedLineBundle c ε t),
      IsOpen {x : T | ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T),
        Set.range ⇑s ⊆ {x} → IsAlgEquivZero (fibreAt c t s) (fibreModule c t s L.L)})
    (hpt : ∀ (A₀ : Type u) [CommRing A₀] [Algebra R A₀] [Algebra.FiniteType R A₀]
    (L : RigidifiedLineBundle c ε (Spec.map (CommRingCat.ofHom (algebraMap R A₀))))
    (P : Spec (CommRingCat.of A₀))
    {k₁ : Type u} [Field k₁] [IsAlgClosed k₁]
    (s₁ : Spec (CommRingCat.of k₁) ⟶ Spec (CommRingCat.of A₀))
    (_hs₁ : Set.range ⇑s₁ ⊆ {P})
    (_h₁ : IsAlgEquivZero (fibreAt c _ s₁)
        (fibreModule c (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) s₁ L.L))
    {k₂ : Type u} [Field k₂] [IsAlgClosed k₂]
    (s₂ : Spec (CommRingCat.of k₂) ⟶ Spec (CommRingCat.of A₀))
    (_hs₂ : Set.range ⇑s₂ ⊆ {P}),
    IsAlgEquivZero (fibreAt c _ s₂)
      (fibreModule c (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) s₂ L.L)) :
    IsLFPSurj (relSubPicPresheaf c ε (algEquivZeroCut c ε)) := by
  intro A _ _ x
  obtain ⟨M, rep⟩ := Quotient.exists_rep x.val
  obtain ⟨B, fg, L, comparison⟩ := LFP.exists_fg_nonempty_iso_pullbackAlong R 𝒱 c ε A M
  have lift : (relPicardPresheaf c ε).map (specOverOfSubalgebra R B).op
      (Quotient.mk _ L) = x.val := by
    refine Eq.trans ?_ rep
    exact Quotient.sound comparison
  have : Algebra.FiniteType R ↥B := (Subalgebra.fg_iff_finiteType B).mp fg
  let t := Spec.map (CommRingCat.ofHom (algebraMap R ↥B))
  have : LocallyOfFiniteType t := finiteStageSpec R ↥B
  let W : (Spec (.of ↥B)).Opens := ⟨_, hopen t L⟩
  have test {D : Scheme.{u}} {d : D ⟶ Spec (.of R)} (ψ : SchemeHomOver d t) :
      FibrewiseAlgEquivZero (L.pullbackAlong ψ) ↔ ψ.val ⁻¹ᵁ W = ⊤ := by
    constructor
    · intro good
      refine top_le_iff.mp fun z _ => ?_
      let K := AlgebraicClosure (D.residueField z)
      let s := Scheme.TwoAffineOpenCover.specMap (D.residueField z) K ≫ D.fromSpecResidueField z
      have image : Set.range (s ≫ ψ.val) ⊆ {ψ.val z} := by
        rintro _ ⟨p, rfl⟩
        have hz : s p = z :=
          (Scheme.Hom.comp_apply _ _ p).trans (Scheme.fromSpecResidueField_apply z _)
        exact congrArg ψ.val hz
      intro k _ _ q hq
      exact hpt ↥B L (ψ.val z) (s ≫ ψ.val) image ((fibreZeroTransport L ψ s).mpr (good K s)) q hq
    · intro full k _ _ q
      have mem : ψ.val (q (IsLocalRing.closedPoint k)) ∈ W := by
        change q (IsLocalRing.closedPoint k) ∈ ψ.val ⁻¹ᵁ W
        rw [full]
        trivial
      apply (fibreZeroTransport L ψ q).mp
      apply mem k (q ≫ ψ.val)
      rintro _ ⟨p, rfl⟩
      rw [Subsingleton.elim p (IsLocalRing.closedPoint k)]
      rfl
  have full : (specOverOfSubalgebra R B).left ⁻¹ᵁ W = ⊤ := by
    apply (test (d := (specOver R A).hom) ⟨(specOverOfSubalgebra R B).left,
      Over.w (specOverOfSubalgebra R B)⟩).mp
    have valid := x.property
    rw [← lift] at valid
    exact valid
  obtain ⟨lim⟩ := FGSubalgebra.nonempty_isLimit_specCone R A
  obtain ⟨j, f, hj⟩ := AlgebraicGeometry.exists_map_eq_top (FGSubalgebra.specDiagram R A)
    (FGSubalgebra.specCone R A) lim (i := op ⟨B, fg⟩) W full
  let E := j.unop.val
  let g := specOverOfLE R B E f.unop.le
  let P := relPicardPresheaf c ε
  refine ⟨E, j.unop.property, ⟨P.map g.op (Quotient.mk _ L), ?_⟩, Subtype.ext ?_⟩
  · exact (test (d := (specOver R ↥E).hom) ⟨g.left, Over.w g⟩).mpr hj
  · have comp : specOverOfSubalgebra R E ≫ g = specOverOfSubalgebra R B := by
      ext : 1
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      rfl
    change P.map (specOverOfSubalgebra R E).op (P.map g.op (Quotient.mk _ L)) = x.val
    erw [← CategoryTheory.Functor.map_comp_apply P, ← op_comp, comp]
    exact lift

theorem isLFPSurj_relSubPicPresheaf_algEquivZeroCut
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m) :
    IsLFPSurj (relSubPicPresheaf c ε (algEquivZeroCut c ε)) := by
  let V := (h𝔉 0).choose.twoAffineOpenCover
  apply isLFPSurj_zero_of_affine_tests R c V ε
  · intro T t _ L
    exact isOpen_setOf_isAlgEquivZero_fibre R c ε h𝔉 t L
  · intro A _ _ _ L P k _ _ s hs good l _ _ z hz
    let t := Spec.map (CommRingCat.ofHom (algebraMap R A))
    have : LocallyOfFiniteType t := finiteStageSpec R A
    have : IsLocallyNoetherian (Spec (.of A)) := LocallyOfFiniteType.isLocallyNoetherian t
    obtain ⟨_, _, cmp⟩ := fibreZeroValues c t V L.isInvertible P
    exact (cmp l z hz).mpr ((cmp k s hs).mp good)

end AlgebraicGeometry.RelPicard
