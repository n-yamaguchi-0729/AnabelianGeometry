/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.Pullback
public import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible
public import Nyll.SchemeTheory.Modules.Norm.NormModule
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Norm.PullbackNormIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Norm.NormUnitIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Norm.InvertibleNorm
public import Nyll.SchemeTheory.CategoryTheory.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Nyll.SchemeTheory.Modules.Invertible.Field

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup

/-! # Specializing finite flat norms in Picard families -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra
open AlgebraicGeometry AlgebraicGeometry.RelPicard

namespace AlgebraicGeometry.RelPicard.NormChange

noncomputable section

section

variable {X X' S T : Scheme.{u}} (f : X ⟶ S) (f' : X' ⟶ S) (t : T ⟶ S)
  (π : X' ⟶ X) (hπ : π ≫ f = f')

/-- Keep the canonical product map, also used by curveChange over an affine base. -/
abbrev mapT : pullback f' t ⟶ pullback f t :=
  pullback.map f' t f t π (𝟙 T) (𝟙 S) ((Category.comp_id _).trans hπ.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem mapT_snd : mapT f f' t π hπ ≫ pullback.snd f t = pullback.snd f' t :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

theorem cartesian :
    IsPullback (pullback.fst f' t) (mapT f f' t π hπ) π (pullback.fst f t) :=
  IsPullback.fst_pullbackMap_of_comp_eq f f' t π hπ

theorem stable (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] (h : P π) :
    P (mapT f f' t π hπ) :=
  MorphismProperty.of_isPullback (P := P) (cartesian f f' t π hπ) h

theorem isFinite_mapT [IsFinite π] : IsFinite (mapT f f' t π hπ) :=
  stable f f' t π hπ @IsFinite inferInstance

theorem flat_mapT [Flat π] : Flat (mapT f f' t π hπ) :=
  stable f f' t π hπ @Flat inferInstance

theorem locallyOfFinitePresentation_mapT [LocallyOfFinitePresentation π] :
    LocallyOfFinitePresentation (mapT f f' t π hπ) :=
  stable f f' t π hπ @LocallyOfFinitePresentation inferInstance

theorem finrank_mapT [Flat π] [IsFinite π] {d : ℕ} (hd : ∀ x : X, π.finrank x = d)
    (y : ↑(pullback f t)) : (mapT f f' t π hπ).finrank y = d := by
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ (cartesian f f' t π hπ), hd]

end

theorem isPullback_baseChange_mapT {X X' S T' T'' : Scheme.{u}} (f : X ⟶ S) (f' : X' ⟶ S)
    (t' : T' ⟶ S) (t'' : T'' ⟶ S)
    (ψ : T'' ⟶ T') (hψ : ψ ≫ t' = t'') (π : X' ⟶ X) (hπ : π ≫ f = f') :
    IsPullback
      (pullback.map f' t'' f' t' (𝟙 X') ψ (𝟙 S)
        (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hψ]))
      (mapT f f' t'' π hπ) (mapT f f' t' π hπ)
      (pullback.map f t'' f t' (𝟙 X) ψ (𝟙 S)
        (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hψ])) := by
  refine IsPullback.of_right ?_ ?_ (cartesian f f' t' π hπ)
  · simpa only [pullback.map, pullback.lift_fst, Category.comp_id] using cartesian f f' t'' π hπ
  · unfold mapT
    rw [pullback.map_comp, pullback.map_comp]
    apply pullback.hom_ext <;>
      simp only [pullback.map, pullback.lift_fst, pullback.lift_snd, Category.id_comp,
        Category.comp_id]

/-- Data required for the determinant construction, transported together. -/
structure Degree {X Y : Scheme.{u}} (π : X ⟶ Y) (d : ℕ) : Prop where
  /-- The morphism is finite. -/
  finite : IsFinite π
  /-- The morphism is flat. -/
  flat : Flat π
  /-- The morphism is locally of finite presentation. -/
  fp : LocallyOfFinitePresentation π
  /-- Each fibre has rank d. -/
  rank : ∀ y : Y, π.finrank y = d

variable {X Y X' Y' : Scheme.{u}} {π : X ⟶ Y} {π' : X' ⟶ Y'} {d : ℕ}
  {i : X' ⟶ X} {j : Y' ⟶ Y}

theorem Degree.change (D : Degree π d) (sq : IsPullback i π' π j) : Degree π' d := by
  obtain ⟨fin, fl, fp, rank⟩ := D
  exact ⟨MorphismProperty.of_isPullback (P := @IsFinite) sq fin,
    MorphismProperty.of_isPullback (P := @Flat) sq fl,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) sq fp,
    fun y => (Scheme.Hom.finrank_of_isPullback _ _ _ _ sq y).trans (rank _)⟩

/-- Specializing a norm and then identifying the source line is functorial. -/
theorem Degree.specialize (D : Degree π d) (sq : IsPullback i π' π j)
    {L : X.Modules} (hL : Scheme.Modules.IsInvertible L) {N : X'.Modules}
    (e : (Scheme.Modules.pullback i).obj L ≅ N) :
    Nonempty ((Scheme.Modules.pullback j).obj (Scheme.Modules.normModule π d L) ≅
      Scheme.Modules.normModule π' d N) := by
  obtain ⟨fin, fl, fp, rank⟩ := D
  obtain ⟨q⟩ := Scheme.Modules.nonempty_pullback_normModule_iso π d rank j π' i sq hL
  exact ⟨q ≪≫ (Scheme.Modules.normModuleFunctor π' d).mapIso e⟩

theorem Degree.unit (D : Degree π d) :
    Nonempty (Scheme.Modules.normModule π d (𝟙_ X.Modules) ≅ 𝟙_ Y.Modules) := by
  obtain ⟨fin, fl, fp, rank⟩ := D
  exact Scheme.Modules.nonempty_normModule_unit_iso π d rank

theorem Degree.line (D : Degree π d) {L : X.Modules} (hL : Scheme.Modules.IsInvertible L) :
    Scheme.Modules.IsInvertible (Scheme.Modules.normModule π d L) := by
  obtain ⟨fin, fl, fp, rank⟩ := D
  exact Scheme.Modules.IsInvertible.normModule π d rank hL

theorem Degree.norm (D : Degree π d) {k : Type u} [Field k]
    {a : Y ⟶ Spec (.of k)} {a' : X ⟶ Spec (.of k)} (over : π ≫ a = a')
    {L : X.Modules} (inv : Scheme.Modules.IsInvertible L) (h : IsAlgEquivZero a' L) :
    IsAlgEquivZero a (Scheme.Modules.normModule π d L) := by
  obtain ⟨T, t, ft, gi, M, m, x, y, ⟨ex⟩, ⟨ey⟩⟩ := h
  have family := D.change (cartesian a a' t π over)
  have fibre := cartesian a a' (𝟙 _) π over
  have atPoint (z : SchemeHomOver (𝟙 _) t) :
      IsPullback (baseChangeSnd a' z) (curveChange π over (𝟙 _))
        (curveChange π over t) (baseChangeSnd a z) :=
    isPullback_baseChange_mapT a a' t (𝟙 _) z.val z.property π over
  obtain ⟨origin⟩ := family.specialize (atPoint x) m ex
  obtain ⟨target⟩ := family.specialize (atPoint y) m ey
  obtain ⟨trivial⟩ := (D.change fibre).unit
  obtain ⟨comparison⟩ := D.specialize fibre inv (Iso.refl _)
  exact ⟨T, t, ft, gi, _, family.line m, x, y, ⟨origin ≪≫ trivial⟩,
    ⟨target ≪≫ comparison.symm⟩⟩

/-- The pullback of a base line to a field-valued fibre is trivial. -/
theorem fibreLine {k : Type u} [Field k] (g : X ⟶ Y) (s : Spec (.of k) ⟶ Y)
    {P : Y.Modules} (hP : Scheme.Modules.IsInvertible P) :
    Nonempty ((Scheme.Modules.pullback (pullback.fst g s)).obj
      ((Scheme.Modules.pullback g).obj P) ≅ 𝟙_ (pullback g s).Modules) := by
  obtain ⟨e⟩ := Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field k _ (hP.pullback s)
  exact ⟨Stacks.Cech.pullbackSquareIso s g _ _ pullback.condition P ≪≫
    (Scheme.Modules.pullback _).mapIso e ≪≫ Scheme.Modules.pullbackTensorUnitObjIso _⟩

theorem nonempty_pullback_fst_ofInvertible_iso {R : Type u} [CommRing R] {C : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)} {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (L : (pullback c t).Modules)
    (hL : Scheme.Modules.IsInvertible L) {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ T) :
    Nonempty ((Scheme.Modules.pullback (pullback.fst (pullback.snd c t) s)).obj
        (RigidifiedLineBundle.ofInvertible (ε := ε) L hL).L ≅
      (Scheme.Modules.pullback (pullback.fst (pullback.snd c t) s)).obj L) := by
  obtain ⟨q⟩ := fibreLine (pullback.snd c t) s (P := rigCorrection ε t L)
    ((hL.pullback _).dual).1
  rw [RigidifiedLineBundle.ofInvertible_L_eq_tensor]
  exact ⟨Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫ (Iso.refl _ ⊗ᵢ q) ≪≫ ρ_ _⟩

end

end AlgebraicGeometry.RelPicard.NormChange

namespace JacobianVarieties.Picard.Proofs.NormFibrewiseZero.AlgebraicGeometry.RelPicard.CutAux

export _root_.AlgebraicGeometry.RelPicard.NormChange
  (mapT mapT_snd isFinite_mapT flat_mapT locallyOfFinitePresentation_mapT finrank_mapT
   isPullback_baseChange_mapT nonempty_pullback_fst_ofInvertible_iso)

end JacobianVarieties.Picard.Proofs.NormFibrewiseZero.AlgebraicGeometry.RelPicard.CutAux

namespace AlgebraicGeometry.RelPicard

open NormChange

theorem FibrewiseAlgEquivZero.ofInvertible_normModule_curveChange
    {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    (π : C' ⟶ C) (hπ : π ≫ c = c') [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (d : ℕ) (hd : ∀ y : C, π.finrank y = d)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (L' : (Limits.pullback c' t).Modules)
    (hL' : Scheme.Modules.IsInvertible L')
    (hfae : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T),
      IsAlgEquivZero (fibreAt c' t s)
        ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c' t) s)).obj L'))
    (hinv : Scheme.Modules.IsInvertible (Scheme.Modules.normModule (curveChange π hπ t) d L')) :
    FibrewiseAlgEquivZero (RigidifiedLineBundle.ofInvertible (ε := ε) _ hinv) := by
  intro k _ _ s
  have D : Degree π d := ⟨inferInstance, inferInstance, inferInstance, hd⟩
  have family : Degree (curveChange π hπ t) d := D.change (cartesian c c' t π hπ)
  have sq := cartesian _ _ s _ (curveChange_snd π hπ t)
  have fibre := (family.change sq).norm (mapT_snd _ _ s _ (curveChange_snd π hπ t))
    (hL'.pullback _) (hfae k s)
  obtain ⟨e⟩ := family.specialize sq hL' (Iso.refl _)
  obtain ⟨q⟩ := nonempty_pullback_fst_ofInvertible_iso (ε := ε) _ hinv s
  exact fibre.of_iso (q ≪≫ e).symm

end AlgebraicGeometry.RelPicard
