/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Data.Finset.Basic
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.Tactic.CategoryTheory.Reassoc

public import Mathlib.CategoryTheory.Limits.Opposites
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! # Inverse systems indexed by coefficient subalgebras

A single cocone in commutative rings supplies the absolute diagram and
all its maps. Regard its spectrum as a cone over the base spectrum,
then apply the functor taking a fiber product with a fixed scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.SubalgebraStages

universe u

variable {A₀ A : Type u} [CommRing A₀] [CommRing A] [Algebra A₀ A]

/-- Adjoin a fixed set and an increasing family of extra generators. -/
noncomputable def finsetStages (s : Finset A) : Finset A →o Subalgebra A₀ A where
  toFun t := Algebra.adjoin A₀ ((s : Set A) ∪ (t : Set A))
  monotone' := fun _ _ h =>
    Algebra.adjoin_mono (Set.union_subset_union (Set.Subset.refl _) (Finset.coe_subset.mpr h))

theorem fg_finsetStages (s t : Finset A) : (finsetStages (A₀ := A₀) s t).FG :=
  Subalgebra.fg_def.mpr ⟨_, s.finite_toSet.union t.finite_toSet, rfl⟩

theorem subset_finsetStages (s t : Finset A) : (↑s : Set A) ⊆ finsetStages (A₀ := A₀) s t :=
  Set.Subset.trans Set.subset_union_left Algebra.subset_adjoin

theorem mem_some_finsetStages (s : Finset A) (x : A) :
    ∃ t, x ∈ finsetStages (A₀ := A₀) s t :=
  ⟨{x}, Algebra.subset_adjoin (Or.inr (Finset.mem_singleton_self x))⟩

/-- Forget the subalgebra structure while retaining every inclusion. -/
@[reducible] noncomputable def underlyingRings
  (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] :
    Subalgebra R B ⥤ CommRingCat.{u} where
  obj T := CommRingCat.of T
  map h := CommRingCat.ofHom (Subalgebra.inclusion h.le).toRingHom
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

/-- The inclusions of all coefficient rings form a cocone. -/
@[reducible] noncomputable def inclusions (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] :
    Cocone (underlyingRings R B) where
  pt := CommRingCat.of B
  ι := { app := fun T => CommRingCat.ofHom T.val.toRingHom
         naturality := fun _ _ _ => by ext x; rfl }

variable {ι : Type u} [Preorder ι] (S : ι →o Subalgebra A₀ A)

/-- Restrict the rings to the given stages. -/
@[reducible] noncomputable def ringDiagram : ι ⥤ CommRingCat.{u} :=
  S.monotone.functor ⋙ underlyingRings A₀ A

/-- Restrict the inclusion cocone to the same stages. -/
@[reducible] noncomputable def ringCocone : Cocone (ringDiagram S) :=
  Cocone.whisker S.monotone.functor (inclusions A₀ A)

/-- Apply the contravariant spectrum functor to the rings. -/
@[reducible] noncomputable def specDiagram : ιᵒᵖ ⥤ Scheme.{u} :=
  (ringDiagram S).op ⋙ Scheme.Spec

/-- The ambient spectrum maps compatibly to all stages. -/
@[reducible] noncomputable def specCone : Cone (specDiagram S) :=
  Scheme.Spec.mapCone (ringCocone S).op

/-- Structure map for a coefficient subring. -/
noncomputable abbrev specHom (i : ι) : Spec (CommRingCat.of ↥(S i)) ⟶ Spec (CommRingCat.of A₀) :=
  Spec.map (CommRingCat.ofHom (algebraMap A₀ (S i)))

/-- Structure map for the whole ring. -/
noncomputable abbrev specHomTop : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of A₀) :=
  Spec.map (CommRingCat.ofHom (algebraMap A₀ A))

/-- Arrow of the inverse system. -/
noncomputable abbrev specTrans {i j : ι} (h : i ≤ j) : Spec (CommRingCat.of ↥(S j)) ⟶ Spec
  (CommRingCat.of ↥(S i)) :=
  Spec.map ((ringDiagram S).map (homOfLE h))

/-- Projection of the cone of spectra. -/
noncomputable abbrev specLeg (i : ι) : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ↥(S i)) :=
  Spec.map ((ringCocone S).ι.app i)

@[simp] lemma specLeg_specTrans {i j : ι} (h : i ≤ j) : specLeg S j ≫ specTrans S h = specLeg S i :=
  (specCone S).w (homOfLE h).op

lemma specTrans_comp {i j k : ι} (h : i ≤ j) (h' : j ≤ k) :
    specTrans S h' ≫ specTrans S h = specTrans S (h.trans h') :=
  ((specDiagram S).map_comp (homOfLE h').op (homOfLE h).op).symm

@[simp] lemma specTrans_refl (i : ι) : specTrans S (le_refl i) = 𝟙 _ :=
  (specDiagram S).map_id (op i)

@[simp] lemma specTrans_specHom {i j : ι} (h : i ≤ j) : specTrans S h ≫ specHom S i = specHom S j :=
  by
    change Spec.map ((ringDiagram S).map (homOfLE h)) ≫ Spec.map _ = _
    exact (Spec.map_comp _ _).symm

@[simp] lemma specLeg_specHom (i : ι) : specLeg S i ≫ specHom S i =
  specHomTop (A₀ := A₀) (A := A) :=
  by
    change Spec.map ((ringCocone S).ι.app i) ≫ Spec.map _ = _
    exact (Spec.map_comp _ _).symm

@[simp] lemma specDiagram_obj (i : ιᵒᵖ) : (specDiagram S).obj i = Spec (CommRingCat.of ↥(S i.unop))
  := rfl
@[simp] lemma specDiagram_map {i j : ιᵒᵖ} (h : i ⟶ j) : (specDiagram S).map h = specTrans S
  h.unop.le := rfl
@[simp] lemma specCone_pt : (specCone S).pt = Spec (CommRingCat.of A) := rfl
@[simp] lemma specCone_π_app (i : ιᵒᵖ) : (specCone S).π.app i = specLeg S i.unop := rfl

/-- Lift the inverse system to the slice over the base spectrum. -/
@[reducible] noncomputable def relativeStages : ιᵒᵖ ⥤ Over (Spec (CommRingCat.of A₀)) where
  obj i := Over.mk (specHom S i.unop)
  map h := Over.homMk (specTrans S h.unop.le) (specTrans_specHom S h.unop.le)
  map_id i := Over.OverMorphism.ext (specTrans_refl S i.unop)
  map_comp h k := Over.OverMorphism.ext (specTrans_comp S k.unop.le h.unop.le).symm

/-- The algebra map to the ambient ring supplies the vertex in the slice. -/
@[reducible] noncomputable def relativeCone : Cone (relativeStages S) where
  pt := Over.mk (specHomTop (A₀ := A₀) (A := A))
  π :=
    { app := fun i => Over.homMk (specLeg S i.unop) (specLeg_specHom S i.unop)
      naturality := fun i j h => by
        erw [Functor.const_obj_map, Category.id_comp]
        exact Over.OverMorphism.ext (specLeg_specTrans S h.unop.le).symm }

section FiberProduct

variable {B Y : Scheme.{u}} (g : Y ⟶ B)

/-- Use the convention that the fixed scheme occupies the first factor. -/
@[reducible] noncomputable def fiberProduct : Over B ⥤ Scheme.{u} where
  obj T := pullback g T.hom
  map {T U} h := pullback.map g T.hom g U.hom (𝟙 _) h.left (𝟙 _)
    ((Category.comp_id g).trans (Category.id_comp g).symm)
    ((Category.comp_id _).trans (Over.w h).symm)
  map_id T := pullback.map_id
  map_comp h k := by
    apply pullback.hom_ext <;>
      simp only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        Category.comp_id,
        pullback.lift_snd_assoc, Over.comp_left]

lemma fiberProduct_square {T U : Over B} (h : T ⟶ U) :
    IsPullback ((fiberProduct g).map h) (pullback.snd g T.hom)
      (pullback.snd g U.hom) h.left := by
  refine IsPullback.of_right (h₁₂ := pullback.fst g U.hom) (v₁₃ := g) (h₂₂ := U.hom)
    ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback g U.hom)
  have hf : (fiberProduct g).map h ≫ pullback.fst g U.hom = pullback.fst g T.hom :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  rw [hf, Over.w]
  exact IsPullback.of_hasPullback g T.hom

end FiberProduct

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A₀))

/-- Family of schemes obtained by changing coefficients. -/
@[reducible] noncomputable def diagram : ιᵒᵖ ⥤ Scheme.{u} :=
  relativeStages S ⋙ fiberProduct f

/-- Change coefficients on the entire cone at once. -/
@[reducible] noncomputable def cone : Cone (diagram S f) :=
  (fiberProduct f).mapCone (relativeCone S)

/-- Scheme indexed by a stage of the direct system. -/
noncomputable abbrev obj (i : ι) : Scheme.{u} :=
  pullback f (specHom S i)

/-- Change coefficients along a stage inclusion. -/
noncomputable def trans {i j : ι} (h : i ≤ j) : obj S f j ⟶ obj S f i :=
  (diagram S f).map (homOfLE h).op

/-- Specialize from the ambient ring to the selected stage. -/
noncomputable def leg (i : ι) : pullback f (specHomTop (A₀ := A₀) (A := A)) ⟶ obj S f i :=
  (cone S f).π.app (op i)

lemma trans_refl (i : ι) : trans S f (le_refl i) = 𝟙 _ :=
  (diagram S f).map_id (op i)

lemma trans_comp {i j k : ι} (h : i ≤ j) (h' : j ≤ k) :
    trans S f h' ≫ trans S f h = trans S f (h.trans h') :=
  ((diagram S f).map_comp (homOfLE h').op (homOfLE h).op).symm

@[simp, reassoc] lemma leg_trans {i j : ι} (h : i ≤ j) : leg S f j ≫ trans S f h = leg S f i :=
  (cone S f).w (homOfLE h).op

lemma isPullback_trans {i j : ι} (h : i ≤ j) :
    IsPullback (trans S f h) (pullback.snd f (specHom S j)) (pullback.snd f (specHom S i))
      (specTrans S h) :=
  fiberProduct_square f ((relativeStages S).map (homOfLE h).op)

lemma isPullback_leg (i : ι) :
    IsPullback (leg S f i) (pullback.snd f specHomTop)
      (pullback.snd f (specHom S i)) (specLeg S i) :=
  fiberProduct_square f ((relativeCone S).π.app (op i))

@[simp, reassoc] lemma trans_fst {i j : ι} (h : i ≤ j) :
    trans S f h ≫ pullback.fst f (specHom S i) = pullback.fst f (specHom S j) :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

@[simp, reassoc] lemma leg_fst (i : ι) :
    leg S f i ≫ pullback.fst f (specHom S i) = pullback.fst f specHomTop :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

@[simp, reassoc] lemma trans_snd {i j : ι} (h : i ≤ j) :
    trans S f h ≫ pullback.snd f (specHom S i) = pullback.snd f (specHom S j) ≫ specTrans S h :=
  (isPullback_trans S f h).w

@[simp, reassoc] lemma leg_snd (i : ι) :
    leg S f i ≫ pullback.snd f (specHom S i) = pullback.snd f specHomTop ≫ specLeg S i :=
  (isPullback_leg S f i).w

@[simp] lemma diagram_obj (i : ιᵒᵖ) : (diagram S f).obj i = pullback f (specHom S i.unop) :=
  rfl

@[simp] lemma diagram_map {i j : ιᵒᵖ} (h : i ⟶ j) : (diagram S f).map h = trans S f h.unop.le :=
  rfl

@[simp] lemma cone_pt : (cone S f).pt = pullback f (specHomTop (A₀ := A₀) (A := A)) :=
  rfl

@[simp] lemma cone_π_app (i : ιᵒᵖ) : (cone S f).π.app i = leg S f i.unop :=
  rfl

@[reassoc] lemma diagram_map_fst {i j : ιᵒᵖ} (h : i ⟶ j) :
    (diagram S f).map h ≫ pullback.fst f (specHom S j.unop) = pullback.fst f (specHom S i.unop) :=
  trans_fst S f h.unop.le

@[reassoc] lemma diagram_map_snd {i j : ιᵒᵖ} (h : i ⟶ j) :
    (diagram S f).map h ≫ pullback.snd f (specHom S j.unop) = pullback.snd f (specHom S i.unop) ≫
      specTrans S h.unop.le :=
  trans_snd S f h.unop.le

@[reassoc] lemma cone_π_app_fst (i : ιᵒᵖ) :
    (cone S f).π.app i ≫ pullback.fst f (specHom S i.unop) = pullback.fst f specHomTop :=
  leg_fst S f i.unop

@[reassoc] lemma cone_π_app_snd (i : ιᵒᵖ) :
    (cone S f).π.app i ≫ pullback.snd f (specHom S i.unop) = pullback.snd f specHomTop ≫ specLeg S
      i.unop :=
  leg_snd S f i.unop

@[reassoc] lemma specCone_π_app_specHom (i : ιᵒᵖ) :
    (specCone S).π.app i ≫ specHom S i.unop = specHomTop (A₀ := A₀) (A := A) :=
  specLeg_specHom S i.unop

@[reassoc] lemma specDiagram_map_specHom {i j : ιᵒᵖ} (h : i ⟶ j) :
    (specDiagram S).map h ≫ specHom S j.unop = specHom S i.unop :=
  specTrans_specHom S h.unop.le

instance isAffineHom_trans {i j : ι} (h : i ≤ j) : IsAffineHom (trans S f h) :=
  by
    exact MorphismProperty.of_isPullback (P := @IsAffineHom)
      (isPullback_trans S f h).flip (inferInstanceAs (IsAffineHom (specTrans S h)))

instance isAffineHom_leg (i : ι) : IsAffineHom (leg S f i) :=
  by
    exact MorphismProperty.of_isPullback (P := @IsAffineHom)
      (isPullback_leg S f i).flip (inferInstanceAs (IsAffineHom (specLeg S i)))

instance isAffineHom_diagram_map {i j : ιᵒᵖ} (h : i ⟶ j) : IsAffineHom ((diagram S f).map h) :=
  isAffineHom_trans S f h.unop.le

instance quasiCompact_snd [QuasiCompact f] (i : ι) : QuasiCompact (pullback.snd f (specHom S i)) :=
  by
    exact MorphismProperty.of_isPullback (P := @QuasiCompact)
      (IsPullback.of_hasPullback f (specHom S i)) (by assumption)

instance quasiSeparated_snd [QuasiSeparated f] (i : ι) : QuasiSeparated (pullback.snd f (specHom S
  i)) :=
  by
    exact MorphismProperty.of_isPullback (P := @QuasiSeparated)
      (IsPullback.of_hasPullback f (specHom S i)) (by assumption)

instance compactSpace_pullback [QuasiCompact f] (i : ι) : CompactSpace ↥(pullback f
  (specHom S i)) :=
  by
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd f (specHom S i))

instance quasiSeparatedSpace_pullback [QuasiSeparated f] (i : ι) : QuasiSeparatedSpace ↥(pullback f
  (specHom S i)) :=
  quasiSeparatedSpace_of_quasiSeparated (pullback.snd f (specHom S i))

instance compactSpace_obj [QuasiCompact f] (i : ιᵒᵖ) : CompactSpace ↥((diagram S f).obj i) :=
  compactSpace_pullback S f i.unop

instance quasiSeparatedSpace_obj [QuasiSeparated f] (i : ιᵒᵖ) : QuasiSeparatedSpace ↥((diagram S
  f).obj i) :=
  quasiSeparatedSpace_pullback S f i.unop

instance isCofiltered_op [IsDirected ι (· ≤ ·)] [Nonempty ι] : IsCofiltered ιᵒᵖ :=
  inferInstance

end AlgebraicGeometry.SubalgebraStages
