/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.RingTheory.Adjoin.FG
public import Nyll.SchemeTheory.Descent.SubalgebraStagesIsLimitCone

/-! # The directed family of all finite type coefficient rings

Use the same inclusion diagram as for Noetherian image rings. The
singleton stages witness exhaustivity and the join of two stages supplies
an upper bound, also above any prescribed subalgebra.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits Opposite

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]

/-- A coefficient ring together with evidence of finite generation. -/
abbrev FGSubalgebra : Type u := Subtype (fun T : Subalgebra R A => T.FG)

namespace FGSubalgebra

/-- The underlying order map indexing the coefficient diagram. -/
def stages : FGSubalgebra R A →o Subalgebra R A where
  toFun := Subtype.val
  monotone' := fun _ _ h => h

/-- Every coefficient belongs to the stage it generates. -/
theorem exhaustive (a : A) : ∃ i, a ∈ stages R A i := by
  let T := Algebra.adjoin R ({a} : Set A)
  have fg : T.FG := by
    simpa only [Finset.coe_singleton] using Subalgebra.fg_adjoin_finset (R := R) ({a} : Finset A)
  exact ⟨⟨T, fg⟩, Algebra.self_mem_adjoin_singleton R a⟩

instance : Nonempty (FGSubalgebra R A) :=
  ⟨(exhaustive R A 0).choose⟩

instance : IsDirected (FGSubalgebra R A) (· ≤ ·) := by
  constructor
  intro i j
  let T : FGSubalgebra R A := ⟨i.val ⊔ j.val, i.property.sup j.property⟩
  exact ⟨T, show i.val ≤ i.val ⊔ j.val from le_sup_left,
    show j.val ≤ i.val ⊔ j.val from le_sup_right⟩

instance : IsFiltered (FGSubalgebra R A) := inferInstance

instance (A₀ : Subalgebra R A) : IsDirected {A₁ : FGSubalgebra R A // A₀ ≤ A₁.val} (· ≤ ·) := by
  constructor
  intro i j
  obtain ⟨k, hi, hj⟩ := exists_ge_ge i.val j.val
  exact ⟨⟨k, i.property.trans hi⟩, hi, hj⟩

lemma nonempty_subtype_le (A₀ : Subalgebra R A) (h : A₀.FG) :
    Nonempty {A₁ : FGSubalgebra R A // A₀ ≤ A₁.val} :=
  Nonempty.intro ⟨⟨A₀, h⟩, le_rfl⟩

instance (A₀ : FGSubalgebra R A) : Nonempty {A₁ : FGSubalgebra R A // A₀.val ≤ A₁.val} :=
  nonempty_subtype_le R A A₀.val A₀.property

instance : IsCofiltered (FGSubalgebra R A)ᵒᵖ := inferInstance

/-- Inclusions of the underlying finite type rings. -/
noncomputable def diagram : FGSubalgebra R A ⥤ CommRingCat.{u} :=
  SubalgebraStages.ringDiagram (stages R A)

/-- All inclusions have the same target. -/
noncomputable def cocone : Cocone (diagram R A) :=
  SubalgebraStages.ringCocone (stages R A)

lemma diagram_obj (A₀ : FGSubalgebra R A) : (diagram R A).obj A₀ = CommRingCat.of A₀.val := rfl

lemma diagram_map {A₀ A₁ : FGSubalgebra R A} (h : A₀ ⟶ A₁) :
    (diagram R A).map h =
      CommRingCat.ofHom (Subalgebra.inclusion (R := R) (show A₀.val ≤ A₁.val from h.le)).toRingHom
        := rfl

@[simp] lemma cocone_ι_app_apply (A₀ : FGSubalgebra R A) (x : A₀.val) :
    (cocone R A).ι.app A₀ x = (x : A) := rfl

/-- Apply the Stacks injective colimit criterion to the exhaustive family. -/
theorem nonempty_isColimit_cocone : Nonempty (IsColimit (cocone R A)) :=
  ⟨SubalgebraStages.ringColimit (stages R A) (exhaustive R A)⟩

/-- Inverse system of affine models. -/
noncomputable def specDiagram : (FGSubalgebra R A)ᵒᵖ ⥤ Scheme.{u} :=
  SubalgebraStages.specDiagram (stages R A)

/-- The spectrum of the ambient ring maps to every model. -/
noncomputable def specCone : Cone (specDiagram R A) :=
  SubalgebraStages.specCone (stages R A)

/-- Taking spectra turns the filtered union into a limit. -/
theorem nonempty_isLimit_specCone : Nonempty (IsLimit (specCone R A)) :=
  ⟨SubalgebraStages.spectrumLimit (stages R A) (exhaustive R A)⟩

/-- The structure morphisms exhibit the diagram over the base. -/
noncomputable def specOver :
    specDiagram R A ⟶ (Functor.const _).obj (Spec (CommRingCat.of R)) where
  app i := SubalgebraStages.specHom (stages R A) i.unop
  naturality _ _ h := (SubalgebraStages.specDiagram_map_specHom (stages R A) h).trans
    (Category.comp_id _).symm

lemma specDiagram_obj (A₀ : FGSubalgebra R A) :
    (specDiagram R A).obj (op A₀) = Spec (CommRingCat.of A₀.val) := rfl

lemma specDiagram_map {A₀ A₁ : FGSubalgebra R A} (h : A₀ ⟶ A₁) :
    (specDiagram R A).map h.op =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (R := R) (show A₀.val ≤ A₁.val from
        h.le)).toRingHom) :=
  rfl

lemma specCone_pt : (specCone R A).pt = Spec (CommRingCat.of A) := rfl

lemma specCone_π_app (A₀ : FGSubalgebra R A) :
    (specCone R A).π.app (op A₀) = Spec.map (CommRingCat.ofHom A₀.val.val.toRingHom) := rfl

lemma specCone_π_comp_specOver :
    (specCone R A).π ≫ specOver R A =
      (Functor.const _).map (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
  ext i
  exact SubalgebraStages.specCone_π_app_specHom (stages R A) i

instance (i : (FGSubalgebra R A)ᵒᵖ) : IsAffine ((specDiagram R A).obj i) :=
  inferInstanceAs (IsAffine (Spec _))

instance (i : (FGSubalgebra R A)ᵒᵖ) : CompactSpace ((specDiagram R A).obj i) :=
  inferInstanceAs (CompactSpace (Spec _))

instance (i : (FGSubalgebra R A)ᵒᵖ) : QuasiSeparatedSpace ((specDiagram R A).obj i) :=
  inferInstanceAs (QuasiSeparatedSpace (Spec _))

instance {i j : (FGSubalgebra R A)ᵒᵖ} (f : i ⟶ j) : IsAffineHom ((specDiagram R A).map f) :=
  isAffineHom_of_isAffine _

end FGSubalgebra

end AlgebraicGeometry
