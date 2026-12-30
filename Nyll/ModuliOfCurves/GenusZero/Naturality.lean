/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.GenusZero.Classification

/-!
# Field extension and restriction of labels

Both operations descend to projective orbits. Restriction can even change
the reference triple. When it preserves the triple, it just restricts the
tuple of parameters.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.GenusZero

open AnabelianGeometry.ProjectiveLine

universe u v w u' u''

variable {K : Type u} {L : Type u'} {M : Type u''} [Field K] [Field L] [Field M]
variable {ι : Type v} {κ : Type w}

/-- Base change on admissible affine coordinates. -/
def mapCoordinate (σ : K →+* L) : {t : K // t ≠ 0 ∧ t ≠ 1} ↪ {t : L // t ≠ 0 ∧ t ≠ 1} where
  toFun t := ⟨σ t.val, by
    exact ⟨by rw [← map_zero σ]; exact σ.injective.ne t.property.1,
      by rw [← map_one σ]; exact σ.injective.ne t.property.2⟩⟩
  inj' _ _ h := Subtype.ext (σ.injective (congrArg Subtype.val h))

/-- Apply the field homomorphism to the homogeneous coordinates of each point. -/
def extend (σ : K →+* L) (x : Marking K ι) : Marking L ι :=
  x.trans ⟨projectiveFieldMap σ, projectiveFieldMap_injective σ⟩

theorem parameters_extend (σ : K →+* L) (x : Marking K ι) :
    parameters (extend σ x) = (parameters x).trans (mapCoordinate σ) := by
  apply Function.Embedding.ext
  intro i
  apply Subtype.ext
  exact crossRatio_projectiveFieldMap σ (x (.inl 0)) (x (.inl 1)) (x (.inl 2)) (x (.inr i))

/-- Base change of ordered projective orbits. -/
def baseChange (σ : K →+* L) :
    Quotient (projectiveSetoid K ι) → Quotient (projectiveSetoid L ι) :=
  Quotient.map (extend σ) (by
    intro x y h
    apply (projectivelyEquivalent_iff _ _).mpr
    rw [parameters_extend, parameters_extend, (projectivelyEquivalent_iff x y).mp h])

theorem classification_baseChange (σ : K →+* L) (q : Quotient (projectiveSetoid K ι)) :
    classification L ι (baseChange σ q) = (classification K ι q).trans (mapCoordinate σ) :=
  Quotient.inductionOn q (parameters_extend σ)

/-- Extension of the field cannot merge two distinct ordered projective orbits. -/
theorem baseChange_injective (σ : K →+* L) : Function.Injective (baseChange (ι := ι) σ) := by
  intro x y h
  have he := congrArg (classification L ι) h
  rw [classification_baseChange, classification_baseChange] at he
  apply (classification K ι).injective
  apply Function.Embedding.ext
  intro i
  exact (mapCoordinate σ).injective (DFunLike.congr_fun he i)

theorem baseChange_id (q : Quotient (projectiveSetoid K ι)) : baseChange (RingHom.id K) q = q := by
  refine Quotient.inductionOn q fun x => ?_
  apply congrArg (Quotient.mk (projectiveSetoid K ι))
  apply Function.Embedding.ext
  intro i
  exact projectiveFieldMap_id (x i)

theorem baseChange_comp (σ : K →+* L) (τ : L →+* M) (q : Quotient (projectiveSetoid K ι)) :
    baseChange (τ.comp σ) q = baseChange τ (baseChange σ q) := by
  refine Quotient.inductionOn q fun x => ?_
  apply congrArg (Quotient.mk (projectiveSetoid M ι))
  apply Function.Embedding.ext
  intro i
  exact projectiveFieldMap_comp σ τ (x i)

/-- Keep and reorder labels along an injection, possibly changing the reference triple. -/
def restrict (e : (Fin 3 ⊕ κ) ↪ (Fin 3 ⊕ ι)) :
    Quotient (projectiveSetoid K ι) → Quotient (projectiveSetoid K κ) :=
  Quotient.map (fun x => e.trans x) (by
    rintro x y ⟨f, hf⟩
    exact ⟨f, fun i => hf (e i)⟩)

theorem restrict_baseChange (σ : K →+* L) (e : (Fin 3 ⊕ κ) ↪ (Fin 3 ⊕ ι))
    (q : Quotient (projectiveSetoid K ι)) :
    restrict e (baseChange σ q) = baseChange σ (restrict e q) :=
  Quotient.inductionOn q fun _ => rfl

theorem classification_restrict (e : κ ↪ ι) (q : Quotient (projectiveSetoid K ι)) :
    classification K κ (restrict ((Function.Embedding.refl (Fin 3)).sumMap e) q) =
      e.trans (classification K ι q) := by
  refine Quotient.inductionOn q fun x => ?_
  apply Function.Embedding.ext
  intro i
  rfl

/-- The ordered triple has a unique projective orbit over every field. -/
instance threePoints (K : Type u) [Field K] : Unique (Quotient (projectiveSetoid K (Fin 0))) :=
  (classification K (Fin 0)).unique

/-- The single extra label gives one coordinate different from zero and one. -/
def fourPoints (K : Type u) [Field K] :
    Quotient (projectiveSetoid K (Fin 1)) ≃ {t : K // t ≠ 0 ∧ t ≠ 1} :=
  (classification K (Fin 1)).trans Equiv.embeddingUnique

theorem fourPoints_mk (x : Marking K (Fin 1)) :
    (fourPoints K (Quotient.mk _ x)).val =
      crossRatio (x (.inl 0)) (x (.inl 1)) (x (.inl 2)) (x (.inr 0)) := rfl

theorem fourPoints_baseChange (σ : K →+* L) (q : Quotient (projectiveSetoid K (Fin 1))) :
    (fourPoints L (baseChange σ q)).val = σ (fourPoints K q).val := by
  refine Quotient.inductionOn q fun x => ?_
  exact crossRatio_projectiveFieldMap σ (x (.inl 0)) (x (.inl 1)) (x (.inl 2)) (x (.inr 0))

end Nyll.ModuliOfCurves.GenusZero
