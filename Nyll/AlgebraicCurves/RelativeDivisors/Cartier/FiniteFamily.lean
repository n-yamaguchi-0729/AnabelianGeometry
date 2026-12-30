/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.Immersions
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Finrank
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorFpqcSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # Relative divisors as points of the finite Hilbert functor -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Stacks.Morphisms

universe u

namespace AlgebraicGeometry

/-- Coordinates for a Hilbert family. Invertibility needs a separate argument on smooth curves. -/
structure RelEffCartierDiv {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) (r : ℕ)
    {T : Scheme.{u}} (g : T ⟶ S) where
  /-- Equations on the product. -/
  I : (pullback f g).IdealSheafData
  /-- Finiteness over the test scheme. -/
  isFinite : IsFinite (I.subschemeι ≫ pullback.snd f g)
  /-- Flatness over the test scheme. -/
  flat : Flat (I.subschemeι ≫ pullback.snd f g)
  /-- Local finite presentation over the test scheme. -/
  locallyOfFinitePresentation : LocallyOfFinitePresentation (I.subschemeι ≫ pullback.snd f g)
  /-- The prescribed length in each fibre. -/
  finrank_eq : ∀ t, (I.subschemeι ≫ pullback.snd f g).finrank t = r

namespace RelEffCartierDiv

/-- The projection of a divisor has the rank required by the Stacks degree formulas. -/
theorem finiteLocallyFreeOfRank {𝒞 S T : Scheme.{u}} {f : 𝒞 ⟶ S} {g : T ⟶ S} {r : ℕ}
    (D : RelEffCartierDiv f r g) :
    IsFiniteLocallyFreeOfRank (D.I.subschemeι ≫ pullback.snd f g) r := by
  have := D.isFinite
  have := D.flat
  exact (isFiniteLocallyFreeOfRank_iff_forall_finrank_eq _ r).mpr D.finrank_eq

/-- Build the relative divisor with the supplied ideal and rank. -/
noncomputable def ofFiniteLocallyFreeOfRank {𝒞 S T : Scheme.{u}} (f : 𝒞 ⟶ S) (g : T ⟶ S)
    (I : (pullback f g).IdealSheafData) (r : ℕ)
    (rank : IsFiniteLocallyFreeOfRank (I.subschemeι ≫ pullback.snd f g) r) :
    RelEffCartierDiv f r g := by
  let p := I.subschemeι ≫ pullback.snd f g
  have fl : IsFiniteLocallyFree p := IsFiniteLocallyFreeOfRank.isFiniteLocallyFree p r
  have properties := (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation p).mp fl
  have : IsFinite p := properties.1
  have : Flat p := properties.2.1
  exact ⟨I, properties.1, properties.2.1, properties.2.2,
    (isFiniteLocallyFreeOfRank_iff_forall_finrank_eq p r).mp rank⟩

variable {𝒞 S T : Scheme.{u}} (f : 𝒞 ⟶ S) (g : T ⟶ S) (r : ℕ)

/-- The Stacks rank condition identifies the same ideal on the same product. -/
noncomputable def hilbertEquiv :
    RelEffCartierDiv f r g ≃ Stacks.Hilbert.HilbertFamily (Over.mk f) (Over.mk g) r where
  toFun D := ⟨D.I, D.finiteLocallyFreeOfRank⟩
  invFun Z := ofFiniteLocallyFreeOfRank f g Z.ideal r Z.isFiniteLocallyFreeOfRank
  left_inv _ := rfl
  right_inv _ := rfl

variable {f g r}

@[ext] lemma ext {D₁ D₂ : RelEffCartierDiv f r g} (h : D₁.I = D₂.I) : D₁ = D₂ :=
  (hilbertEquiv f g r).injective (Stacks.Hilbert.HilbertFamily.ext h)

end RelEffCartierDiv

section Product

variable {𝒞 S T T' : Scheme.{u}} (f : 𝒞 ⟶ S) {g : T ⟶ S} {g' : T' ⟶ S}
    (φ : T ⟶ T') (hφ : φ ≫ g' = g)

/-- Comparison of products, unfolded here for range computations. -/
noncomputable def mapOnProdOver : pullback f g ⟶ pullback f g' :=
  pullback.map f g f g' (𝟙 𝒞) φ (𝟙 S)
    (by simp only [Category.comp_id, Category.id_comp])
    (by simp only [Category.comp_id, hφ])

@[reassoc (attr := simp)]
lemma mapOnProdOver_fst : mapOnProdOver f φ hφ ≫ pullback.fst f g' = pullback.fst f g :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

lemma isPullback_mapOnProdOver :
    IsPullback (mapOnProdOver f φ hφ) (pullback.snd f g) (pullback.snd f g') φ :=
  Stacks.Hilbert.isPullback_familyBaseChangeMap (Over.mk f)
    (show Over.mk g ⟶ Over.mk g' from Over.homMk φ hφ)

@[reassoc (attr := simp)]
lemma mapOnProdOver_snd : mapOnProdOver f φ hφ ≫ pullback.snd f g' = pullback.snd f g ≫ φ :=
  (isPullback_mapOnProdOver f φ hφ).w

@[simp] lemma mapOnProdOver_id :
    mapOnProdOver f (𝟙 T) (Category.id_comp g) = 𝟙 (pullback f g) :=
  Stacks.Hilbert.familyBaseChangeMap_id (Over.mk f) (Over.mk g)

end Product

section Subscheme

variable {𝒞 S T T' : Scheme.{u}} {f : 𝒞 ⟶ S} {g : T ⟶ S} {g' : T' ⟶ S}
    (I : (pullback f g').IdealSheafData) (φ : T ⟶ T') (hφ : φ ≫ g' = g)

/-- Second projection in the pullback model of the closed subscheme. -/
noncomputable def comapSubschemeMapOver :
    (I.comap (mapOnProdOver f φ hφ)).subscheme ⟶ I.subscheme :=
  (I.comapIso (mapOnProdOver f φ hφ)).hom ≫ pullback.snd _ _

lemma isPullback_comap_snd_over :
    IsPullback (comapSubschemeMapOver I φ hφ)
      ((I.comap (mapOnProdOver f φ hφ)).subschemeι ≫ pullback.snd f g)
      (I.subschemeι ≫ pullback.snd f g') φ :=
  Stacks.Hilbert.isPullback_familyBaseChangeMap_subschemeι (Over.mk f)
    (show Over.mk g ⟶ Over.mk g' from Over.homMk φ hφ) I

lemma isPullback_comapSubschemeMapOver :
    IsPullback (comapSubschemeMapOver I φ hφ) (I.comap (mapOnProdOver f φ hφ)).subschemeι
      I.subschemeι (mapOnProdOver f φ hφ) :=
  (Stacks.AlgebraicGeometry.isPullback_subschemeι_comap I (mapOnProdOver f φ hφ)).flip

end Subscheme

open RelEffCartierDiv

variable {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} {r : ℕ}
    {T'' T' T : Scheme.{u}} {g'' : T'' ⟶ S} {g' : T' ⟶ S} {g : T ⟶ S}

/-- Transport Stacks Tag 0B94 to the divisor coordinates. -/
noncomputable def RelEffCartierDiv.pullbackAlong (D : RelEffCartierDiv f r g')
    (φ : T ⟶ T') (hφ : φ ≫ g' = g) : RelEffCartierDiv f r g :=
  (hilbertEquiv f g r).symm (Stacks.Hilbert.baseChange (Over.mk f)
    (show Over.mk g ⟶ Over.mk g' from Over.homMk φ hφ) (hilbertEquiv f g' r D))

lemma RelEffCartierDiv.pullbackAlong_comp (D : RelEffCartierDiv f r g'')
    (φ : T' ⟶ T'') (hφ : φ ≫ g'' = g') (φ' : T ⟶ T') (hφ' : φ' ≫ g' = g) :
    (D.pullbackAlong φ hφ).pullbackAlong φ' hφ' =
      D.pullbackAlong (φ' ≫ φ) (by rw [Category.assoc, hφ, hφ']) :=
  congrArg (hilbertEquiv f g r).symm (Stacks.Hilbert.baseChange_comp (Over.mk f)
    (show Over.mk g ⟶ Over.mk g' from Over.homMk φ' hφ')
    (show Over.mk g' ⟶ Over.mk g'' from Over.homMk φ hφ) (hilbertEquiv f g'' r D)).symm

lemma RelEffCartierDiv.pullbackAlong_id (D : RelEffCartierDiv f r g) :
    D.pullbackAlong (𝟙 T) (Category.id_comp g) = D :=
  congrArg (hilbertEquiv f g r).symm
    (Stacks.Hilbert.baseChange_id (Over.mk f) (hilbertEquiv f g r D))

/-- Equality of ideals after applying the Hilbert functor. -/
def PullsBackOver (D : RelEffCartierDiv f r g') (φ : T ⟶ T') (hφ : φ ≫ g' = g)
    (D' : RelEffCartierDiv f r g) : Prop :=
  (D.pullbackAlong φ hφ).I = D'.I

theorem pullsBackOver_pullbackAlong (D : RelEffCartierDiv f r g') (φ : T ⟶ T') (hφ : φ ≫ g' = g) :
    PullsBackOver D φ hφ (D.pullbackAlong φ hφ) := rfl

variable {D : RelEffCartierDiv f r g'} {φ : T ⟶ T'} {hφ : φ ≫ g' = g} {D' : RelEffCartierDiv f r g}

lemma PullsBackOver.eq_pullbackAlong (h : PullsBackOver D φ hφ D') : D' = D.pullbackAlong φ hφ :=
  (RelEffCartierDiv.ext h).symm

lemma PullsBackOver.isPullback (h : PullsBackOver D φ hφ D') :
    ∃ ψ : D'.I.subscheme ⟶ D.I.subscheme,
      IsPullback ψ (D'.I.subschemeι ≫ pullback.snd f g) (D.I.subschemeι ≫ pullback.snd f g') φ := by
  rw [h.eq_pullbackAlong]
  exact ⟨comapSubschemeMapOver D.I φ hφ, isPullback_comap_snd_over D.I φ hφ⟩

end AlgebraicGeometry
