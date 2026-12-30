/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianCoefficientAction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.Descent.GaloisCechDescent
public import Nyll.EtaleFundamentalGroups.GeometricFiber.DeckFundamentalGroup
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianActionTransport
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiniteQuotientRealization

/-! # Descent of a covering isomorphism from its geometric abelian action -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

/-- The point comparison for a deck automorphism supplied by a monodromy
representative has the usual conjugation formula on the original inclusion. -/
theorem exists_deck_fiberIso_with_coverConjugation
    {S : Scheme.{u}} [ConnectedSpace S] (A : FiniteEtale S)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ A.left)
    (σ : Aut A) (g : π₁ᵉᵗ(x ≫ A.hom))
    (hg : (fiber (x ≫ A.hom)).map σ.asIso.hom (liftedFiberPoint A x) =
      g • liftedFiberPoint A x) :
    let d := σ.asIso.hom.left
    ∃ s : fiber (x ≫ d) ≅ fiber x,
      ∀ z : π₁ᵉᵗ(x), fundamentalGroupHom A.hom x
        (s.conjAut (fundamentalGroupHom d x z)) =
        g⁻¹ * fundamentalGroupHom A.hom x z * g := by
  intro d
  let B := deckPointedGeometricFiberIso A x σ g hg
  let s := (pullbackFiberIso d x).symm ≪≫ B
  refine ⟨s, fun z => ?_⟩
  have hB : pullbackFiberIso d x ≪≫ s = B := by
    simp only [s, ← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  change fundamentalGroupHom A.hom x
      (s.conjAut (autHomOfCompIso (pullback d) (pullbackFiberIso d x) z)) = _
  have hMap := congrArg (fun b => autHomOfCompIso (pullback d) b z) hB
  simp only [autHomOfCompIso_apply, Iso.trans_conjAut] at hMap
  exact (congrArg (fundamentalGroupHom A.hom x) hMap).trans
    (fundamentalGroupHom_deckPointed A x σ g hg z)

/-- Deck automorphisms with matched monodromy representatives commute with
the abelian comparison defined by the original covering representatives. -/
theorem abelianMap_commutes_with_matched_deck
    {X Y : Scheme} [ConnectedSpace X] [ConnectedSpace Y]
    (A : FiniteEtale X) (B : FiniteEtale Y)
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ A.left) (y : Spec (.of Λ) ⟶ B.left)
    {J : Type*} [Group J]
    (p : π₁ᵉᵗ(x ≫ A.hom) →* J) (q : π₁ᵉᵗ(y ≫ B.hom) →* J)
    (F : TopologicalAbelianization (π₁ᵉᵗ(x)) →ₜ* TopologicalAbelianization (π₁ᵉᵗ(y)))
    (hRep : ∀ u v, p (fundamentalGroupHom A.hom x u) = q (fundamentalGroupHom B.hom y v) →
      F (TopologicalAbelianization.mk _ u) = TopologicalAbelianization.mk _ v)
    (hLift : ∀ u, ∃ v,
      p (fundamentalGroupHom A.hom x u) = q (fundamentalGroupHom B.hom y v))
    (σ : Aut A) (τ : Aut B) (g : π₁ᵉᵗ(x ≫ A.hom)) (h : π₁ᵉᵗ(y ≫ B.hom))
    (hg : (fiber (x ≫ A.hom)).map σ.asIso.hom (liftedFiberPoint A x) =
      g • liftedFiberPoint A x)
    (hh : (fiber (y ≫ B.hom)).map τ.asIso.hom (liftedFiberPoint B y) =
      h • liftedFiberPoint B y)
    (hgh : p g = q h) :
    let d := σ.asIso.hom.left
    let e := τ.asIso.hom.left
    ∃ (s : fiber (x ≫ d) ≅ fiber x) (t : fiber (y ≫ e) ≅ fiber y),
      F.comp (geometricAbelianMap x x d s) = (geometricAbelianMap y y e t).comp F := by
  intro d e
  obtain ⟨s, hs⟩ := exists_deck_fiberIso_with_coverConjugation A x σ g hg
  obtain ⟨t, ht⟩ := exists_deck_fiberIso_with_coverConjugation B y τ h hh
  refine ⟨s, t, ?_⟩
  apply TopologicalAbelianization.hom_ext
  intro u
  obtain ⟨v, hv⟩ := hLift u
  change F (TopologicalAbelianization.mk _ (s.conjAut (fundamentalGroupHom d x u))) =
    geometricAbelianMap y y e t (F (TopologicalAbelianization.mk _ u))
  rw [hRep u v hv]
  change F (TopologicalAbelianization.mk _ (s.conjAut (fundamentalGroupHom d x u))) =
    TopologicalAbelianization.mk _ (t.conjAut (fundamentalGroupHom e y v))
  apply hRep
  change p (fundamentalGroupHom A.hom x (s.conjAut
      (fundamentalGroupHom σ.asIso.hom.left x u))) =
    q (fundamentalGroupHom B.hom y (t.conjAut
      (fundamentalGroupHom τ.asIso.hom.left y v)))
  rw [hs u, ht v, map_mul, map_mul, map_inv, hgh, hv, map_mul, map_mul, map_inv]

/-- A realized geometric abelian action which respects the matched
representatives intertwines any two actual deck morphisms with equal labels. -/
theorem schemeIso_commutes_with_matchedDeck_morphisms
    {X Y : Scheme} [ConnectedSpace X] [ConnectedSpace Y]
    {K : Type} [Field K] (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    (A : FiniteEtale X) (B : FiniteEtale Y) [IsGalois B]
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ A.left) (y : Spec (.of Λ) ⟶ B.left)
    (I : A.left ≅ B.left) (hI : I.hom ≫ B.hom ≫ g = A.hom ≫ f)
    (t : fiber (x ≫ I.hom) ≅ fiber y)
    (hFaithful : ∀ (J L : A.left ≅ B.left),
      J.hom ≫ B.hom ≫ g = A.hom ≫ f → L.hom ≫ B.hom ≫ g = A.hom ≫ f →
      ∀ (sJ : fiber (x ≫ J.hom) ≅ fiber y) (sL : fiber (x ≫ L.hom) ≅ fiber y),
      geometricAbelianMap x y J.hom sJ = geometricAbelianMap x y L.hom sL → J = L)
    {Q : Type*} [Group Q]
    (p : π₁ᵉᵗ(x ≫ A.hom) →* Q) (q : π₁ᵉᵗ(y ≫ B.hom) →* Q)
    (hRep : ∀ u v, p (fundamentalGroupHom A.hom x u) = q (fundamentalGroupHom B.hom y v) →
      geometricAbelianMap x y I.hom t (TopologicalAbelianization.mk _ u) =
        TopologicalAbelianization.mk _ v)
    (hLift : ∀ u, ∃ v, p (fundamentalGroupHom A.hom x u) = q (fundamentalGroupHom B.hom y v))
    (σ : Aut A) (τ : Aut B)
    (a : π₁ᵉᵗ(x ≫ A.hom)) (b : π₁ᵉᵗ(y ≫ B.hom))
    (ha : (fiber (x ≫ A.hom)).map σ.asIso.hom (liftedFiberPoint A x) = a • liftedFiberPoint A x)
    (hb : (fiber (y ≫ B.hom)).map τ.asIso.hom (liftedFiberPoint B y) = b • liftedFiberPoint B y)
    (h : p a = q b) :
    σ.asIso.hom.left ≫ I.hom = I.hom ≫ τ.asIso.hom.left := by
  let : ConnectedSpace B.left := connectedSpace_left_of_isConnected B
  obtain ⟨s, u, hs⟩ := abelianMap_commutes_with_matched_deck A B x y p q
    (geometricAbelianMap x y I.hom t) hRep hLift σ τ a b ha hb h
  let J := deckSchemeIso A σ ≪≫ I
  let L := I ≪≫ deckSchemeIso B τ
  have hσ : σ.asIso.hom.left ≫ A.hom = A.hom := MorphismProperty.Over.w σ.asIso.hom
  have hτ : τ.asIso.hom.left ≫ B.hom = B.hom :=
    MorphismProperty.Over.w τ.asIso.hom
  have hJ : J.hom ≫ B.hom ≫ g = A.hom ≫ f := by
    change (σ.asIso.hom.left ≫ I.hom) ≫ B.hom ≫ g = _
    rw [Category.assoc, hI, ← Category.assoc, hσ]
  have hL : L.hom ≫ B.hom ≫ g = A.hom ≫ f := by
    change (I.hom ≫ τ.asIso.hom.left) ≫ B.hom ≫ g = _
    rw [Category.assoc, ← Category.assoc τ.asIso.hom.left, hτ, hI]
  obtain ⟨sJ⟩ := nonempty_fiber_iso (x ≫ J.hom) y
  obtain ⟨sL⟩ := nonempty_fiber_iso (x ≫ L.hom) y
  have hJL : geometricAbelianMap x y J.hom sJ = geometricAbelianMap x y L.hom sL :=
    (fullAbelianMap_comp σ.asIso.hom.left I.hom x x y s t sJ).trans
      (hs.trans (fullAbelianMap_comp I.hom τ.asIso.hom.left x y y t u sL).symm)
  exact congrArg Iso.hom (hFaithful J L hJ hL sJ sL hJL)

/-- If the geometric action distinguishes isomorphisms over the closed
field, the actual isomorphism with the matched cover action descends along
both Galois covers. The common quotient determines the deck correspondence. -/
theorem exists_baseIso_of_matchedCoverGeometricAbelianAction
    (K : Type) [Field K] {X Y : Scheme} [ConnectedSpace X] [ConnectedSpace Y]
    (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    (A : FiniteEtale X) (B : FiniteEtale Y) [IsGalois A] [IsGalois B]
    [Surjective A.hom] [Surjective B.hom]
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ A.left) (y : Spec (.of Λ) ⟶ B.left)
    (I : A.left ≅ B.left) (hI : I.hom ≫ B.hom ≫ g = A.hom ≫ f)
    (t : fiber (x ≫ I.hom) ≅ fiber y)
    (hFaithful : ∀ (J L : A.left ≅ B.left),
      J.hom ≫ B.hom ≫ g = A.hom ≫ f → L.hom ≫ B.hom ≫ g = A.hom ≫ f →
      ∀ (sJ : fiber (x ≫ J.hom) ≅ fiber y) (sL : fiber (x ≫ L.hom) ≅ fiber y),
      geometricAbelianMap x y J.hom sJ = geometricAbelianMap x y L.hom sL → J = L)
    {Q : Type*} [Group Q] (H : Subgroup Q) [H.Normal]
    (p : π₁ᵉᵗ(x ≫ A.hom) →* Q) (q : π₁ᵉᵗ(y ≫ B.hom) →* Q)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (h₁ : MulAction.stabilizer π₁ᵉᵗ(x ≫ A.hom) (liftedFiberPoint A x) = H.comap p)
    (h₂ : MulAction.stabilizer π₁ᵉᵗ(y ≫ B.hom) (liftedFiberPoint B y) = H.comap q)
    (hRep : ∀ u v, p (fundamentalGroupHom A.hom x u) = q (fundamentalGroupHom B.hom y v) →
      geometricAbelianMap x y I.hom t (TopologicalAbelianization.mk _ u) =
        TopologicalAbelianization.mk _ v)
    (hLift : ∀ u, ∃ v,
      p (fundamentalGroupHom A.hom x u) = q (fundamentalGroupHom B.hom y v)) :
    ∃ (J : X ≅ Y), J.hom ≫ g = f ∧ A.hom ≫ J.hom = I.hom ≫ B.hom := by
  obtain ⟨θ, hθ⟩ := exists_deckEquiv_of_common_quotient (X := X) (Y := Y)
    (x ≫ A.hom) (y ≫ B.hom)
    A inferInstance (liftedFiberPoint A x) B inferInstance (liftedFiberPoint B y)
    H p q hp hq h₁ h₂
  have hDeck (σ : Aut A) : σ.asIso.hom.left ≫ I.hom = I.hom ≫ (θ σ).asIso.hom.left := by
    obtain ⟨a, b, ha, hb, h⟩ := hθ σ
    exact schemeIso_commutes_with_matchedDeck_morphisms f g A B x y I hI t hFaithful p q
      hRep hLift σ (θ σ) a b ha hb h
  obtain ⟨J, hJ, _⟩ := exists_unique_schemeIso_of_galois_cover_equivariant A B I θ hDeck
  refine ⟨J, ?_, hJ⟩
  let : Epi A.hom := Flat.epi_of_flat_of_surjective A.hom
  apply (cancel_epi A.hom).mp
  rw [← Category.assoc, hJ, Category.assoc, hI]

end AnabelianGeometry.ArithmeticIsomorphisms
