/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.Descent.GeometricAbelianCoverDescent
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FullGroupCoverTransport
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ReconstructionPoint

/-! # Descending a full geometric Galois-cover realization -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- The entire geometric abelian action on a pair of actual Galois covers
makes the reconstructed cover isomorphism descend. The same deck squares
supply a finite-level point intertwining the given full geometric maps. -/
theorem exists_descendedGeometricIso_with_fullIntertwiningPoint
    (K : Type) [Field K] {X Y : Scheme} [ConnectedSpace X] [ConnectedSpace Y]
    (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    (A : FiniteEtale X) (B : FiniteEtale Y) [IsGalois A] [IsGalois B]
    [Surjective A.hom] [Surjective B.hom]
    {Ω Λ ΩA ΛB : Type} [Field Ω] [Field Λ] [Field ΩA] [Field ΛB]
    [IsSepClosed Ω] [IsSepClosed Λ] [IsSepClosed ΩA] [IsSepClosed ΛB]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)
    (a : Spec (.of ΩA) ⟶ A.left) (b : Spec (.of ΛB) ⟶ B.left)
    (s : fiber (a ≫ A.hom) ≅ fiber x) (t : fiber (b ≫ B.hom) ≅ fiber y)
    (I : A.left ≅ B.left) (hI : I.hom ≫ B.hom ≫ g = A.hom ≫ f)
    (u : fiber (a ≫ I.hom) ≅ fiber b)
    (hFaithful : ∀ (J L : A.left ≅ B.left),
      J.hom ≫ B.hom ≫ g = A.hom ≫ f → L.hom ≫ B.hom ≫ g = A.hom ≫ f →
      ∀ (sJ : fiber (a ≫ J.hom) ≅ fiber b) (sL : fiber (a ≫ L.hom) ≅ fiber b),
      geometricAbelianMap a b J.hom sJ = geometricAbelianMap a b L.hom sL → J = L)
    (Φ : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y)) (r : π₁ᵉᵗ(a) ≃ₜ* π₁ᵉᵗ(b))
    (hSquare : ∀ z, t.conjAut (fundamentalGroupHom B.hom b (r z)) =
      Φ (s.conjAut (fundamentalGroupHom A.hom a z)))
    (hAb : ∀ z, geometricAbelianMap a b I.hom u (TopologicalAbelianization.mk _ z) =
      TopologicalAbelianization.mk _ (r z)) :
    ∃ J : X ≅ Y, J.hom ≫ g = f ∧ A.hom ≫ J.hom = I.hom ≫ B.hom ∧
      ∀ v : pullback J.hom ⋙ fiber x ≅ fiber y,
      ∃ z : (fiber y).obj B, ∀ m : π₁ᵉᵗ(x),
        autHomOfCompIso (pullback J.hom) v m • z = (fiber y).map
          ((galoisObjectQuotientMonoidHom (fiber y) π₁ᵉᵗ(y) B
            (t.hom.app B (liftedFiberPoint B b)) (Φ m)).unop.asIso.hom) z := by
  let s₀ := continuousConjAut s
  let t₀ := continuousConjAut t
  let e := s₀.trans (Φ.trans t₀.symm)
  have hR (z : π₁ᵉᵗ(a)) :
      fundamentalGroupHom B.hom b (r z) = e (fundamentalGroupHom A.hom a z) := by
    apply t₀.injective
    exact (hSquare z).trans (t₀.apply_symm_apply (Φ (s₀ (fundamentalGroupHom A.hom a z)))).symm
  let p := MonoidHom.id π₁ᵉᵗ(a ≫ A.hom)
  let q := e.symm.toMonoidHom
  have hLift (m : π₁ᵉᵗ(a)) : ∃ n, p (fundamentalGroupHom A.hom a m) =
      q (fundamentalGroupHom B.hom b n) :=
    ⟨r m, (e.symm_apply_apply _).symm.trans (congrArg e.symm (hR m).symm)⟩
  have hRep (m : π₁ᵉᵗ(a)) (n : π₁ᵉᵗ(b))
      (h : p (fundamentalGroupHom A.hom a m) = q (fundamentalGroupHom B.hom b n)) :
      geometricAbelianMap a b I.hom u (TopologicalAbelianization.mk _ m) =
        TopologicalAbelianization.mk _ n := by
    have hEqual := (hR m).trans ((congrArg e h).trans (e.apply_symm_apply _))
    let j := fundamentalGroupEquivStabilizerOfLift B b
    have heq : j (r m) = j n := Subtype.ext
      ((fundamentalGroupEquivStabilizerOfLift_coe B b _).trans
        (hEqual.trans (fundamentalGroupEquivStabilizerOfLift_coe B b _).symm))
    exact (hAb m).trans (congrArg (TopologicalAbelianization.mk _) (j.injective heq))
  obtain ⟨θ, hθ⟩ := exists_deckEquiv_of_full_pointed_group_square A B a b e r hR
  have deckSquare (σ : Aut A) (τ : Aut B) (m : π₁ᵉᵗ(a ≫ A.hom))
      (hA : (fiber (a ≫ A.hom)).map σ.asIso.hom (liftedFiberPoint A a) = m • liftedFiberPoint A a)
      (hB : (fiber (b ≫ B.hom)).map τ.asIso.hom (liftedFiberPoint B b) =
        e m • liftedFiberPoint B b) :
      σ.asIso.hom.left ≫ I.hom = I.hom ≫ τ.asIso.hom.left :=
    schemeIso_commutes_with_matchedDeck_morphisms f g A B a b I hI u hFaithful p q
      hRep hLift σ τ m (e m) hA hB (e.symm_apply_apply m).symm
  obtain ⟨J, hJ, _⟩ := exists_unique_schemeIso_of_galois_cover_equivariant A B I θ
    (fun σ => by
      obtain ⟨m, hm, hn⟩ := hθ σ
      exact deckSquare σ (θ σ) m hm hn)
  have hJbase : J.hom ≫ g = f := by
    let : Epi A.hom := Flat.epi_of_flat_of_surjective A.hom
    apply (cancel_epi A.hom).mp
    rw [← Category.assoc, hJ, Category.assoc, hI]
  refine ⟨J, hJbase, hJ, fun v => ?_⟩
  apply exists_intertwiningPoint_of_native_scheme_deck_square x y A B a b s t Φ J.hom v I.hom hJ
  intro m
  exact deckSquare _ _ m
    (galoisObjectQuotientMonoidHom_evaluation (fiber (X := X) (a ≫ A.hom)) π₁ᵉᵗ(a ≫ A.hom)
      A (liftedFiberPoint A a) m)
    (galoisObjectQuotientMonoidHom_evaluation (fiber (X := Y) (b ≫ B.hom)) π₁ᵉᵗ(b ≫ B.hom)
      B (liftedFiberPoint B b) (e m))

end AnabelianGeometry.ArithmeticIsomorphisms
