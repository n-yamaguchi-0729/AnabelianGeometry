/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsoGeometricArithmeticComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiftedMarkedOpenProjection
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback

/-! # Lifting the original marked open over the chosen valuation ring -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

/-- The solution of the marked equations lifts the specified isomorphism
of the actual marked opens. The chosen original structural maps are kept
as the maps defining the residue pullbacks. -/
theorem exists_nativeMarkedOpenIso_lifting_residue
    {A k : Type} [CommRing A] [Field k] {U V X Y : Scheme}
    [IsAffine U] [IsAffine V]
    (c : U ⟶ Spec (.of A)) (d : V ⟶ Spec (.of A))
    (j : X ⟶ U) (i : Y ⟶ V) [IsOpenImmersion j] [IsOpenImmersion i]
    (f : X ⟶ Spec (.of A)) (g : Y ⟶ Spec (.of A))
    (hf : f = j ≫ c) (hg : g = i ≫ d) (s : Spec (.of k) ⟶ Spec (.of A))
    (jₛ : pullback s f ⟶ pullback s c) (iₛ : pullback s g ⟶ pullback s d)
    (hj₁ : jₛ ≫ pullback.fst s c = pullback.fst s f)
    (hi₁ : iₛ ≫ pullback.fst s d = pullback.fst s g)
    (hj₂ : jₛ ≫ pullback.snd s c = pullback.snd s f ≫ j)
    (hi₂ : iₛ ≫ pullback.snd s d = pullback.snd s g ≫ i)
    (Es : pullback s c ≅ pullback s d) (Fs : pullback s f ≅ pullback s g)
    (hFs : Fs.hom ≫ pullback.fst s g = pullback.fst s f)
    (hChart : Fs.hom ≫ iₛ = jₛ ≫ Es.hom)
    {M : Type} (m : M → (Spec (.of A) ⟶ U)) (n : M → (Spec (.of A) ⟶ V))
    (hM : (Set.range j)ᶜ = ⋃ t, Set.range (m t))
    (hN : (Set.range i)ᶜ = ⋃ t, Set.range (n t)) :
    let _ : Algebra A Γ(U, ⊤) :=
      (c.appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom).toAlgebra
    let _ : Algebra A Γ(V, ⊤) :=
      (d.appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom).toAlgebra
    ∀ E : Γ(V, ⊤) ≃ₐ[A] Γ(U, ⊤),
      (pullback.snd s c).appTop.hom.comp E.toRingHom =
        Es.hom.appTop.hom.comp (pullback.snd s d).appTop.hom →
      (∀ z, (m z).appTop.hom.comp E.toRingHom = (n z).appTop.hom) →
      ∃ (I : X ≅ Y) (hI : I.hom ≫ g = f), coefficientBaseChangeSchemeIso s f g I hI = Fs := by
  subst f
  subst g
  intro algU algV E hE hMarks
  have hj : jₛ = coefficientModelMap s c j :=
    pullback.hom_ext (hj₁.trans (pullback.lift_fst _ _ _).symm)
      (hj₂.trans (pullback.lift_snd _ _ _).symm)
  have hi : iₛ = coefficientModelMap s d i :=
    pullback.hom_ext (hi₁.trans (pullback.lift_fst _ _ _).symm)
      (hi₂.trans (pullback.lift_snd _ _ _).symm)
  rw [hj, hi] at hChart
  exact exists_markedOpenIso_lifting_residue c d s j i Es Fs hFs hChart m n hM hN E hE hMarks

end AnabelianGeometry.WeightFiltration
