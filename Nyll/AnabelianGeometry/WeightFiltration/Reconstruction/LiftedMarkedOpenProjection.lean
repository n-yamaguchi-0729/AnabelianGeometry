/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineParameterSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineSchemeLift
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsoGeometricArithmeticComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ClosedMarkedPairIso

/-! # The residue isomorphism of the lifted marked open -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry EtaleFundamentalGroups
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

universe u

/-- A compactification isomorphism carrying the chosen pole to the chosen
pole restricts to the single-pole charts and to the given fully open map. -/
theorem exists_singlePoleChartIso_of_markedResidueIso
    {S C D U V X Y : Scheme}
    (c : C ⟶ S) (d : D ⟶ S) (P : C ≅ D) (F : X ≅ Y) (hP : P.hom ≫ d = c)
    (j : U ⟶ C) (i : V ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    (a : X ⟶ U) (b : Y ⟶ V)
    (hF : F.hom ≫ b ≫ i = a ≫ j ≫ P.hom)
    (m : S ⟶ C) (n : S ⟶ D) (hMark : m ≫ P.hom = n)
    (hU : (Set.range j)ᶜ = Set.range m) (hV : (Set.range i)ᶜ = Set.range n) :
    ∃ E : U ≅ V, E.hom ≫ i = j ≫ P.hom ∧
      E.hom ≫ (i ≫ d) = j ≫ c ∧ F.hom ≫ b = a ≫ E.hom := by
  have hU' : (Set.range j)ᶜ = ⋃ _ : Unit, Set.range m := by
    simpa only [Set.iUnion_const] using hU
  have hV' : (Set.range i)ᶜ = ⋃ _ : Unit, Set.range n := by
    simpa only [Set.iUnion_const] using hV
  obtain ⟨E, hE, hBase⟩ := exists_markedOpenIso_of_singlePoleChartIso c d j i P hP
    (fun _ : Unit => m) (fun _ : Unit => n) hU' hV' (fun _ => hMark)
  refine ⟨E, hE, hBase, (cancel_mono i).mp ?_⟩
  rw [Category.assoc, Category.assoc, hE]
  exact hF

/-- The equations of the affine lift identify its global-sections map,
its marked sections, and the same residue isomorphism. -/
theorem exists_markedAffineSchemeIso_lifting_residue
    {R : Type u} [CommRing R] {U V Uₛ Vₛ : Scheme.{u}} [IsAffine U] [IsAffine V]
    (f : U ⟶ Spec (.of R)) (g : V ⟶ Spec (.of R))
    (a : Uₛ ⟶ U) (b : Vₛ ⟶ V) (Fₛ : Uₛ ≅ Vₛ)
    {J : Type u} (m : J → (Spec (.of R) ⟶ U)) (n : J → (Spec (.of R) ⟶ V)) :
    let _ : Algebra R Γ(U, ⊤) :=
      (f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).toAlgebra
    let _ : Algebra R Γ(V, ⊤) :=
      (g.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).toAlgebra
    ∀ E : Γ(V, ⊤) ≃ₐ[R] Γ(U, ⊤),
      a.appTop.hom.comp E.toRingHom = Fₛ.hom.appTop.hom.comp b.appTop.hom →
      (∀ j, (m j).appTop.hom.comp E.toRingHom = (n j).appTop.hom) →
      ∃ F : U ≅ V, F.hom ≫ g = f ∧ Fₛ.hom ≫ b = a ≫ F.hom ∧
        ∀ j, m j ≫ F.hom = n j := by
  intro algU algV E hE hMarks
  let T := Scheme.Spec.mapIso E.toRingEquiv.toCommRingCatIso.op
  let F := U.isoSpec ≪≫ T ≪≫ V.isoSpec.symm
  have hProj : F.hom ≫ V.isoSpec.hom =
      U.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom E.toRingHom) := by
    change (U.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom E.toRingHom) ≫
      V.isoSpec.inv) ≫ V.isoSpec.hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hf : F.hom.appTop = CommRingCat.ofHom E.toRingHom := by
    apply Spec.map_injective
    apply (cancel_epi U.isoSpec.hom).mp
    exact (Scheme.isoSpec_hom_naturality F.hom).trans hProj
  refine ⟨F, ?_, ?_, fun j => ?_⟩
  · apply ext_of_isAffine
    apply (cancel_epi (Scheme.ΓSpecIso (.of R)).inv).mp
    rw [Scheme.Hom.comp_appTop, hf]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact E.commutes
  · apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, hf]
    exact CommRingCat.hom_ext hE.symm
  · apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop, hf]
    exact CommRingCat.hom_ext (hMarks j)

/-- Restricting a lifted affine marked chart to its fully punctured open
reduces to the originally specified isomorphism of the residue opens. -/
theorem exists_markedOpenIso_lifting_residue
    {R k : Type} [CommRing R] [Field k] {U V X Y : Scheme}
    [IsAffine U] [IsAffine V]
    (f : U ⟶ Spec (.of R)) (g : V ⟶ Spec (.of R)) (s : Spec (.of k) ⟶ Spec (.of R))
    (j : X ⟶ U) (i : Y ⟶ V) [IsOpenImmersion j] [IsOpenImmersion i]
    (Eₛ : pullback s f ≅ pullback s g)
    (Fₛ : pullback s (j ≫ f) ≅ pullback s (i ≫ g))
    (hFₛ : Fₛ.hom ≫ pullback.fst s (i ≫ g) = pullback.fst s (j ≫ f))
    (hChart : Fₛ.hom ≫ coefficientModelMap s g i = coefficientModelMap s f j ≫ Eₛ.hom)
    {J : Type} (m : J → (Spec (.of R) ⟶ U)) (n : J → (Spec (.of R) ⟶ V))
    (hM : (Set.range j)ᶜ = ⋃ z, Set.range (m z))
    (hN : (Set.range i)ᶜ = ⋃ z, Set.range (n z)) :
    let _ : Algebra R Γ(U, ⊤) :=
      (f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).toAlgebra
    let _ : Algebra R Γ(V, ⊤) :=
      (g.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).toAlgebra
    ∀ E : Γ(V, ⊤) ≃ₐ[R] Γ(U, ⊤),
      (pullback.snd s f).appTop.hom.comp E.toRingHom =
        Eₛ.hom.appTop.hom.comp (pullback.snd s g).appTop.hom →
      (∀ z, (m z).appTop.hom.comp E.toRingHom = (n z).appTop.hom) →
      ∃ (F : X ≅ Y) (hF : F.hom ≫ (i ≫ g) = j ≫ f),
        coefficientBaseChangeSchemeIso s (j ≫ f) (i ≫ g) F hF = Fₛ := by
  intro algU algV E hE hMarks
  obtain ⟨T, hT, hTₛ, hMark⟩ := exists_markedAffineSchemeIso_lifting_residue
    f g (pullback.snd s f) (pullback.snd s g) Eₛ m n E hE hMarks
  obtain ⟨F, hFi, hF⟩ := exists_markedOpenIso_of_singlePoleChartIso
    f g j i T hT m n hM hN hMark
  refine ⟨F, hF, ?_⟩
  apply Iso.ext
  apply pullback.hom_ext
  · exact (coefficientBaseChangeSchemeIso_fst s (j ≫ f) (i ≫ g) F hF).trans hFₛ.symm
  · rw [coefficientBaseChangeSchemeIso_snd]
    apply (cancel_mono i).mp
    have hi : coefficientModelMap s g i ≫ pullback.snd s g =
        pullback.snd s (i ≫ g) ≫ i := pullback.lift_snd _ _ _
    have hj : coefficientModelMap s f j ≫ pullback.snd s f =
        pullback.snd s (j ≫ f) ≫ j := pullback.lift_snd _ _ _
    calc
      (pullback.snd s (j ≫ f) ≫ F.hom) ≫ i =
          pullback.snd s (j ≫ f) ≫ j ≫ T.hom := by rw [Category.assoc, hFi]
      _ = (coefficientModelMap s f j ≫ pullback.snd s f) ≫ T.hom := by
        rw [hj, Category.assoc]
      _ = (coefficientModelMap s f j ≫ Eₛ.hom) ≫ pullback.snd s g := by
        rw [Category.assoc, ← hTₛ, Category.assoc]
      _ = (Fₛ.hom ≫ coefficientModelMap s g i) ≫ pullback.snd s g := by rw [hChart]
      _ = (Fₛ.hom ≫ pullback.snd s (i ≫ g)) ≫ i := by
        rw [Category.assoc, hi, Category.assoc]

/-- An isomorphism of open models induces the same isomorphism on any
specified Cartesian base changes, preserving both actual projections. -/
theorem exists_isomorphism_over_cartesian_baseChange
    {S T X Y U V : Scheme} (f : X ⟶ S) (g : Y ⟶ S) (b : T ⟶ S)
    (F : X ≅ Y) (hF : F.hom ≫ g = f)
    (u : U ⟶ T) (v : V ⟶ T) (a : U ⟶ X) (c : V ⟶ Y)
    (hU : IsPullback u a b f) (hV : IsPullback v c b g) :
    ∃ I : U ≅ V, I.hom ≫ v = u ∧ I.hom ≫ c = a ≫ F.hom := by
  let D := coefficientBaseChangeSchemeIso b f g F hF
  let I := hU.isoPullback ≪≫ D ≪≫ hV.isoPullback.symm
  refine ⟨I, ?_, ?_⟩
  · change (hU.isoPullback.hom ≫ D.hom ≫ hV.isoPullback.inv) ≫ v = u
    rw [Category.assoc, Category.assoc, hV.isoPullback_inv_fst,
      coefficientBaseChangeSchemeIso_fst, hU.isoPullback_hom_fst]
  · change (hU.isoPullback.hom ≫ D.hom ≫ hV.isoPullback.inv) ≫ c = a ≫ F.hom
    rw [Category.assoc, Category.assoc, hV.isoPullback_inv_snd,
      coefficientBaseChangeSchemeIso_snd, ← Category.assoc, hU.isoPullback_hom_snd]

/-- The two projection formulas identify the local map with the original
change of coefficients. The source and target paths may subsequently be
taken along this actual commuting square. -/
theorem liftedOpen_projectionSquare
    {D S T X Y X' Y' U V XL YL : Scheme}
    (g : Y ⟶ S) (b : T ⟶ S) (c : D ⟶ T)
    (x' : X' ⟶ T) (y' : Y' ⟶ T) (px : X' ⟶ X) (py : Y' ⟶ Y)
    (hY : IsPullback y' py b g)
    (x : U ⟶ D) (y : V ⟶ D) (P : U ⟶ X') (Q : V ⟶ Y')
    (a : U ⟶ XL) (d : V ⟶ YL) (l : XL ⟶ X) (m : YL ⟶ Y)
    (F : X ⟶ Y) (F' : X' ⟶ Y') (I : XL ⟶ YL) (v : U ⟶ V)
    (hF₁ : F' ≫ y' = x') (hF₂ : F' ≫ py = px ≫ F)
    (hP₁ : P ≫ x' = x ≫ c) (hQ₁ : Q ≫ y' = y ≫ c) (hv₁ : v ≫ y = x)
    (hP₂ : P ≫ px = a ≫ l) (hQ₂ : Q ≫ py = d ≫ m)
    (hI : I ≫ m = l ≫ F) (hv₂ : v ≫ d = a ≫ I) :
    P ≫ F' = v ≫ Q := by
  apply hY.hom_ext
  · calc
      (P ≫ F') ≫ y' = x ≫ c := by rw [Category.assoc, hF₁, hP₁]
      _ = (v ≫ Q) ≫ y' := by rw [Category.assoc, hQ₁, ← Category.assoc, hv₁]
  · calc
      (P ≫ F') ≫ py = (a ≫ l) ≫ F := by
        rw [Category.assoc, hF₂, ← Category.assoc, hP₂]
      _ = (a ≫ I) ≫ m := by rw [Category.assoc, Category.assoc, hI]
      _ = (v ≫ Q) ≫ py := by
        rw [Category.assoc v Q, hQ₂, ← Category.assoc, hv₂]

end AnabelianGeometry.WeightFiltration
