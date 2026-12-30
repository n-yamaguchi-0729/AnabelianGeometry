/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiftedMarkedOpenProjection
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueBoundaryMarkEquiv
public import Nyll.SchemeTheory.Morphisms.MarkedAffineSectionEvaluation

/-! # The lifted open isomorphism on the actual chosen-place fibres -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.TwoAffineOpenCover
open EtaleFundamentalGroups
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

/-- The integral affine marking equation, expressed by evaluation at the
actual sections, is the equality of their global-sections maps. -/
theorem appTop_comp_eq_of_affineMarkingEvaluation
    {A : Type} [CommRing A] {U V : Scheme}
    (f : U ⟶ Spec (.of A)) (g : V ⟶ Spec (.of A))
    (m : Spec (.of A) ⟶ U) (n : Spec (.of A) ⟶ V)
    (hm : m ≫ f = 𝟙 _) (hn : n ≫ g = 𝟙 _)
    (E : Γ(V, ⊤) →+* Γ(U, ⊤))
    (h : ∀ z : Γ(V, ⊤),
      affineMarkedSectionEvaluation f m hm ⊤ (m.opens_le_preimage_top ⊤) (E z) =
        affineMarkedSectionEvaluation g n hn ⊤ (n.opens_le_preimage_top ⊤) z) :
    m.appTop.hom.comp E = n.appTop.hom := by
  apply RingHom.ext
  intro z
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).hom).injective
  have hz := h z
  rw [affineMarkedSectionEvaluation_apply, affineMarkedSectionEvaluation_apply,
    Scheme.Hom.appLE_top_eq_appTop, Scheme.Hom.appLE_top_eq_appTop] at hz
  exact hz

/-- On the actual chart square, the map of ambient sections restricted to
the chart agrees with the map of its global sections. This applies both
to specialization and to the isomorphism reconstructed over the residue field. -/
theorem appLE_comp_chartGlobalSections
    {U V X Y : Scheme} (a : U ⟶ X) (b : V ⟶ Y) (f : U ⟶ V) (g : X ⟶ Y)
    (hSquare : f ≫ b = a ≫ g)
    (O : X.Opens) (T : Y.Opens)
    (ha : ⊤ ≤ a ⁻¹ᵁ O) (hb : ⊤ ≤ b ⁻¹ᵁ T) (hg : O ≤ g ⁻¹ᵁ T) :
    g.appLE T O hg ≫ a.appLE O ⊤ ha = b.appLE T ⊤ hb ≫ f.appTop := by
  rw [← Scheme.Hom.appLE_top_eq_appTop f, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact Scheme.Hom.appLE_congr_hom hSquare.symm T ⊤ _ _

/-- The ambient chart algebra used in the marked equations is canonically
identified with the global sections of the selected chart scheme. -/
theorem exists_chartGlobalSectionsAlgEquiv
    {A : Type} [CommRing A] {X U : Scheme}
    (c : X ⟶ Spec (.of A)) (a : U ⟶ X) [IsOpenImmersion a]
    (O : X.Opens) (hO : O = a ''ᵁ ⊤) :
    let _ : Algebra A Γ(X, O) := algebraOfHom c O
    let _ : Algebra A Γ(U, ⊤) :=
      ((a ≫ c).appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom).toAlgebra
    ∃ E : Γ(X, O) ≃ₐ[A] Γ(U, ⊤),
      ∀ z, E z = a.appLE O ⊤ (by rw [hO, a.preimage_image_eq]) z := by
  subst O
  intro algX algU
  let O := a ''ᵁ ⊤
  have hO : ⊤ ≤ a ⁻¹ᵁ O := (a.preimage_image_eq ⊤).ge
  let E := (a.appIso ⊤).commRingCatIsoToRingEquiv
  have hE (z : Γ(X, O)) : E z = a.appLE O ⊤ hO z :=
    congrArg (fun q : Γ(X, O) ⟶ Γ(U, ⊤) => q z) (a.appIso_hom' ⊤)
  refine ⟨AlgEquiv.ofCommutes E fun x => ?_, hE⟩
  change E (c.appLE ⊤ O (c.opens_le_preimage_top O) ((Scheme.ΓSpecIso (.of A)).inv x)) =
    (a ≫ c).appTop ((Scheme.ΓSpecIso (.of A)).inv x)
  rw [hE]
  have hComp := (Scheme.Hom.appLE_comp_appLE a c ⊤ O ⊤ (c.opens_le_preimage_top O) hO).trans
    (Scheme.Hom.appLE_top_eq_appTop (a ≫ c))
  exact congrArg (fun q : Γ(Spec (.of A), ⊤) ⟶ Γ(U, ⊤) =>
    q ((Scheme.ΓSpecIso (.of A)).inv x)) hComp

/-- The prime-residue compactification and open isomorphisms choose one
boundary permutation. On the corresponding single-pole charts the
restricted isomorphism is compatible with that same open isomorphism. -/
theorem exists_residueSinglePoleChartIso_for_boundaryPermutation
    {k : Type} [Field k] {C D X Y U : Scheme} {M N : Type}
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k)) (j : X ⟶ C) (i : Y ⟶ D)
    (m : M → (Spec (.of k) ⟶ C)) (n : N → (Spec (.of k) ⟶ D))
    (hm : ∀ t, m t ≫ c = 𝟙 _) (hn : ∀ t, n t ≫ d = 𝟙 _)
    (hmInj : Function.Injective (fun t => m t (IsLocalRing.closedPoint k)))
    (hnInj : Function.Injective (fun t => n t (IsLocalRing.closedPoint k)))
    (hX : (Set.range j)ᶜ = ⋃ t, Set.range (m t))
    (hY : (Set.range i)ᶜ = ⋃ t, Set.range (n t))
    (P : C ≅ D) (F : X ≅ Y) (hP : P.hom ≫ d = c) (hF : F.hom ≫ i = j ≫ P.hom)
    (pole : M) (u : U ⟶ C) [IsOpenImmersion u] (a : X ⟶ U)
    (ha : a ≫ u = j) (hU : (Set.range u)ᶜ = Set.range (m pole))
    (V : N → Scheme) (v : ∀ t, V t ⟶ D) [∀ t, IsOpenImmersion (v t)]
    (b : ∀ t, Y ⟶ V t) (hb : ∀ t, b t ≫ v t = i)
    (hV : ∀ t, (Set.range (v t))ᶜ = Set.range (n t)) :
    ∃ (ν : M ≃ N) (E : U ≅ V (ν pole)),
      (∀ t, m t ≫ P.hom = n (ν t)) ∧
      E.hom ≫ v (ν pole) = u ≫ P.hom ∧
      E.hom ≫ (v (ν pole) ≫ d) = u ≫ c ∧
      F.hom ≫ b (ν pole) = a ≫ E.hom := by
  obtain ⟨ν, hν⟩ := exists_markEquiv_of_splitBoundaryIso
    c d j i P F hP hF m n hm hn hmInj hnInj hX hY
  have hChart : F.hom ≫ b (ν pole) ≫ v (ν pole) = a ≫ u ≫ P.hom := by
    rw [hb, ← Category.assoc a, ha]
    exact hF
  obtain ⟨E, hE, hBase, hOpen⟩ := exists_singlePoleChartIso_of_markedResidueIso
    c d P F hP u (v (ν pole)) a (b (ν pole)) hChart (m pole) (n (ν pole)) (hν pole)
    hU (hV (ν pole))
  exact ⟨ν, E, hν, hE, hBase, hOpen⟩

/-- Base change the lift over the chosen valuation ring to the split field
and the completed model. Its two actual comparison squares are determined
by the projections already retained by the marked model construction. -/
theorem exists_liftedPlaceOpenIsoSquares
    {A R F K L k κ X Y Xf Yf Q₁ Q₂ W₁ W₂ : Scheme}
    (f : X ⟶ A) (g : Y ⟶ A) (b : R ⟶ A)
    (η : F ⟶ A) (δ : K ⟶ F) (γ : L ⟶ K) (ρ : L ⟶ R)
    (s : k ⟶ A) (r : κ ⟶ R) (β : κ ⟶ k)
    (I : X ≅ Y) (hI : I.hom ≫ g = f)
    (fF : Xf ⟶ F) (gF : Yf ⟶ F) (pF : Xf ⟶ X) (qF : Yf ⟶ Y)
    (hXF : IsPullback fF pF η f) (hYF : IsPullback gF qF η g)
    (fR : Q₁ ⟶ R) (gR : Q₂ ⟶ R) (a : Q₁ ⟶ X) (a' : Q₂ ⟶ Y)
    (hXR : IsPullback fR a b f) (hYR : IsPullback gR a' b g)
    (w : W₁ ⟶ L) (w' : W₂ ⟶ L) (aη : W₁ ⟶ Q₁) (aη' : W₂ ⟶ Q₂)
    (hW₁ : IsPullback w aη ρ fR) (hW₂ : IsPullback w' aη' ρ gR)
    (P : W₁ ⟶ pullback δ fF) (Q : W₂ ⟶ pullback δ gF)
    (hP : IsPullback w P γ (pullback.fst δ fF)) (hQ : IsPullback w' Q γ (pullback.fst δ gF))
    (hP' : P ≫ pullback.snd δ fF ≫ pF = aη ≫ a)
    (hQ' : Q ≫ pullback.snd δ gF ≫ qF = aη' ≫ a')
    (Fs : pullback s f ≅ pullback s g)
    (hFs : coefficientBaseChangeSchemeIso s f g I hI = Fs)
    (fₛ : pullback s f ⟶ k) (gₛ : pullback s g ⟶ k)
    (hfₛ : fₛ = pullback.fst s f) (hgₛ : gₛ = pullback.fst s g)
    (J₁ : pullback r fR ≅ pullback β fₛ) (J₂ : pullback r gR ≅ pullback β gₛ)
    (hJ₁ : J₁.hom ≫ pullback.fst β fₛ = pullback.fst r fR)
    (hJ₂ : J₂.hom ≫ pullback.fst β gₛ = pullback.fst r gR)
    (hJ₁' : J₁.hom ≫ pullback.snd β fₛ ≫ pullback.snd s f = pullback.snd r fR ≫ a)
    (hJ₂' : J₂.hom ≫ pullback.snd β gₛ ≫ pullback.snd s g = pullback.snd r gR ≫ a') :
    let hₛ : Fs.hom ≫ gₛ = fₛ := by
      rw [hgₛ, hfₛ, ← hFs]
      exact coefficientBaseChangeSchemeIso_fst s f g I hI
    ∃ (IF : Xf ≅ Yf) (hIF : IF.hom ≫ gF = fF)
      (IR : Q₁ ≅ Q₂) (hIR : IR.hom ≫ gR = fR) (Iη : W₁ ≅ W₂),
      IF.hom ≫ qF = pF ≫ I.hom ∧ IR.hom ≫ a' = a ≫ I.hom ∧
      Iη.hom ≫ aη' = aη ≫ IR.hom ∧
      P ≫ (coefficientBaseChangeSchemeIso δ fF gF IF hIF).hom = Iη.hom ≫ Q ∧
      J₁.hom ≫ (coefficientBaseChangeSchemeIso β fₛ gₛ Fs hₛ).hom =
        (coefficientBaseChangeSchemeIso r fR gR IR hIR).hom ≫ J₂.hom := by
  intro hₛ
  obtain ⟨IF, hIF, hIFp⟩ := exists_isomorphism_over_cartesian_baseChange
    f g η I hI fF gF pF qF hXF hYF
  obtain ⟨IR, hIR, hIRp⟩ := exists_isomorphism_over_cartesian_baseChange
    f g b I hI fR gR a a' hXR hYR
  obtain ⟨Iη, hIηw, hIηa⟩ := exists_isomorphism_over_cartesian_baseChange
    fR gR ρ IR hIR w w' aη aη' hW₁ hW₂
  let IK := coefficientBaseChangeSchemeIso δ fF gF IF hIF
  let Is := coefficientBaseChangeSchemeIso r fR gR IR hIR
  let Iκ := coefficientBaseChangeSchemeIso β fₛ gₛ Fs hₛ
  let pK := pullback.snd δ fF ≫ pF
  let qK := pullback.snd δ gF ≫ qF
  have hYK : IsPullback (pullback.fst δ gF) qK (δ ≫ η) g :=
    (IsPullback.of_hasPullback δ gF).paste_vert hYF
  have hIK₁ := coefficientBaseChangeSchemeIso_fst δ fF gF IF hIF
  have hIK₂ : IK.hom ≫ qK = pK ≫ I.hom := by
    change IK.hom ≫ pullback.snd δ gF ≫ qF = (pullback.snd δ fF ≫ pF) ≫ I.hom
    rw [← Category.assoc, coefficientBaseChangeSchemeIso_snd, Category.assoc, hIFp,
      Category.assoc]
  have hGeneric : P ≫ IK.hom = Iη.hom ≫ Q :=
    liftedOpen_projectionSquare g (δ ≫ η) γ
      (pullback.fst δ fF) (pullback.fst δ gF) pK qK hYK
      w w' P Q aη aη' a a' I.hom IK.hom IR.hom Iη.hom
      hIK₁ hIK₂ hP.w.symm hQ.w.symm hIηw hP' hQ' hIRp hIηa
  have hYs : IsPullback gₛ (pullback.snd s g) s g := by
    rw [hgₛ]
    exact IsPullback.of_hasPullback s g
  let pκ := pullback.snd β fₛ ≫ pullback.snd s f
  let qκ := pullback.snd β gₛ ≫ pullback.snd s g
  have hYκ : IsPullback (pullback.fst β gₛ) qκ (β ≫ s) g :=
    (IsPullback.of_hasPullback β gₛ).paste_vert hYs
  have hIκ₁ := coefficientBaseChangeSchemeIso_fst β fₛ gₛ Fs hₛ
  have hIκ₂ : Iκ.hom ≫ qκ = pκ ≫ I.hom := by
    change Iκ.hom ≫ pullback.snd β gₛ ≫ pullback.snd s g =
      (pullback.snd β fₛ ≫ pullback.snd s f) ≫ I.hom
    rw [← Category.assoc, coefficientBaseChangeSchemeIso_snd, Category.assoc, ← hFs,
      coefficientBaseChangeSchemeIso_snd, Category.assoc]
  have hIsw := coefficientBaseChangeSchemeIso_fst r fR gR IR hIR
  have hIsa := coefficientBaseChangeSchemeIso_snd r fR gR IR hIR
  have hClosed : J₁.hom ≫ Iκ.hom = Is.hom ≫ J₂.hom :=
    liftedOpen_projectionSquare g (β ≫ s) (𝟙 κ)
      (pullback.fst β fₛ) (pullback.fst β gₛ) pκ qκ hYκ
      (pullback.fst r fR) (pullback.fst r gR) J₁.hom J₂.hom
      (pullback.snd r fR) (pullback.snd r gR) a a' I.hom Iκ.hom IR.hom Is.hom
      hIκ₁ hIκ₂ (hJ₁.trans (Category.comp_id _).symm) (hJ₂.trans (Category.comp_id _).symm)
      hIsw hJ₁' hJ₂' hIRp hIsa
  exact ⟨IF, hIF, IR, hIR, Iη, hIFp, hIRp, hIηa, hGeneric, hClosed⟩

/-- Apply the integral solution of the marked affine equations at the same
place to the prime-field residue isomorphism. The resulting split-field
isomorphism and the relative one have the prescribed geometric comparisons. -/
theorem exists_liftedPlaceOpenIsoSquares_of_residueRingLift
    {A k : Type} [CommRing A] [Field k]
    {R F K L κ U V X Y Xf Yf Q₁ Q₂ W₁ W₂ : Scheme}
    [IsAffine U] [IsAffine V]
    (c : U ⟶ Spec (.of A)) (d : V ⟶ Spec (.of A))
    (j : X ⟶ U) (i : Y ⟶ V) [IsOpenImmersion j] [IsOpenImmersion i]
    (f : X ⟶ Spec (.of A)) (g : Y ⟶ Spec (.of A))
    (hf : f = j ≫ c) (hg : g = i ≫ d)
    (b : R ⟶ Spec (.of A)) (η : F ⟶ Spec (.of A)) (δ : K ⟶ F) (γ : L ⟶ K) (ρ : L ⟶ R)
    (s : Spec (.of k) ⟶ Spec (.of A)) (r : κ ⟶ R) (β : κ ⟶ Spec (.of k)) :
    ∀ (fF : Xf ⟶ F) (gF : Yf ⟶ F) (pF : Xf ⟶ X) (qF : Yf ⟶ Y),
    IsPullback fF pF η f → IsPullback gF qF η g →
    ∀ (fR : Q₁ ⟶ R) (gR : Q₂ ⟶ R) (a : Q₁ ⟶ X) (a' : Q₂ ⟶ Y),
    IsPullback fR a b f → IsPullback gR a' b g →
    ∀ (w : W₁ ⟶ L) (w' : W₂ ⟶ L) (aη : W₁ ⟶ Q₁) (aη' : W₂ ⟶ Q₂),
    IsPullback w aη ρ fR → IsPullback w' aη' ρ gR →
    ∀ (P : W₁ ⟶ pullback δ fF) (Q : W₂ ⟶ pullback δ gF),
    IsPullback w P γ (pullback.fst δ fF) → IsPullback w' Q γ (pullback.fst δ gF) →
    P ≫ pullback.snd δ fF ≫ pF = aη ≫ a →
    Q ≫ pullback.snd δ gF ≫ qF = aη' ≫ a' →
    ∀ (jₛ : pullback s f ⟶ pullback s c) (iₛ : pullback s g ⟶ pullback s d),
    jₛ ≫ pullback.fst s c = pullback.fst s f →
    iₛ ≫ pullback.fst s d = pullback.fst s g →
    jₛ ≫ pullback.snd s c = pullback.snd s f ≫ j →
    iₛ ≫ pullback.snd s d = pullback.snd s g ≫ i →
    ∀ (Es : pullback s c ≅ pullback s d) (Fs : pullback s f ≅ pullback s g),
    Fs.hom ≫ pullback.fst s g = pullback.fst s f →
    Fs.hom ≫ iₛ = jₛ ≫ Es.hom →
    ∀ (fₛ : pullback s f ⟶ Spec (.of k)) (gₛ : pullback s g ⟶ Spec (.of k)),
    fₛ = pullback.fst s f → gₛ = pullback.fst s g →
    ∀ (J₁ : pullback r fR ≅ pullback β fₛ) (J₂ : pullback r gR ≅ pullback β gₛ),
    J₁.hom ≫ pullback.fst β fₛ = pullback.fst r fR →
    J₂.hom ≫ pullback.fst β gₛ = pullback.fst r gR →
    J₁.hom ≫ pullback.snd β fₛ ≫ pullback.snd s f = pullback.snd r fR ≫ a →
    J₂.hom ≫ pullback.snd β gₛ ≫ pullback.snd s g = pullback.snd r gR ≫ a' →
    ∀ {M : Type} (m : M → (Spec (.of A) ⟶ U)) (n : M → (Spec (.of A) ⟶ V)),
    (Set.range j)ᶜ = ⋃ t, Set.range (m t) →
    (Set.range i)ᶜ = ⋃ t, Set.range (n t) →
    let _ : Algebra A Γ(U, ⊤) :=
      (c.appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom).toAlgebra
    let _ : Algebra A Γ(V, ⊤) :=
      (d.appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom).toAlgebra
    ∀ E : Γ(V, ⊤) ≃ₐ[A] Γ(U, ⊤),
      (pullback.snd s c).appTop.hom.comp E.toRingHom =
        Es.hom.appTop.hom.comp (pullback.snd s d).appTop.hom →
      (∀ z, (m z).appTop.hom.comp E.toRingHom = (n z).appTop.hom) →
    ∀ hₛ : Fs.hom ≫ gₛ = fₛ,
    ∃ (IF : Xf ≅ Yf) (hIF : IF.hom ≫ gF = fF)
      (IR : Q₁ ≅ Q₂) (hIR : IR.hom ≫ gR = fR) (Iη : W₁ ≅ W₂),
      Iη.hom ≫ aη' = aη ≫ IR.hom ∧
      P ≫ (coefficientBaseChangeSchemeIso δ fF gF IF hIF).hom = Iη.hom ≫ Q ∧
      J₁.hom ≫ (coefficientBaseChangeSchemeIso β fₛ gₛ Fs hₛ).hom =
        (coefficientBaseChangeSchemeIso r fR gR IR hIR).hom ≫ J₂.hom := by
  subst f
  subst g
  intro fF gF pF qF hXF hYF fR gR a a' hXR hYR w w' aη aη' hW₁ hW₂
    P Q hP hQ hP' hQ' jₛ iₛ hj₁ hi₁ hj₂ hi₂ Es Fs hFs hChart
    fₛ gₛ hfₛ hgₛ J₁ J₂ hJ₁ hJ₂ hJ₁' hJ₂'
    M m n hM hN algU algV E hE hMarks hₛ
  have hj : jₛ = coefficientModelMap s c j :=
    pullback.hom_ext (hj₁.trans (pullback.lift_fst _ _ _).symm)
      (hj₂.trans (pullback.lift_snd _ _ _).symm)
  have hi : iₛ = coefficientModelMap s d i :=
    pullback.hom_ext (hi₁.trans (pullback.lift_fst _ _ _).symm)
      (hi₂.trans (pullback.lift_snd _ _ _).symm)
  rw [hj, hi] at hChart
  obtain ⟨I, hI, hIRed⟩ := exists_markedOpenIso_lifting_residue
    c d s j i Es Fs hFs hChart m n hM hN E hE hMarks
  obtain ⟨IF, hIF, IR, hIR, Iη, _, _, hIη, hGen, hClosed⟩ :=
    exists_liftedPlaceOpenIsoSquares (j ≫ c) (i ≫ d) b η δ γ ρ s r β I hI
      fF gF pF qF hXF hYF fR gR a a' hXR hYR w w' aη aη' hW₁ hW₂ P Q hP hQ hP' hQ'
      Fs hIRed fₛ gₛ hfₛ hgₛ J₁ J₂ hJ₁ hJ₂ hJ₁' hJ₂'
  exact ⟨IF, hIF, IR, hIR, Iη, hIη, hGen, hClosed⟩

end AnabelianGeometry.WeightFiltration
