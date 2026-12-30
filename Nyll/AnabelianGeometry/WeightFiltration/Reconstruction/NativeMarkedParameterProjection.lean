/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ChosenPlaceMarkedResidueSections
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ChosenPlaceResidueChartFactor
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiftedChartGlobalSectionComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NativeMarkedOpenLiftAtPlace
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.RelativeMarkedChartPole

/-! # The original marked open projection of the lifted parameter -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry EtaleFundamentalGroups
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

private theorem residuePoleComplement_eq_chartImage
    {k : Type} [Field k] {X U : Scheme} (c : X ⟶ Spec (.of k)) [IsSeparated c]
    (m : Spec (.of k) ⟶ X) (hm : m ≫ c = 𝟙 _) (q : U ⟶ X) [IsOpenImmersion q]
    (hPole : (Set.range q)ᶜ = Set.range m) (N : ℕ) (hN : N ≠ 0) :
    (m.ker ^ N).supportComplement = q ''ᵁ ⊤ := by
  let : IsClosedImmersion m := isClosedImmersion_of_comp_eq_id c m hm
  apply SetLike.coe_injective
  have hq : ((q ''ᵁ ⊤ : X.Opens) : Set X) = Set.range q := by
    rw [q.image_top_eq_opensRange]
    rfl
  change ((m.ker ^ N).support : Set X)ᶜ = ((q ''ᵁ ⊤ : X.Opens) : Set X)
  rw [hq, Scheme.IdealSheafData.support_pow _ N hN, Scheme.Hom.support_ker,
    m.isClosedEmbedding.isClosed_range.closure_eq, ← hPole, compl_compl]

/-- The lifted affine parameter gives the original marked open lift. Its
second projection is the same residue map used to match the boundary. -/
theorem exists_nativeMarkedOpenIso_projection_of_markedSectionEquations
    {A k : Type} [CommRing A] [Field k] {C D X Y U V : Scheme} [IsAffine U] [IsAffine V]
    (s : Spec (.of k) ⟶ Spec (.of A)) (c : C ⟶ Spec (.of A)) (d : D ⟶ Spec (.of A))
    (j : X ⟶ C) (i : Y ⟶ D) (q : U ⟶ C) (q' : V ⟶ D)
    (a : X ⟶ U) (b : Y ⟶ V)
    [IsOpenImmersion q] [IsOpenImmersion q'] [IsOpenImmersion a] [IsOpenImmersion b]
    (ha : a ≫ q = j) (hb : b ≫ q' = i)
    [IsSeparated (pullback.fst s c)] [IsSeparated (pullback.fst s d)]
    (m₀ : Spec (.of A) ⟶ C) (n₀ : Spec (.of A) ⟶ D)
    (hm₀ : m₀ ≫ c = 𝟙 _) (hn₀ : n₀ ≫ d = 𝟙 _)
    (hPole₁ : (Set.range q)ᶜ = Set.range m₀) (hPole₂ : (Set.range q')ᶜ = Set.range n₀)
    {M : Type} (m : M → (Spec (.of A) ⟶ U)) (n : M → (Spec (.of A) ⟶ V))
    (hm : ∀ t, (m t ≫ q) ≫ c = 𝟙 _) (hn : ∀ t, (n t ≫ q') ≫ d = 𝟙 _)
    (hM : (Set.range a)ᶜ = ⋃ t, Set.range (m t)) (hN : (Set.range b)ᶜ = ⋃ t, Set.range (n t))
    (T : pullback s c ≅ pullback s d)
    (H : pullback s (j ≫ c) ≅ pullback s (i ≫ d))
    (hT : T.hom ≫ pullback.fst s d = pullback.fst s c)
    (hOpen : H.hom ≫ coefficientModelMap s d i = coefficientModelMap s c j ≫ T.hom)
    (hMatch : chosenPlaceResidueSection s c m₀ hm₀ ≫ T.hom =
      chosenPlaceResidueSection s d n₀ hn₀) (N : ℕ) (hDegree : N ≠ 0)
    (O : C.Opens) (W : D.Opens) (hO : O = q ''ᵁ ⊤) (hW : W = q' ''ᵁ ⊤) :
    let f := j ≫ c
    let g := i ≫ d
    let mₛ := chosenPlaceResidueSection s c m₀ hm₀
    let nₛ := chosenPlaceResidueSection s d n₀ hn₀
    let Oₛ := (mₛ.ker ^ N).supportComplement
    let Wₛ := (nₛ.ker ^ N).supportComplement
    let _ : Algebra A Γ(C, O) := algebraOfHom c O
    let _ : Algebra A Γ(D, W) := algebraOfHom d W
    ∀ (hP : Oₛ ≤ (pullback.snd s c) ⁻¹ᵁ O) (hQ : Wₛ ≤ (pullback.snd s d) ⁻¹ᵁ W)
      (hT' : Oₛ ≤ T.hom ⁻¹ᵁ Wₛ)
      (hmO : ∀ t, ⊤ ≤ (m t ≫ q) ⁻¹ᵁ O) (hnW : ∀ t, ⊤ ≤ (n t ≫ q') ⁻¹ᵁ W)
      (E : Γ(D, W) ≃ₐ[A] Γ(C, O)),
      (∀ z, (pullback.snd s c).appLE O Oₛ hP (E z) =
        T.hom.appLE Wₛ Oₛ hT' ((pullback.snd s d).appLE W Wₛ hQ z)) →
      (∀ t z, affineMarkedSectionEvaluation c (m t ≫ q) (hm t) O (hmO t) (E z) =
        affineMarkedSectionEvaluation d (n t ≫ q') (hn t) W (hnW t) z) →
    ∃ (J : X ≅ Y) (_hJ : J.hom ≫ g = f),
      H.hom ≫ pullback.snd s g = pullback.snd s f ≫ J.hom := by
  intro f g mₛ nₛ Oₛ Wₛ algC algD hP hQ hT' hmO hnW E hReduction hMarks
  let cU := q ≫ c
  let dV := q' ≫ d
  have haBase : a ≫ cU = f := by rw [← Category.assoc a, ha]
  have hbBase : b ≫ dV = g := by rw [← Category.assoc b, hb]
  obtain ⟨qₛ, aₛ, hq₁, hq₂, hqCart, ha₁, ha₂, haₛ⟩ :=
    chosenMarkedOpen_residueChartFactor s c cU j q a rfl ha haBase
  obtain ⟨qₛ', bₛ, hq₁', hq₂', hqCart', hb₁, hb₂, hbₛ⟩ :=
    chosenMarkedOpen_residueChartFactor s d dV i q' b rfl hb hbBase
  let : IsOpenImmersion qₛ := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    hqCart.flip inferInstance
  let : IsOpenImmersion qₛ' := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    hqCart'.flip inferInstance
  have hmₛ := chosenPlaceResidueSection_projections s c m₀ hm₀
  have hnₛ := chosenPlaceResidueSection_projections s d n₀ hn₀
  have hPole₁ₛ := markedChart_complement_eq_actualPole_of_pullback c s
    (pullback.snd s c) (pullback.fst s c) (IsPullback.of_hasPullback s c).flip
    q qₛ (pullback.snd s cU) hqCart m₀ hm₀ mₛ hmₛ.2.1 hmₛ.1 hPole₁
  have hPole₂ₛ := markedChart_complement_eq_actualPole_of_pullback d s
    (pullback.snd s d) (pullback.fst s d) (IsPullback.of_hasPullback s d).flip
    q' qₛ' (pullback.snd s dV) hqCart' n₀ hn₀ nₛ hnₛ.2.1 hnₛ.1 hPole₂
  have hOs : Oₛ = qₛ ''ᵁ ⊤ := residuePoleComplement_eq_chartImage
    (pullback.fst s c) mₛ hmₛ.1 qₛ hPole₁ₛ N hDegree
  have hWs : Wₛ = qₛ' ''ᵁ ⊤ := residuePoleComplement_eq_chartImage
    (pullback.fst s d) nₛ hnₛ.1 qₛ' hPole₂ₛ N hDegree
  have hChartSquare : H.hom ≫ bₛ ≫ qₛ' = aₛ ≫ qₛ ≫ T.hom := by
    rw [hbₛ, ← Category.assoc aₛ, haₛ]
    exact hOpen
  obtain ⟨Eₛ, hEₛ, _, hEOpen⟩ := exists_singlePoleChartIso_of_markedResidueIso
    (pullback.fst s c) (pullback.fst s d) T H hT qₛ qₛ' aₛ bₛ hChartSquare
    mₛ nₛ hMatch hPole₁ₛ hPole₂ₛ
  obtain ⟨E', hERed, hEMarks⟩ := exists_chartAlgEquiv_lifting_markedSectionEquations
    c d (pullback.fst s c) (pullback.fst s d) q q' qₛ qₛ'
    (pullback.snd s cU) (pullback.snd s dV) (pullback.snd s c) (pullback.snd s d)
    hq₂.symm hq₂'.symm T Eₛ hEₛ O W Oₛ Wₛ hO hW hOs hWs hP hQ hT'
    m n hm hn hmO hnW E hReduction hMarks
  have hfₛ : coefficientModelMap s c j ≫ pullback.fst s c = pullback.fst s f :=
    pullback.lift_fst _ _ _
  have hgₛ : coefficientModelMap s d i ≫ pullback.fst s d = pullback.fst s g :=
    pullback.lift_fst _ _ _
  have hH : H.hom ≫ pullback.fst s g = pullback.fst s f := by
    rw [← hgₛ, ← Category.assoc H.hom, hOpen, Category.assoc, hT, hfₛ]
  obtain ⟨J, hJ, hRed⟩ := exists_nativeMarkedOpenIso_lifting_residue
    cU dV a b f g haBase.symm hbBase.symm s aₛ bₛ ha₁ hb₁ ha₂ hb₂
    Eₛ H hH hEOpen m n hM hN E' hERed hEMarks
  refine ⟨J, hJ, ?_⟩
  rw [← hRed, coefficientBaseChangeSchemeIso_snd]

end AnabelianGeometry.WeightFiltration
