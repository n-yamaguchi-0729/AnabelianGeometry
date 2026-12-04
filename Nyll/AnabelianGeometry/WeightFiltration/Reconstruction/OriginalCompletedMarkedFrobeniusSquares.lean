/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedMarkedResidueSquare
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalDescendedOpenProjection
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FinitePlaceCompleteValuationModel

/-! # Compatible Frobenius and inertia squares of the marked fibres -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups IsLocalRing
open EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

/-- The two Frobenius comparisons use the same actual marked model over the
complete valuation ring, including its proper closed-fibre comparison. -/
theorem exists_originalCompletedMarkedFrobeniusSquares
    {A R E L k : Type} [CommRing A] [CommRing R] [IsLocalRing A] [IsLocalRing R]
    [Field E] [Field L] [Field k] [Algebra R E] [Algebra E L] [Algebra R L]
    [IsScalarTower R E L] [Algebra k (ResidueField R)]
    (i : A →+* R) [IsLocalHom i] (e : ResidueField A ≃+* k)
    (he : (algebraMap k (ResidueField R)).comp e.toRingHom = ResidueField.map i)
    (t : R ≃+* R) (τ : E ≃+* E) (α : L ≃+* L)
    (ht : t.toRingHom.comp i = i)
    (hτ : τ.toRingHom.comp (algebraMap R E) = (algebraMap R E).comp t.toRingHom)
    (hα : α.toRingHom.comp (algebraMap E L) = (algebraMap E L).comp τ.toRingHom)
    (σ : Gal(ResidueField R/k)) (hσ : σ.toRingEquiv = ResidueField.mapEquiv t)
    {C : Scheme} (c : C ⟶ Spec (.of A)) (I : C.IdealSheafData) :
    let b := Spec.map (CommRingCat.ofHom i)
    let s := Spec.map (CommRingCat.ofHom (e.toRingHom.comp (residue A)))
    let β := Spec.algebraMap k (ResidueField R)
    let u := Spec.map (CommRingCat.ofHom (residue R))
    let D := pullback c b
    let p := pullback.fst c b
    let d := pullback.snd c b
    let Q := (I.comap p).supportComplement
    let q := Q.ι ≫ d
    let bRE := Spec.algebraMap R E
    let bEL := Spec.algebraMap E L
    let bRL := Spec.algebraMap R L
    let cE := pullback.snd d bRE
    let iE := (pullbackSymmetry q bRE).hom ≫ coefficientModelMap bRE d Q.ι ≫
      (pullbackSymmetry bRE d).hom
    let Wη := pullback bEL (iE ≫ cE)
    let aη := pullback.snd bEL (iE ≫ cE) ≫ pullback.fst q bRE
    let bη := pullback.fst bEL (iE ≫ cE)
    let cₛ := pullback.fst s c
    let iₛ := coefficientModelMap s c I.supportComplement.ι
    let Vₛ := pullback u q
    let Wₛ := pullback β (iₛ ≫ cₛ)
    let jₛ := coefficientModelMap β cₛ iₛ ≫ (pullbackSymmetry β cₛ).hom
    let hRL : bRL = bEL ≫ bRE := by
      change Spec.map (CommRingCat.ofHom (algebraMap R L)) =
        Spec.map (CommRingCat.ofHom (algebraMap E L)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R E))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    ∃ (F : D ≅ D) (F₀ : (Q : Scheme) ≅ Q)
      (Fη : Wη ≅ Wη) (Fₛ : Vₛ ≅ Vₛ)
      (Jη : Wη ≅ pullback bRL q) (Jₛ : Vₛ ≅ Wₛ)
      (Eₛ : pullback cₛ β ≅ pullback d u) (a : (Q : Scheme) ⟶ (I.supportComplement : Scheme)),
      IsPullback q a b (I.supportComplement.ι ≫ c) ∧
      a ≫ I.supportComplement.ι = Q.ι ≫ p ∧
      Eₛ.hom ≫ pullback.snd d u = pullback.snd cₛ β ∧
      (Jₛ.hom ≫ jₛ) ≫ Eₛ.hom ≫ pullback.fst d u = pullback.snd u q ≫ Q.ι ∧
      Jη.hom ≫ pullback.snd bRL q = aη ∧
      aη ≫ Q.ι = descendedOpenEtaInclusion d bRE bRL hRL iE ≫ pullback.fst d bRL ∧
      F₀.hom ≫ Q.ι = Q.ι ≫ F.hom ∧ F₀.hom ≫ a = a ∧
      Fη.hom ≫ aη = aη ≫ F₀.hom ∧ Fη.hom ≫ bη = bη ≫ Spec.map (CommRingCat.ofHom α.toRingHom) ∧
      Fₛ.hom ≫ pullback.snd u q = pullback.snd u q ≫ F₀.hom ∧
      Fₛ.hom ≫ Jₛ.hom =
        Jₛ.hom ≫ (coefficientBaseChangeIso k (ResidueField R) (iₛ ≫ cₛ) σ).hom := by
  intro b s β u D p d Q q bRE bEL bRL cE iE Wη aη bη cₛ iₛ Vₛ Wₛ jₛ hRL
  obtain ⟨F, F₀, Fₛ, Eₛ, Jₛ, a, hQ, hQa, _, _, hF₀, hF₀q, hF₀a, hFₛ,
    hjV, hEₛ, _, hPair, hFJ⟩ := exists_originalCompletedMarkedResidueSquare i e he t ht σ hσ c I
  let T := Scheme.Spec.mapIso t.toCommRingCatIso.op
  let Tη := Scheme.Spec.mapIso α.toCommRingCatIso.op
  have hTη : Tη.hom ≫ bRL = bRL ≫ T.hom := by
    have hAlg : algebraMap R L = (algebraMap E L).comp (algebraMap R E) :=
      IsScalarTower.algebraMap_eq R E L
    have h := (completedDVR_fibreCoefficientSquares i (algebraMap R E) t τ α ht hτ hα).2.1
    change Spec.map (CommRingCat.ofHom α.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R L)) =
      Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ Spec.map (CommRingCat.ofHom t.toRingHom)
    rw [hAlg]
    exact h
  obtain ⟨Jη, Fη, hJη, _, hJηQ, hFη, hFηb⟩ :=
    exists_descendedOpenGeometricCoefficientIso d Q hRL T Tη hTη F₀ hF₀q
  have hEs : Eₛ.inv ≫ pullback.snd d u = pullback.snd cₛ β := by
    rw [← hEₛ, ← Category.assoc, Eₛ.inv_hom_id, Category.id_comp]
  have hJₛQ : (Jₛ.hom ≫ jₛ) ≫ Eₛ.inv ≫ pullback.fst d u = pullback.snd u q ≫ Q.ι := by
    have hh : Jₛ.hom ≫ jₛ =
        (coefficientModelMap u d Q.ι ≫ (pullbackSymmetry u d).hom) ≫ Eₛ.hom := hPair.symm
    rw [hh, Category.assoc, ← Category.assoc Eₛ.hom, Eₛ.hom_inv_id, Category.id_comp]
    exact hjV
  exact ⟨F, F₀, Fη, Fₛ, Jη, Jₛ, Eₛ.symm, a, hQ, hQa, hEs, hJₛQ, hJη, hJηQ,
    hF₀, hF₀a, hFη, hFηb, hFₛ, hFJ⟩

/-- The projection from the descended generic fibre intertwines both the
completed Frobenius and each compatible pair of inertia labels. -/
theorem exists_originalDescendedOpenProjection_with_coefficientActions
    {R E L k K : Type} [CommRing R] [Field E] [Field L] [Field k] [Field K]
    [Algebra R E] [Algebra E L] [Algebra R L] [IsScalarTower R E L]
    [Algebra k K] [Algebra K L]
    {C : Scheme} (c : C ⟶ Spec (.of R)) (Q : C.Opens)
    {B X Y : Scheme} (f : X ⟶ B) (b : Spec (.of R) ⟶ B) (a : (Q : Scheme) ⟶ X)
    (hQ : IsPullback (Q.ι ≫ c) a b f)
    (s : Spec (.of k) ⟶ B)
    (h : Spec.algebraMap R L ≫ b = Spec.algebraMap K L ≫ Spec.algebraMap k K ≫ s)
    (g : Y ⟶ Spec (.of k)) (p : Y ⟶ X) (hY : IsPullback g p s f) :
    let bRE := Spec.algebraMap R E
    let bEL := Spec.algebraMap E L
    let bKL := Spec.algebraMap K L
    let bFK := Spec.algebraMap k K
    let q := Q.ι ≫ c
    let cE := pullback.snd c bRE
    let iE := (pullbackSymmetry q bRE).hom ≫ coefficientModelMap bRE c Q.ι ≫
      (pullbackSymmetry bRE c).hom
    let gE := iE ≫ cE
    let W := pullback bEL gE
    let w := pullback.fst bEL gE
    let l := pullback.snd bEL gE ≫ pullback.fst q bRE
    let V := pullback bFK g
    ∃ P : W ⟶ V, IsPullback w P bKL (pullback.fst bFK g) ∧
      P ≫ pullback.snd bFK g ≫ p = l ≫ a ∧
      (∀ (α : L ≃+* L) (γ : Gal(K/k)),
        α.toRingHom.comp (algebraMap K L) = (algebraMap K L).comp γ.toRingHom →
        ∀ A : W ≅ W, A.hom ≫ w = w ≫ Spec.map (CommRingCat.ofHom α.toRingHom) →
          A.hom ≫ l ≫ a = l ≫ a →
          A.hom ≫ P = P ≫ (coefficientBaseChangeIso k K g γ).hom) ∧
      (∀ (τ : Gal(L/E)) (γ : Gal(K/k)),
        (∀ z : K, τ (algebraMap K L z) = algebraMap K L (γ z)) →
        (coefficientBaseChangeIso E L gE τ).hom ≫ P =
          P ≫ (coefficientBaseChangeIso k K g γ).hom) := by
  intro bRE bEL bKL bFK q cE iE gE W w l V
  obtain ⟨P, hP, hP₀, hAct⟩ :=
    exists_originalDescendedOpenProjection (E := E) c Q f b a hQ s bFK bKL h g p hY
  have hCoeff (α : L ≃+* L) (γ : Gal(K/k))
      (hαγ : α.toRingHom.comp (algebraMap K L) = (algebraMap K L).comp γ.toRingHom)
      (A : W ≅ W) (hA₁ : A.hom ≫ w = w ≫ Spec.map (CommRingCat.ofHom α.toRingHom))
      (hA₂ : A.hom ≫ l ≫ a = l ≫ a) :
      A.hom ≫ P = P ≫ (coefficientBaseChangeIso k K g γ).hom := by
    let S := Scheme.Spec.mapIso α.toCommRingCatIso.op
    let T := Scheme.Spec.mapIso γ.toRingEquiv.toCommRingCatIso.op
    have hT : T.hom ≫ bFK = bFK := by
      change Spec.map (CommRingCat.ofHom γ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k K)) =
          Spec.map (CommRingCat.ofHom (algebraMap k K))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun u : k →+* K => Spec.map (CommRingCat.ofHom u)) (RingHom.ext γ.commutes)
    have hST : S.hom ≫ bKL = bKL ≫ T.hom := by
      change Spec.map (CommRingCat.ofHom α.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K L)) =
        Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ Spec.map (CommRingCat.ofHom γ.toRingHom)
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hαγ]
    have hTg : (relativeCoefficientIso bFK g T hT).hom =
        (coefficientBaseChangeIso k K g γ).hom := by
      apply pullback.hom_ext
      · rw [relativeCoefficientIso_hom_fst, coefficientBaseChangeIso_hom_fst]
        rfl
      · rw [relativeCoefficientIso_hom_snd, coefficientBaseChangeIso_hom_snd]
    exact (hAct S T hT hST A hA₁ hA₂).trans (congrArg (P ≫ ·) hTg)
  refine ⟨P, hP, hP₀, hCoeff, ?_⟩
  intro τ γ hτ
  let A := coefficientBaseChangeIso E L gE τ
  have hA₁ : A.hom ≫ w = w ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) :=
    coefficientBaseChangeIso_hom_fst E L gE τ
  have hA₂ : A.hom ≫ l ≫ a = l ≫ a := by
    change A.hom ≫ (pullback.snd bEL gE ≫ pullback.fst q bRE) ≫ a = _
    have hAsnd : A.hom ≫ pullback.snd bEL gE = pullback.snd bEL gE :=
      coefficientBaseChangeIso_hom_snd E L gE τ
    simp only [Category.assoc]
    rw [← Category.assoc A.hom, hAsnd]
    exact (Category.assoc (pullback.snd bEL gE) (pullback.fst q bRE) a).symm
  exact hCoeff τ.toRingEquiv γ (RingHom.ext hτ) A hA₁ hA₂

end AnabelianGeometry.WeightFiltration
