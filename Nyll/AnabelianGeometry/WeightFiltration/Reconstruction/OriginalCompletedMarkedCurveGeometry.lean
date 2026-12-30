/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedMarkedFrobeniusSquares
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedMarkedFibreGeometry
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitMarkedOpenModel

/-! # The completed marked curve and its original projections -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups IsLocalRing NeronModelInfra
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

/-- Disjoint section labels on the original base give disjoint ranges in
the integral proper model. -/
theorem originalMarkedSections_disjoint_ranges
    {A : Type} [CommRing A] {C : Scheme} (c : C ⟶ Spec (.of A))
    {T : Type} (m : T → (Spec (.of A) ⟶ C)) (hm : ∀ i, m i ≫ c = 𝟙 _)
    (hM : ∀ z : Spec (.of A), Function.Injective (fun i => m i z)) :
    ∀ i j, i ≠ j → Disjoint (Set.range (m i)) (Set.range (m j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hs (n : T) (z : Spec (.of A)) : c (m n z) = z :=
    congrArg (fun q : Spec (.of A) ⟶ Spec (.of A) => q z) (hm n)
  have h : y = x := (hs j y).symm.trans ((congrArg (fun x : C => c x) hy).trans (hs i x))
  subst y
  exact hij (hM x hy.symm)

/-- On the chosen completed valuation, the actual marked family and its
closed and generic opens have compatible projections to the original
coefficient fields. Both the Frobenius and each original/local inertia
pair act by the original coefficient maps. -/
theorem exists_originalCompletedMarkedCurveGeometry
    {A R F E K L k : Type} [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R]
    [Field F] [Field E] [Field K] [Field L] [Field k]
    [Algebra A F] [Algebra F K] [Algebra R E] [Algebra E L] [Algebra R L]
    [Algebra K L] [IsScalarTower R E L] [Algebra k (ResidueField R)]
    (b₀ : A →+* R) [IsLocalHom b₀] (e : ResidueField A ≃+* k)
    (he : (algebraMap k (ResidueField R)).comp e.toRingHom = ResidueField.map b₀)
    (t : R ≃+* R) (τ : E ≃+* E) (α : L ≃+* L)
    (ht : t.toRingHom.comp b₀ = b₀)
    (hτ : τ.toRingHom.comp (algebraMap R E) = (algebraMap R E).comp t.toRingHom)
    (hα : α.toRingHom.comp (algebraMap E L) = (algebraMap E L).comp τ.toRingHom)
    (σₛ : Gal(ResidueField R/k)) (hσₛ : σₛ.toRingEquiv = ResidueField.mapEquiv t)
    (σ : Gal(K/F))
    (hσ : α.toRingHom.comp (algebraMap K L) = (algebraMap K L).comp σ.toRingHom)
    (hη : Spec.algebraMap R L ≫ Spec.map (CommRingCat.ofHom b₀) =
      Spec.algebraMap K L ≫ Spec.algebraMap F K ≫ Spec.algebraMap A F)
    {C X : Scheme} (c : C ⟶ Spec (.of A)) (I : C.IdealSheafData)
    (g : X ⟶ Spec (.of F)) (u : X ⟶ (I.supportComplement : Scheme))
    (hu : IsPullback g u (Spec.algebraMap A F) (I.supportComplement.ι ≫ c)) :
    let b := Spec.map (CommRingCat.ofHom b₀)
    let s := Spec.map (CommRingCat.ofHom (e.toRingHom.comp (residue A)))
    let β := Spec.algebraMap k (ResidueField R)
    let r := Spec.map (CommRingCat.ofHom (residue R))
    let D := Limits.pullback c b
    let d := Limits.pullback.snd c b
    let Q := (I.comap (Limits.pullback.fst c b)).supportComplement
    let q := Q.ι ≫ d
    let bRE := Spec.algebraMap R E
    let bEL := Spec.algebraMap E L
    let bRL := Spec.algebraMap R L
    let cE := Limits.pullback.snd d bRE
    let iE := (pullbackSymmetry q bRE).hom ≫ coefficientModelMap bRE d Q.ι ≫
      (pullbackSymmetry bRE d).hom
    let Wη := Limits.pullback bEL (iE ≫ cE)
    let aη := Limits.pullback.snd bEL (iE ≫ cE) ≫ Limits.pullback.fst q bRE
    let wη := Limits.pullback.fst bEL (iE ≫ cE)
    let cₛ := Limits.pullback.fst s c
    let iₛ := coefficientModelMap s c I.supportComplement.ι
    let Vₛ := Limits.pullback r q
    let Wₛ := Limits.pullback β (iₛ ≫ cₛ)
    let jₛ := coefficientModelMap β cₛ iₛ ≫ (pullbackSymmetry β cₛ).hom
    let Xη := Limits.pullback (Spec.algebraMap F K) g
    let hRL : bRL = bEL ≫ bRE := by
      change Spec.map (CommRingCat.ofHom (algebraMap R L)) =
        Spec.map (CommRingCat.ofHom (algebraMap E L)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R E))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    ∃ (Ftot : D ≅ D) (F₀ : (Q : Scheme) ≅ Q) (Fη : Wη ≅ Wη) (Fₛ : Vₛ ≅ Vₛ)
      (Jη : Wη ≅ Limits.pullback bRL q) (Jₛ : Vₛ ≅ Wₛ)
      (Eₛ : Limits.pullback cₛ β ≅ Limits.pullback d r)
      (a : (Q : Scheme) ⟶ (I.supportComplement : Scheme)) (P : Wη ⟶ Xη),
      IsPullback q a b (I.supportComplement.ι ≫ c) ∧
      a ≫ I.supportComplement.ι = Q.ι ≫ Limits.pullback.fst c b ∧
      Eₛ.hom ≫ Limits.pullback.snd d r = Limits.pullback.snd cₛ β ∧
      (Jₛ.hom ≫ jₛ) ≫ Eₛ.hom ≫ Limits.pullback.fst d r =
        Limits.pullback.snd r q ≫ Q.ι ∧
      Jₛ.hom ≫ Limits.pullback.fst β (iₛ ≫ cₛ) = Limits.pullback.fst r q ∧
      Jₛ.hom ≫ Limits.pullback.snd β (iₛ ≫ cₛ) ≫
          Limits.pullback.snd s (I.supportComplement.ι ≫ c) = Limits.pullback.snd r q ≫ a ∧
      Jη.hom ≫ Limits.pullback.snd bRL q = aη ∧
      Jη.hom ≫ Limits.pullback.fst bRL q = wη ∧
      aη ≫ Q.ι = descendedOpenEtaInclusion d bRE bRL hRL iE ≫ Limits.pullback.fst d bRL ∧
      F₀.hom ≫ Q.ι = Q.ι ≫ Ftot.hom ∧ F₀.hom ≫ a = a ∧
      Fη.hom ≫ aη = aη ≫ F₀.hom ∧
      Fη.hom ≫ wη = wη ≫ Spec.map (CommRingCat.ofHom α.toRingHom) ∧
      Fₛ.hom ≫ Limits.pullback.snd r q = Limits.pullback.snd r q ≫ F₀.hom ∧
      Fₛ.hom ≫ Jₛ.hom =
        Jₛ.hom ≫ (coefficientBaseChangeIso k (ResidueField R) (iₛ ≫ cₛ) σₛ).hom ∧
      IsPullback wη P (Spec.algebraMap K L) (Limits.pullback.fst (Spec.algebraMap F K) g) ∧
      P ≫ Limits.pullback.snd (Spec.algebraMap F K) g ≫ u = aη ≫ a ∧
      Fη.hom ≫ P = P ≫ (coefficientBaseChangeIso F K g σ).hom ∧
      ∀ (ρ : Gal(L/E)) (γ : Gal(K/F)),
        (∀ z : K, ρ (algebraMap K L z) = algebraMap K L (γ z)) →
        (coefficientBaseChangeIso E L (iE ≫ cE) ρ).hom ≫ P =
          P ≫ (coefficientBaseChangeIso F K g γ).hom := by
  intro b s β r D d Q q bRE bEL bRL cE iE Wη aη wη cₛ iₛ Vₛ Wₛ jₛ Xη hRL
  obtain ⟨Ftot, F₀, Fₛ, _, Jold, a, hQ, ha, _, _, hF₀, hF₀q, hF₀a, hFₛ, hjV, _, hjold, _, hFJold⟩ :=
    exists_originalCompletedMarkedResidueSquare b₀ e he t ht σₛ hσₛ c I
  have hSq : r ≫ b = β ≫ s := completedDVR_residueSquare_of_residueMap b₀ e he
  have hD : IsPullback d (Limits.pullback.fst c b) b c := (IsPullback.of_hasPullback c b).flip
  obtain ⟨Es, Jₛ, hEs, _, hJₛ₁, hJₛ₂, hPair, hAct⟩ :=
    exists_closedMarkedPairIso_of_residueSquare c I.supportComplement.ι b d
      (Limits.pullback.fst c b) hD Q.ι a hQ ha.symm r s β hSq
  let S := Scheme.Spec.mapIso σₛ.toRingEquiv.toCommRingCatIso.op
  have hSβ : S.hom ≫ β = β := by
    change Spec.map (CommRingCat.ofHom σₛ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (ResidueField R))) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun f : k →+* ResidueField R => Spec.map (CommRingCat.ofHom f))
    exact RingHom.ext σₛ.commutes
  have hBaseAct : (relativeCoefficientIso β (iₛ ≫ cₛ) S hSβ).hom =
      (coefficientBaseChangeIso k (ResidueField R) (iₛ ≫ cₛ) σₛ).hom := by
    apply Limits.pullback.hom_ext
    · rw [relativeCoefficientIso_hom_fst, coefficientBaseChangeIso_hom_fst]
      rfl
    · rw [relativeCoefficientIso_hom_snd, coefficientBaseChangeIso_hom_snd]
  have hFₛCoeff : Fₛ.hom ≫ Limits.pullback.fst r q = Limits.pullback.fst r q ≫ S.hom := by
    calc
      _ = (Fₛ.hom ≫ Jold.hom) ≫ Limits.pullback.fst β (iₛ ≫ cₛ) := by
        rw [Category.assoc, hjold]
      _ = (Jold.hom ≫ (coefficientBaseChangeIso k (ResidueField R) (iₛ ≫ cₛ) σₛ).hom) ≫
          Limits.pullback.fst β (iₛ ≫ cₛ) := by rw [hFJold]
      _ = _ := by
        rw [Category.assoc, coefficientBaseChangeIso_hom_fst, ← Category.assoc, hjold]
        rfl
  have hFₛa : Fₛ.hom ≫ Limits.pullback.snd r q ≫ a = Limits.pullback.snd r q ≫ a := by
    rw [← Category.assoc, hFₛ, Category.assoc, hF₀a]
  have hFₛJ := hAct S hSβ Fₛ hFₛCoeff hFₛa
  rw [hBaseAct] at hFₛJ
  have hEs' : Es.inv ≫ Limits.pullback.snd d r = Limits.pullback.snd cₛ β := by
    rw [← hEs, ← Category.assoc, Es.inv_hom_id, Category.id_comp]
  have hClosed : (Jₛ.hom ≫ jₛ) ≫ Es.inv ≫ Limits.pullback.fst d r =
      Limits.pullback.snd r q ≫ Q.ι := by
    have hh : Jₛ.hom ≫ jₛ =
        (coefficientModelMap r d Q.ι ≫ (pullbackSymmetry r d).hom) ≫ Es.hom := hPair.symm
    rw [hh, Category.assoc, ← Category.assoc Es.hom, Es.hom_inv_id, Category.id_comp]
    exact hjV
  let T := Scheme.Spec.mapIso t.toCommRingCatIso.op
  let Tη := Scheme.Spec.mapIso α.toCommRingCatIso.op
  have hTη : Tη.hom ≫ bRL = bRL ≫ T.hom := by
    have hAlg : algebraMap R L = (algebraMap E L).comp (algebraMap R E) :=
      IsScalarTower.algebraMap_eq R E L
    have h := (completedDVR_fibreCoefficientSquares b₀ (algebraMap R E) t τ α ht hτ hα).2.1
    change Spec.map (CommRingCat.ofHom α.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R L)) =
      Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ Spec.map (CommRingCat.ofHom t.toRingHom)
    rw [hAlg]
    exact h
  obtain ⟨Jη, Fη, hJη, hJηCoeff, hOpen, hFηa, hFηb⟩ :=
    exists_descendedOpenGeometricCoefficientIso d Q hRL T Tη hTη F₀ hF₀q
  obtain ⟨P, hP, hPa, hCoeff, hLifts⟩ :=
    exists_originalDescendedOpenProjection_with_coefficientActions (E := E)
      d Q (I.supportComplement.ι ≫ c)
      b a hQ (Spec.algebraMap A F) hη g u hu
  have hFηa' : Fη.hom ≫ aη ≫ a = aη ≫ a := by
    calc
      _ = (Fη.hom ≫ aη) ≫ a := (Category.assoc Fη.hom aη a).symm
      _ = (aη ≫ F₀.hom) ≫ a :=
        congrArg (fun f : Wη ⟶ (Q : Scheme) => f ≫ a) hFηa
      _ = aη ≫ F₀.hom ≫ a := Category.assoc aη F₀.hom a
      _ = aη ≫ a :=
        congrArg (fun f : (Q : Scheme) ⟶ (I.supportComplement : Scheme) => aη ≫ f) hF₀a
  have hFηP : Fη.hom ≫ P = P ≫ (coefficientBaseChangeIso F K g σ).hom :=
    hCoeff α σ hσ Fη hFηb hFηa'
  exact ⟨Ftot, F₀, Fη, Fₛ, Jη, Jₛ, Es.symm, a, P, hQ, ha, hEs', hClosed, hJₛ₁, hJₛ₂,
    hJη, hJηCoeff, hOpen, hF₀, hF₀a, hFηa, hFηb, hFₛ, hFₛJ, hP, hPa, hFηP, hLifts⟩

end AnabelianGeometry.WeightFiltration
