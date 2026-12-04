/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FiniteUnramifiedSplitModel
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! # Splitting finite unramified models into sections -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AnabelianGeometry.WeightFiltration

private theorem section_isOpenImmersion_of_unramified
    {X B : Scheme} (f : X ⟶ B) [FormallyUnramified f] [LocallyOfFiniteType f]
    (s : B ⟶ X) (hs : s ≫ f = 𝟙 B) : IsOpenImmersion s := by
  let graph : B ⟶ pullback (s ≫ f) f :=
    pullback.lift (𝟙 B) s (Category.id_comp (s ≫ f))
  let : IsOpenImmersion graph :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (pullback_lift_diagonal_isPullback s f)
      (inferInstance : IsOpenImmersion (pullback.diagonal f))
  let : IsIso (s ≫ f) := hs.symm ▸ (inferInstance : IsIso (𝟙 B))
  have h := IsOpenImmersion.comp graph (pullback.snd (s ≫ f) f)
  have hg : graph ≫ pullback.snd (s ≫ f) f = s :=
    pullback.lift_snd _ _ _
  exact hg ▸ h

/-- The same sections split the restricted finite unramified scheme as a
coproduct over a principal open. The summand maps retain the original labels. -/
theorem exists_principalOpen_split_of_finite_unramified
    {R : Type} [CommRing R] [IsDomain R] {X : Scheme} (f : X ⟶ Spec (.of R))
    [IsFinite f] [FormallyUnramified f]
    {ι : Type} [Finite ι]
    (s : ι → (Spec (.of R) ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 _)
    (hinj : Function.Injective (fun i => s i (⊥ : PrimeSpectrum R)))
    (hcover : ∀ x : X, f x = (⊥ : PrimeSpectrum R) → ∃ i, s i (⊥ : PrimeSpectrum R) = x) :
    ∃ d : R, d ≠ 0 ∧
      let U : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen d
      let V := f ⁻¹ᵁ U
      ∃ e : (∐ fun _ : ι => U.toScheme) ≅ V.toScheme,
        e.hom ≫ f ∣_ U = Sigma.desc (fun _ : ι => 𝟙 U.toScheme) ∧
        ∀ i, Sigma.ι _ i ≫ e.hom ≫ V.ι = U.ι ≫ s i := by
  obtain ⟨d, hd, hbij⟩ := exists_principalOpen_fiber_bijective_of_finite_unramified
    f s hs hinj hcover
  refine ⟨d, hd, ?_⟩
  intro U V
  have hs_apply (i : ι) (z : PrimeSpectrum R) : f (s i z) = z :=
    congrArg (fun a : Spec (.of R) ⟶ Spec (.of R) => a z) (hs i)
  have hU (z : U.toScheme) : d ∉ (U.ι z).asIdeal :=
    (PrimeSpectrum.mem_basicOpen d (U.ι z)).mp z.property
  have hRange (i : ι) : Set.range (U.ι ≫ s i) ⊆ Set.range V.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    change f ((U.ι ≫ s i) z) ∈ U
    rw [Scheme.Hom.comp_apply, hs_apply i (U.ι z)]
    exact z.property
  let t (i : ι) : U.toScheme ⟶ V.toScheme := IsOpenImmersion.lift V.ι (U.ι ≫ s i) (hRange i)
  have ht (i : ι) : t i ≫ V.ι = U.ι ≫ s i :=
    IsOpenImmersion.lift_fac V.ι (U.ι ≫ s i) (hRange i)
  have ht_apply (i : ι) (z : U.toScheme) : V.ι (t i z) = s i (U.ι z) :=
    congrArg (fun a : U.toScheme ⟶ X => a z) (ht i)
  have ht_base (i : ι) : t i ≫ f ∣_ U = 𝟙 U.toScheme := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, ht i, Category.assoc,
      hs i, Category.comp_id, Category.id_comp]
  have ht_base_apply (i : ι) (z : U.toScheme) : (f ∣_ U) (t i z) = z :=
    congrArg (fun a : U.toScheme ⟶ U.toScheme => a z) (ht_base i)
  let : ∀ i, IsOpenImmersion (t i) := fun i => by
    let : IsOpenImmersion (s i) := section_isOpenImmersion_of_unramified f (s i) (hs i)
    let : IsOpenImmersion (t i ≫ V.ι) :=
      (ht i).symm ▸ (inferInstance : IsOpenImmersion (U.ι ≫ s i))
    exact IsOpenImmersion.of_comp (t i) V.ι
  have hdisj : Pairwise fun i j => Disjoint (Set.range (t i)) (Set.range (t j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have hzw : w = z :=
      (ht_base_apply j w).symm.trans ((congrArg (f ∣_ U) hw).trans (ht_base_apply i z))
    subst w
    have hpoint : s i (U.ι z) = s j (U.ι z) :=
      (ht_apply i z).symm.trans ((congrArg V.ι hw).symm.trans (ht_apply j z))
    exact hij ((hbij (U.ι z) (hU z)).injective (Subtype.ext hpoint))
  let split : (∐ fun _ : ι => U.toScheme) ⟶ V.toScheme := Sigma.desc t
  let : IsOpenImmersion split := isOpenImmersion_sigmaDesc (fun _ : ι => U.toScheme) t hdisj
  have hsurj : Function.Surjective split := by
    intro x
    let z := (f ∣_ U) x
    have hz : f (V.ι x) = U.ι z :=
      (congrArg (fun a : V.toScheme ⟶ Spec (.of R) => a x) (morphismRestrict_ι f U)).symm
    obtain ⟨i, hi⟩ := (hbij (U.ι z) (hU z)).surjective ⟨V.ι x, hz⟩
    have hx : t i z = x := V.ι.isOpenEmbedding.injective
      ((ht_apply i z).trans (congrArg Subtype.val hi))
    refine ⟨(Sigma.ι (fun _ : ι => U.toScheme) i) z, ?_⟩
    change (Sigma.ι (fun _ : ι => U.toScheme) i ≫ Sigma.desc t) z = x
    rw [Sigma.ι_comp_desc]
    exact hx
  let : IsIso split :=
    (isIso_iff_isOpenImmersion_and_surjective split).mpr ⟨inferInstance, ⟨hsurj⟩⟩
  let e := asIso split
  refine ⟨e, ?_, ?_⟩
  · apply Sigma.hom_ext
    intro i
    change Sigma.ι (fun _ : ι => U.toScheme) i ≫ Sigma.desc t ≫ f ∣_ U =
      Sigma.ι (fun _ : ι => U.toScheme) i ≫ Sigma.desc (fun _ : ι => 𝟙 U.toScheme)
    rw [← Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
    exact ht_base i
  · intro i
    change Sigma.ι (fun _ : ι => U.toScheme) i ≫ Sigma.desc t ≫ V.ι = _
    rw [← Category.assoc, Sigma.ι_comp_desc]
    exact ht i

end AnabelianGeometry.WeightFiltration
