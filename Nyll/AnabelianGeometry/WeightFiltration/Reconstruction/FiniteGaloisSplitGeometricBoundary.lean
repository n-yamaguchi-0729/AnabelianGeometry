/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NumberFieldBoundarySections
public import Nyll.AlgebraicCurves.Models.Charts.FiniteComplIsOpen
public import Nyll.AlgebraicCurves.Models.Charts.ProperOpenAffine
public import Nyll.SchemeTheory.Morphisms.ConstantTwistTower
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.ModelOverlap
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Splitting the actual geometric boundary over a finite Galois field -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups TopologicalSpace

namespace AnabelianGeometry.WeightFiltration

private theorem geometricBoundary_range_projection
    {S T X U : Scheme} (a : T ⟶ S) (f : X ⟶ S) (j : U ⟶ X) :
    Set.range (coefficientModelMap a f j ≫ (pullbackSymmetry a f).hom) =
      (pullback.fst f a) ⁻¹' Set.range j := by
  let h := coefficientBaseChange_isPullback a f j
  have hr : Set.range (coefficientModelMap a f j) =
      (pullback.snd a f) ⁻¹' Set.range j := by
    have hFst : h.isoPullback.hom ≫ pullback.fst (pullback.snd a f) j =
        coefficientModelMap a f j := h.isoPullback_hom_fst
    rw [← hFst]
    change Set.range (pullback.fst (pullback.snd a f) j ∘ h.isoPullback.hom) = _
    rw [Set.range_comp, Set.range_eq_univ.mpr h.isoPullback.hom.surjective, Set.image_univ,
      Scheme.Pullback.range_fst]
  change Set.range ((pullbackSymmetry a f).hom ∘ coefficientModelMap a f j) = _
  rw [Set.range_comp, hr]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    change ((pullbackSymmetry a f).hom ≫ pullback.fst f a) w ∈ Set.range j
    rw [pullbackSymmetry_hom_comp_fst]
    exact hw
  · intro hz
    obtain ⟨w, rfl⟩ := (pullbackSymmetry a f).hom.surjective z
    refine ⟨w, ?_, rfl⟩
    change ((pullbackSymmetry a f).hom ≫ pullback.fst f a) w ∈ Set.range j at hz
    rw [pullbackSymmetry_hom_comp_fst] at hz
    exact hz

/-- The geometric boundary of the literal open curve consists of finitely many
distinct rational points of its geometric compactification. -/
theorem exists_geometricOpenBoundarySections
    {k K : Type} [Field k] [Field K] [IsAlgClosed K]
    {C U : Scheme} (c : C ⟶ Spec (.of k)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : U ⟶ C) [IsOpenImmersion j] (b : Spec (.of K) ⟶ Spec (.of k))
    (hNonempty : Nonempty (pullback b (j ≫ c) : Scheme)) :
    let Cbar := pullback c b
    let jbar : (pullback b (j ≫ c) : Scheme) ⟶ Cbar :=
      coefficientModelMap b c j ≫ (pullbackSymmetry b c).hom
    let B := (Set.range jbar)ᶜ
    Finite B ∧ (∀ x : B, IsClosed ({x.val} : Set Cbar)) ∧
      ∃ s : B → (Spec (.of K) ⟶ Cbar),
      (∀ i, s i ≫ pullback.snd c b = 𝟙 _) ∧
      ∀ i, s i (IsLocalRing.closedPoint K) = i.val := by
  intro Cbar jbar B
  let cbar := pullback.snd c b
  let : IsIntegral Cbar := isIntegral_pullback_Spec_field k c b
  let : IsProper cbar := inferInstanceAs (IsProper (pullback.snd c b))
  let : SmoothOfRelativeDimension 1 cbar :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c b))
  let : Smooth cbar := SmoothOfRelativeDimension.smooth 1 cbar
  let : IsOpenImmersion (coefficientModelMap b c j) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (show MorphismProperty Scheme from @IsOpenImmersion))
      (coefficientBaseChange_isPullback b c j).flip (inferInstance : IsOpenImmersion j)
  let : IsOpenImmersion jbar := inferInstanceAs
    (IsOpenImmersion (coefficientModelMap b c j ≫ (pullbackSymmetry b c).hom))
  let V := jbar.opensRange
  have hV : (V : Set Cbar).Nonempty := ⟨_, hNonempty.some, rfl⟩
  have hB : (B : Set Cbar).Finite := finite_compl_of_isOpen cbar V hV
  let : Finite B := hB.to_subtype
  let q := pointEquivClosedPoint cbar
  have hGeneric : genericPoint Cbar ∈ V :=
    ((genericPoint_spec Cbar).mem_open_set_iff V.isOpen).mpr (by
      simpa only [Set.inter_univ, Set.univ_inter] using hV)
  have hClosed (x : B) : IsClosed ({x.val} : Set Cbar) :=
    isClosed_singleton_of_ne_genericPoint cbar x.val (fun hx => x.property (hx.symm ▸ hGeneric))
  let s (x : B) : Spec (.of K) ⟶ Cbar := (q.symm ⟨x.val, hClosed x⟩).val
  have hs (x : B) : s x ≫ cbar = 𝟙 _ := (q.symm ⟨x.val, hClosed x⟩).property
  have hsPoint (x : B) : s x (IsLocalRing.closedPoint K) = x.val :=
    congrArg Subtype.val (q.apply_symm_apply ⟨x.val, hClosed x⟩)
  exact ⟨hB.to_subtype, hClosed, s, hs, hsPoint⟩

/-- The geometric boundary points of the literal proper and open curve
become distinct rational sections over one finite Galois extension and
remain split over every larger intermediate field. -/
theorem exists_finiteGalois_split_geometricOpenBoundary_above
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsGalois k K] [IsAlgClosed K]
    {C U : Scheme} (c : C ⟶ Spec (.of k)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : U ⟶ C) [IsOpenImmersion j] :
    let b := Spec.algebraMap k K
    let Cbar := pullback c b
    let jbar : (pullback b (j ≫ c) : Scheme) ⟶ Cbar :=
      coefficientModelMap b c j ≫ (pullbackSymmetry b c).hom
    let B := (Set.range jbar)ᶜ
    ∀ [Nonempty (pullback b (j ≫ c) : Scheme)],
    Finite B ∧ ∃ E₀ : FiniteGaloisIntermediateField k K,
      ∀ E : FiniteGaloisIntermediateField k K, E₀ ≤ E →
      let a := Spec.algebraMap k E
      let CE := pullback c a
      let cE := pullback.snd c a
      let jE := coefficientModelMap a c j ≫ (pullbackSymmetry a c).hom
      ∃ m : B → (Spec (.of E) ⟶ CE),
        (∀ i, m i ≫ cE = 𝟙 _) ∧
        Function.Injective (fun i => m i (IsLocalRing.closedPoint E)) ∧
        (Set.range jE)ᶜ = ⋃ i, Set.range (m i) := by
  intro b Cbar jbar B hNonempty
  let cbar := pullback.snd c b
  let pbar := pullback.fst c b
  obtain ⟨hFin, _, s, hs, hsPoint⟩ :=
    exists_geometricOpenBoundarySections c j b hNonempty
  let : Finite B := hFin
  have hp (x : B) : (s x ≫ pbar) ≫ c = b := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]
  obtain ⟨E₀, m₀, hm₀, hmK⟩ := exists_finiteGaloisField_lifting_rationalPoints k K c
    (fun x : B => s x ≫ pbar) hp
  refine ⟨hFin, E₀, fun E hE => ?_⟩
  let a := Spec.algebraMap k E
  let ψ := Spec.algebraMap E K
  let inc : E₀ →ₐ[k] E :=
    IntermediateField.inclusion ((FiniteGaloisIntermediateField.le_iff E₀ E).mp hE)
  let u := Spec.map (CommRingCat.ofHom inc.toRingHom)
  have hu : u ≫ Spec.algebraMap k E₀ = a := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun h : k →+* E => Spec.map (CommRingCat.ofHom h))
    exact RingHom.ext inc.commutes
  have hψu : ψ ≫ u = Spec.algebraMap E₀ K := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun h : E₀ →+* K => Spec.map (CommRingCat.ofHom h))
    exact RingHom.ext fun _ => rfl
  let m₁ (x : B) := u ≫ m₀ x
  have hm₁ (x : B) : m₁ x ≫ c = a := by
    rw [Category.assoc, hm₀, hu]
  let CE := pullback c a
  let cE := pullback.snd c a
  let pE := pullback.fst c a
  let jE := coefficientModelMap a c j ≫ (pullbackSymmetry a c).hom
  have ha : ψ ≫ a = b := Scheme.spec_algebraMap_tower k E K
  let P : Cbar ⟶ CE := pullback.lift pbar (cbar ≫ ψ)
    (by rw [Category.assoc, ha]; exact pullback.condition)
  have hpE : P ≫ pE = pbar := pullback.lift_fst _ _ _
  have hcE : P ≫ cE = cbar ≫ ψ := pullback.lift_snd _ _ _
  have hComp : IsPullback (P ≫ pE) cbar c (ψ ≫ a) := by
    rw [hpE, ha]
    exact IsPullback.of_hasPullback c b
  have hCart : IsPullback P cbar cE ψ :=
    IsPullback.of_right hComp hcE (IsPullback.of_hasPullback c a)
  let m (x : B) : Spec (.of E) ⟶ CE := pullback.lift (m₁ x) (𝟙 _)
    (by rw [hm₁, Category.id_comp])
  have hm (x : B) : m x ≫ cE = 𝟙 _ := pullback.lift_snd _ _ _
  have hMk (x : B) : s x ≫ P = ψ ≫ m x := by
    apply pullback.hom_ext
    · rw [Category.assoc, hpE, Category.assoc]
      rw [show m x ≫ pullback.fst c a = m₁ x from pullback.lift_fst _ _ _]
      change s x ≫ pbar = ψ ≫ u ≫ m₀ x
      rw [← Category.assoc, hψu]
      exact (hmK x).symm
    · rw [Category.assoc, hcE, ← Category.assoc (s x), hs, Category.id_comp,
        Category.assoc, hm, Category.comp_id]
  have hBMap (z : Cbar) : z ∈ B ↔ P z ∈ (Set.range jE)ᶜ := by
    change z ∉ Set.range jbar ↔ P z ∉ Set.range jE
    change z ∉ Set.range (coefficientModelMap b c j ≫ (pullbackSymmetry b c).hom) ↔
      P z ∉ Set.range (coefficientModelMap a c j ≫ (pullbackSymmetry a c).hom)
    rw [geometricBoundary_range_projection, geometricBoundary_range_projection]
    change pbar z ∉ Set.range j ↔ pE (P z) ∉ Set.range j
    exact iff_of_eq (congrArg (fun v : Cbar ⟶ C => v z ∉ Set.range j) hpE.symm)
  have hImage (x : B) : P x.val = m x (IsLocalRing.closedPoint E) := by
    have hpt := congrArg (fun v : Spec (.of K) ⟶ CE => v (IsLocalRing.closedPoint K)) (hMk x)
    change P (s x (IsLocalRing.closedPoint K)) = m x (ψ (IsLocalRing.closedPoint K)) at hpt
    have hpoint : ψ (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint E :=
      Subsingleton.elim _ _
    rw [hsPoint, hpoint] at hpt
    exact hpt
  have hInj := injective_boundarySections_of_baseChange hCart m s hm hs hMk
    (IsLocalRing.closedPoint K) (fun i j hij => Subtype.ext ((hsPoint i).symm.trans
      (hij.trans (hsPoint j))))
  refine ⟨m, hm, ?_, ?_⟩
  · simpa only [Subsingleton.elim (ψ (IsLocalRing.closedPoint K))
      (IsLocalRing.closedPoint E)] using hInj
  · let : Surjective ψ := ⟨fun x => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
    have hPsurj : Surjective P :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := (show MorphismProperty Scheme from @Surjective)) hCart.flip
        (inferInstance : Surjective ψ)
    ext z
    constructor
    · intro hz
      obtain ⟨w, rfl⟩ := hPsurj.surj z
      let x : B := ⟨w, (hBMap w).mpr hz⟩
      exact Set.mem_iUnion.mpr ⟨x, ⟨IsLocalRing.closedPoint E, (hImage x).symm⟩⟩
    · intro hz
      obtain ⟨x, r, rfl⟩ := Set.mem_iUnion.mp hz
      rw [Subsingleton.elim r (IsLocalRing.closedPoint E), ← hImage x]
      exact (hBMap x.val).mp x.property

/-- The geometric boundary points of the literal proper and open curve
become distinct rational sections over one finite Galois extension. -/
theorem exists_finiteGalois_split_geometricOpenBoundary
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsGalois k K] [IsAlgClosed K]
    {C U : Scheme} (c : C ⟶ Spec (.of k)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : U ⟶ C) [IsOpenImmersion j] :
    let b := Spec.algebraMap k K
    let Cbar := pullback c b
    let jbar : (pullback b (j ≫ c) : Scheme) ⟶ Cbar :=
      coefficientModelMap b c j ≫ (pullbackSymmetry b c).hom
    let B := (Set.range jbar)ᶜ
    ∀ [Nonempty (pullback b (j ≫ c) : Scheme)],
    Finite B ∧ ∃ E : FiniteGaloisIntermediateField k K,
      let a := Spec.algebraMap k E
      let CE := pullback c a
      let cE := pullback.snd c a
      let jE := coefficientModelMap a c j ≫ (pullbackSymmetry a c).hom
      ∃ m : B → (Spec (.of E) ⟶ CE),
        (∀ i, m i ≫ cE = 𝟙 _) ∧
        Function.Injective (fun i => m i (IsLocalRing.closedPoint E)) ∧
        (Set.range jE)ᶜ = ⋃ i, Set.range (m i) := by
  intro b Cbar jbar B hNonempty
  obtain ⟨hFinite, E, hSplit⟩ :=
    exists_finiteGalois_split_geometricOpenBoundary_above k K c j
  exact ⟨hFinite, E, hSplit E le_rfl⟩

end AnabelianGeometry.WeightFiltration
