/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineParameterConverse
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineParameterRealization

public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-! # Lifting a marked affine isomorphism from a covered residue parameter point -/

public section

noncomputable section

open MvPolynomial

namespace AnabelianGeometry.WeightFiltration

universe u

/-- Lifting the parameter point lifts the specified marked residue
isomorphism over the same integral coefficient model. -/
theorem exists_markedAlgEquiv_lifting_residue_of_parameterSections
    {R S k A B AS BS Ak Bk I J Marks C₀ D₀ : Type u}
    [CommRing R] [CommRing S] [Field k]
    [CommRing A] [CommRing B] [CommRing AS] [CommRing BS] [CommRing Ak] [CommRing Bk]
    [Algebra R S] [Algebra S k] [Algebra R k] [IsScalarTower R S k]
    [Algebra R A] [Algebra R B] [Algebra R AS] [Algebra R BS] [Algebra R Ak] [Algebra R Bk]
    [Algebra S AS] [Algebra S BS] [Algebra S Ak] [Algebra S Bk] [Algebra k Ak] [Algebra k Bk]
    [IsScalarTower R S AS] [IsScalarTower R S BS] [IsScalarTower R k Ak] [IsScalarTower R k Bk]
    [IsScalarTower R S Ak] [IsScalarTower R S Bk] [IsScalarTower S k Ak] [IsScalarTower S k Bk]
    [Fintype I] [Fintype J] [Fintype C₀] [Fintype D₀]
    (a : I → A) (b : J → B)
    (ra : Finset (MvPolynomial I R)) (rb : Finset (MvPolynomial J R))
    (p : Marks → A →ₐ[R] R) (q : Marks → B →ₐ[R] R)
    (coeffA : MarkedIsomEquationCoefficients (R := R) (C₀ := C₀)
      (markedIsomFirstAlgebraEquation a rb))
    (coeffB : MarkedIsomEquationCoefficients (R := R) (C₀ := D₀)
      (markedIsomSecondAlgebraEquation b ra))
    (gA : A →ₐ[R] AS) (gB : B →ₐ[R] BS) (fA : AS →ₐ[S] Ak) (fB : BS →ₐ[S] Bk)
    (ha : Function.Surjective (aeval (gA ∘ a) : MvPolynomial I S →ₐ[S] AS))
    (hb : Function.Surjective (aeval (gB ∘ b) : MvPolynomial J S →ₐ[S] BS))
    (hka : RingHom.ker (aeval (gA ∘ a) : MvPolynomial I S →ₐ[S] AS).toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap R S) '' (↑ra : Set (MvPolynomial I R))))
    (hkb : RingHom.ker (aeval (gB ∘ b) : MvPolynomial J S →ₐ[S] BS).toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap R S) '' (↑rb : Set (MvPolynomial J R))))
    (pS : Marks → AS →ₐ[S] S) (qS : Marks → BS →ₐ[S] S)
    (hpS : ∀ m z, pS m (gA z) = algebraMap R S (p m z))
    (hqS : ∀ m z, qS m (gB z) = algebraMap R S (q m z))
    (hliAS : LinearIndependent S (gA ∘ coeffA.elements))
    (hliBS : LinearIndependent S (gB ∘ coeffB.elements)) :
    let gAk := (fA.restrictScalars R).comp gA
    let gBk := (fB.restrictScalars R).comp gB
    ∀ (p' : Marks → Ak →ₐ[k] k) (q' : Marks → Bk →ₐ[k] k),
      (∀ m z, p' m (gAk z) = algebraMap R k (p m z)) →
      (∀ m z, q' m (gBk z) = algebraMap R k (q m z)) →
      LinearIndependent k (gAk ∘ coeffA.elements) →
      LinearIndependent k (gBk ∘ coeffB.elements) →
    let equations := markedIsomCoefficientEquation a b ra rb p q coeffA coeffB
    let D := MvPolynomial (MarkedIsomVariable I J) R ⧸ markedIsomEquationIdeal equations
    let ι := (Algebra.ofId S k).restrictScalars R
    (∀ (v : D →ₐ[R] k), ∃ u : D →ₐ[R] S, ι.comp u = v) →
    ∀ (e : Ak ≃ₐ[k] Bk),
      (∀ m, (q' m).comp e.toAlgHom = p' m) →
      (∀ i, e (gAk (a i)) ∈ Submodule.span k (Set.range (gBk ∘ b))) →
      (∀ j, e.symm (gBk (b j)) ∈ Submodule.span k (Set.range (gAk ∘ a))) →
    ∃ E : AS ≃ₐ[S] BS, (∀ m, (qS m).comp E.toAlgHom = pS m) ∧
      ∀ z, fB (E z) = e (fA z) := by
  intro gAk gBk p' q' hp' hq' hliAk hliBk equations D ι hSections e hMark hForward hInverse
  have hRa (r : MvPolynomial I R) (hr : r ∈ ra) :
      aeval (gAk ∘ a) (MvPolynomial.map (algebraMap R k) r) = 0 := by
    have h : aeval (gA ∘ a) (MvPolynomial.map (algebraMap R S) r) = 0 := by
      apply RingHom.mem_ker.mp
      change MvPolynomial.map (algebraMap R S) r ∈
        RingHom.ker (aeval (gA ∘ a) : MvPolynomial I S →ₐ[S] AS).toRingHom
      rw [hka]
      exact Ideal.subset_span ⟨r, hr, rfl⟩
    have hf := MvPolynomial.comp_aeval_apply (f := gA ∘ a) fA
      (MvPolynomial.map (algebraMap R S) r)
    rw [h, map_zero] at hf
    change aeval (gAk ∘ a) (MvPolynomial.map (algebraMap R k) r) = 0
    change aeval (fun i => fA (gA (a i))) (MvPolynomial.map (algebraMap R k) r) = 0
    simpa only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, Function.comp_apply,
      ← IsScalarTower.algebraMap_eq R S Ak, ← IsScalarTower.algebraMap_eq R k Ak] using hf.symm
  have hRb (r : MvPolynomial J R) (hr : r ∈ rb) :
      aeval (gBk ∘ b) (MvPolynomial.map (algebraMap R k) r) = 0 := by
    have h : aeval (gB ∘ b) (MvPolynomial.map (algebraMap R S) r) = 0 := by
      apply RingHom.mem_ker.mp
      change MvPolynomial.map (algebraMap R S) r ∈
        RingHom.ker (aeval (gB ∘ b) : MvPolynomial J S →ₐ[S] BS).toRingHom
      rw [hkb]
      exact Ideal.subset_span ⟨r, hr, rfl⟩
    have hf := MvPolynomial.comp_aeval_apply (f := gB ∘ b) fB
      (MvPolynomial.map (algebraMap R S) r)
    rw [h, map_zero] at hf
    change aeval (fun i => fB (gB (b i))) (MvPolynomial.map (algebraMap R k) r) = 0
    simpa only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, Function.comp_apply,
      ← IsScalarTower.algebraMap_eq R S Bk, ← IsScalarTower.algebraMap_eq R k Bk] using hf.symm
  obtain ⟨x, hx, hleft, _⟩ := exists_parameter_solution_of_markedAlgEquiv
    a b ra rb p q coeffA coeffB gAk gBk hRa hRb p' q' hp' hq'
    hliAk hliBk e hMark hForward hInverse
  let ck := markedIsomQuotientAlgHomEquiv equations k
  let cS := markedIsomQuotientAlgHomEquiv equations S
  let xk : D →ₐ[R] k := ck.symm ⟨x, hx⟩
  obtain ⟨yS, hyS⟩ := hSections xk
  let y := (cS yS).val
  have hy : ∀ r, aeval y (equations r) = 0 := (cS yS).property
  have hxy (i) : algebraMap S k (y i) = x i := by
    have hl : (ck (ι.comp yS)).val i = algebraMap S k (y i) := rfl
    rw [← hl, hyS]
    exact congrArg (fun z => z.val i) (ck.apply_symm_apply ⟨x, hx⟩)
  obtain ⟨E, ⟨hu, _, hE⟩, _⟩ := existsUnique_markedAlgEquiv_of_parameter_solution
    a b ra rb p q coeffA coeffB gA gB ha hb hka hkb pS qS hpS hqS hliAS hliBS y hy
  let u := fB.comp E.toAlgHom
  let v := (e.restrictScalars S).toAlgHom.comp fA
  have hComp : u.comp (aeval (gA ∘ a)) = v.comp (aeval (gA ∘ a)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X]
    change fB (E (gA (a i))) = e (gAk (a i))
    rw [hu, hleft, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul fB, ← hxy _, Algebra.smul_def, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply S k Bk]
    rfl
  refine ⟨E, hE, ?_⟩
  intro z
  obtain ⟨r, rfl⟩ := ha z
  exact DFunLike.congr_fun hComp r

end AnabelianGeometry.WeightFiltration

open CategoryTheory AlgebraicGeometry

namespace AnabelianGeometry.WeightFiltration

/-- A marked isomorphism on the complements of the chosen single poles
restricts to the fully punctured open of the same models. -/
theorem exists_markedOpenIso_of_singlePoleChartIso
    {S U V X Y : Scheme} (f : U ⟶ S) (g : V ⟶ S)
    (j : X ⟶ U) (i : Y ⟶ V) [IsOpenImmersion j] [IsOpenImmersion i]
    (E : U ≅ V) (hE : E.hom ≫ g = f)
    {T : Type} (m : T → (S ⟶ U)) (n : T → (S ⟶ V))
    (hM : (Set.range j)ᶜ = ⋃ k, Set.range (m k))
    (hN : (Set.range i)ᶜ = ⋃ k, Set.range (n k))
    (hMap : ∀ k, m k ≫ E.hom = n k) :
    ∃ F : X ≅ Y, F.hom ≫ i = j ≫ E.hom ∧ F.hom ≫ (i ≫ g) = j ≫ f := by
  have hpre (k : T) : E.hom ⁻¹' Set.range (n k) = Set.range (m k) := by
    ext x
    change E.hom x ∈ Set.range (n k) ↔ x ∈ Set.range (m k)
    constructor
    · rintro ⟨y, hy⟩
      have he : E.hom (m k y) = n k y :=
        congrArg (fun a : S ⟶ V => a y) (hMap k)
      exact ⟨y, E.hom.homeomorph.injective (he.trans hy)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, (congrArg (fun a : S ⟶ V => a y) (hMap k)).symm⟩
  have hRange : Set.range j = E.hom ⁻¹' Set.range i := by
    apply compl_injective
    rw [← Set.preimage_compl, hM, hN, Set.preimage_iUnion]
    exact congrArg (fun A : T → Set U => ⋃ k, A k) (funext fun k => (hpre k).symm)
  have hImage : Set.range (j ≫ E.hom) = Set.range i := by
    change Set.range (⇑E.hom ∘ ⇑j) = _
    rw [Set.range_comp, hRange]
    have hSurj : Function.Surjective (fun x => E.hom x) := E.hom.homeomorph.surjective
    exact Set.image_preimage_eq (f := fun x => E.hom x) _ hSurj
  let F := IsOpenImmersion.isoOfRangeEq (j ≫ E.hom) i hImage
  have hf : F.hom ≫ i = j ≫ E.hom := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hImage
  refine ⟨F, hf, ?_⟩
  rw [← Category.assoc F.hom, hf, Category.assoc, hE]

end AnabelianGeometry.WeightFiltration
