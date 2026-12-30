/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Differentials.Kaehler.FunctionField
public import Nyll.AlgebraicCurves.Divisors.Modulus.ModulusResidue
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InverseIdealFrame
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealZeroSchemeIdealEqSpan
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleComapZeroSchemeIdeal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Frames.InvertibleIsFrameOnApp
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.LineBundlePullbackIsoInvModulePowKerMulPowProdKer
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.RationalPresentationGlobalSection
public import Nyll.AlgebraicCurves.Places.NormTrace.OrdNormEqSumFiberOverSeparable
public import Nyll.SchemeTheory.Modules.Differentials.Frames
public import Nyll.SchemeTheory.Modules.Frames.FrameGeneration

/-! # Marked pole sections and Riemann–Roch spaces -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.TwoAffineOpenCover
open AlgebraicGeometry.Scheme.Modules.LocalTrivialization
open AlgebraicCurve AlgebraicCurve.Modulus

namespace AlgebraicCurves.RelativeDivisors

open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal.ZeroSchemeBC (pullbackSection_app)

private theorem rationalPresentation_global_range
    {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (M : X.Modules) :
    let : Algebra K X.functionField := (baseToFunctionField c).toAlgebra
    ∀ (D : Divisor K X.functionField)
      (φ : ∀ U : X.Opens, Γ(M, U) →+ (X.functionField : Type u)),
      (∀ (U V : X.Opens) (h : V ≤ U), Nonempty V →
        ∀ m : Γ(M, U), φ V (M.presheaf.map (homOfLE h).op m) = φ U m) →
      (∀ U : X.Opens, Nonempty U → Function.Injective (φ U)) →
      (∀ U : X.Opens, IsAffineOpen U → Nonempty U →
        Set.range (φ U) = (lSpaceOn (placesOf c U) D : Set X.functionField)) →
      Set.range (φ ⊤) = (LSpace D : Set X.functionField) := by
  intro fieldAlgebra D φ hNat hInj hAff
  ext f
  constructor
  · rintro ⟨m, rfl⟩
    rcases eq_or_ne (φ ⊤ m) 0 with h0 | h0
    · rw [h0]; exact (LSpace D).zero_mem
    apply mem_lSpace_iff_ord.mpr
    right
    intro v
    let x := pointOfPlace c v
    obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    have hne : Nonempty U := ⟨⟨x, hxU⟩⟩
    have hPlace : v ∈ placesOf c U :=
      ⟨x, hxU, pointOfPlace_closed c v, pointOfPlace_range_stalk c v⟩
    have hg : φ ⊤ m ∈ Set.range (φ U) := ⟨_, hNat ⊤ U le_top hne m⟩
    rw [hAff U hU hne] at hg
    exact (mem_lSpaceOn_iff_ord.mp hg v hPlace).resolve_left h0
  · intro h
    have hLocal (U : X.Opens) (hU : IsAffineOpen U) (hne : Nonempty U) : f ∈ Set.range (φ U) := by
      rw [hAff U hU hne]
      apply mem_lSpaceOn_iff_ord.mpr
      intro v _
      rcases mem_lSpace_iff_ord.mp h with h0 | hOrd
      · exact Or.inl h0
      · exact Or.inr (hOrd v)
    obtain ⟨s, hs⟩ := Scheme.Modules.exists_globalSection_of_affine_mem_range M φ hNat hInj f hLocal
    exact ⟨_, hs⟩

private theorem ord_of_localGenerator_curveIdeal
    {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c] :
    let : Algebra K X.functionField := (baseToFunctionField c).toAlgebra
    ∀ (D : Modulus K X.functionField) (v : Place K X.functionField)
      (U : X.Opens) (hU : IsAffineOpen U) (hx : pointOfPlace c v ∈ U) (g : Γ(X, U)),
      (curveIdeal c D).ideal ⟨U, hU⟩ = Ideal.span {g} →
      let : Nonempty U := ⟨⟨pointOfPlace c v, hx⟩⟩
      v.ord (algebraMap Γ(X, U) X.functionField g) = (D v : ℤ) := by
  intro fieldAlgebra D v U hU hx g hg hne
  let x := pointOfPlace c v
  let S := X.presheaf.stalk x
  let j := (X.presheaf.germ U x hx).hom
  let e : S ≃+* v.toValuationSubring := stalkEquivAtPlace c v
  have hSpan : Ideal.span {j g} = (IsLocalRing.maximalIdeal S) ^ D v := by
    have hStalk := curveIdeal_stalk_at_place c D v
    rw [Scheme.IdealSheafData.stalkIdeal_eq_map_ideal _ x ⟨U, hU⟩ hx,
      hg, Ideal.map_span, Set.image_singleton] at hStalk
    exact hStalk
  have hV : Ideal.span {e (j g)} = (IsLocalRing.maximalIdeal v.toValuationSubring) ^ D v := by
    have hMax : Ideal.map e.toRingHom (IsLocalRing.maximalIdeal S) =
        IsLocalRing.maximalIdeal v.toValuationSubring := IsLocalRing.map_ringEquiv_maximalIdeal e
    have h := congrArg (Ideal.map e.toRingHom) hSpan
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_pow, hMax] at h
    exact h
  have hOrd := v.ord_coe_eq_of_span_singleton_eq_pow_maximalIdeal hV
  have hEq : (e (j g) : X.functionField) = algebraMap Γ(X, U) X.functionField g :=
    X.algebraMap_germ_eq_germToFunctionField hx g
  rwa [hEq] at hOrd

private theorem localTrivialization_frame_isFrameOn {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (e : M.restrict V.ι ≅ SheafOfModules.unit V.toScheme.ringCatSheaf) :
    Scheme.Modules.IsFrameOn (frame M V e) V := by
  intro W hWV _
  refine ⟨?_, fun m => ⟨ψ M V e hWV m, (eq_smul_frame M V e hWV m).symm⟩⟩
  intro a b h
  have h' := congrArg (ψ M V e hWV) h
  simpa only [ψ_smul, ψ_rM_frame, mul_one] using h'

private theorem ord_of_rationalPresentation_canonicalSection
    {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c] :
    let : Algebra K X.functionField := (baseToFunctionField c).toAlgebra
    ∀ (D : Modulus K X.functionField) (_hI : (curveIdeal c D).IsInvertible)
      (E : Divisor K X.functionField),
      let I := curveIdeal c D
      let M := I.invModule
      ∀ (φ : ∀ U : X.Opens, Γ(M, U) →+ (X.functionField : Type u)),
        (∀ (U V : X.Opens) (h : V ≤ U), Nonempty V →
          ∀ m : Γ(M, U), φ V (M.presheaf.map (homOfLE h).op m) = φ U m) →
        (∀ (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (m : Γ(M, U)),
          φ U (a • m) = algebraMap Γ(X, U) X.functionField a * φ U m) →
        (∀ (U : X.Opens) (s : Γ(M, U)) (y : X), y ∈ U → IsClosed ({y} : Set X) →
          (∀ (W : X.Opens) (h : W ≤ U), y ∈ W → ∀ m : Γ(M, W),
            ∃ a : Γ(X, W), m = a • M.presheaf.map (homOfLE h).op s) →
          ∀ v : Place K X.functionField,
            (algebraMap (X.presheaf.stalk y) X.functionField).range =
              v.toValuationSubring.toSubring →
            WithZero.exp (E v) = v.adicValuation (φ U s)) →
        φ ⊤ (sectionAt I.invModuleSection ⊤) ≠ 0 →
        ∀ v, v.ord (φ ⊤ (sectionAt I.invModuleSection ⊤)) = (D v : ℤ) - E v := by
  intro fieldAlgebra D hI E I M φ hNat hSmul hVal hNonzero v
  let x := pointOfPlace c v
  obtain ⟨V, hxV, ⟨e⟩⟩ := hI.isInvertible_invModule.exists_trivialization x
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  let e' := (Scheme.Modules.restrictFunctorIsoPullback V.ι).app M ≪≫ e
  let s := frame M V e'
  let a := ψ M V e' le_rfl (I.invModuleSection.app V (unitSection V))
  have hEq : I.invModuleSection.app V (unitSection V) = a • s := by
    have h := eq_smul_frame M V e' (W := V) le_rfl (I.invModuleSection.app V (unitSection V))
    rw [rM_self] at h
    exact h
  have hRaw : φ ⊤ (sectionAt I.invModuleSection ⊤) =
      algebraMap Γ(X, V) X.functionField a * φ V s := by
    rw [← hNat ⊤ V le_top inferInstance, sectionAt_res, sectionAt, hEq, hSmul]
  have hCoeff : algebraMap Γ(X, V) X.functionField a ≠ 0 :=
    left_ne_zero_of_mul (hRaw ▸ hNonzero)
  have hFrame : φ V s ≠ 0 := right_ne_zero_of_mul (hRaw ▸ hNonzero)
  have hV := hVal V s x hxV (pointOfPlace_closed c v) (isGeneratorAt_frame M V e' x) v
    (pointOfPlace_range_stalk c v)
  have hFrameOrd : v.ord (φ V s) = -E v := by
    rw [v.adicValuation_eq_exp_neg_ord hFrame] at hV
    have h := congrArg WithZero.log hV
    simp only [WithZero.log_exp] at h
    omega
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset hxV
  have hne : Nonempty U := ⟨⟨x, hxU⟩⟩
  let aU := X.presheaf.map (homOfLE hUV).op a
  let affine : X.affineOpens := ⟨U, hU⟩
  have hZero : (Scheme.Modules.zeroSchemeIdeal I.invModuleSection) = I :=
    hI.zeroSchemeIdeal_invModuleSection
  have hIdeal : I.ideal affine = Ideal.span {aU} := by
    calc
      I.ideal affine = (Scheme.Modules.zeroSchemeIdeal I.invModuleSection).ideal affine :=
        congrArg (fun J : X.IdealSheafData => J.ideal affine) hZero.symm
      _ = Ideal.span {aU} :=
        hI.isInvertible_invModule.ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul
          s (localTrivialization_frame_isFrameOn M V e') I.invModuleSection a hEq affine hUV
  have hCoeffOrd : v.ord (algebraMap Γ(X, U) X.functionField aU) = (D v : ℤ) :=
    ord_of_localGenerator_curveIdeal c D v U hU hxU aU hIdeal
  have hGerm : algebraMap Γ(X, U) X.functionField aU = algebraMap Γ(X, V) X.functionField a :=
    germToFunctionField_map hUV a
  have hCoeffV : v.ord (algebraMap Γ(X, V) X.functionField a) = (D v : ℤ) :=
    (congrArg v.ord hGerm).symm.trans hCoeffOrd
  rw [hRaw, v.ord_mul hCoeff hFrame, hCoeffV, hFrameOrd, sub_eq_add_neg]

/-- The distinguished section is a frame on the actual marked complement. -/
theorem canonicalSection_frame_on_complement {X : Scheme.{u}}
    (I : X.IdealSheafData) (hI : I.IsInvertible) :
    Scheme.Modules.IsFrameOn (sectionAt I.invModuleSection ⊤) I.supportComplement := by
  apply hI.isInvertible_invModule.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal
  rw [hI.zeroSchemeIdeal_invModuleSection]
  exact disjoint_compl_left

/-- The actual regular function on the complement of an effective Cartier
ideal, obtained by dividing the restriction by the distinguished section. -/
def markedPoleSectionFunction {X : Scheme.{u}} (I : X.IdealSheafData) (hI : I.IsInvertible)
    (m : Γ(I.invModule, ⊤)) : Γ(X, I.supportComplement) :=
  (Equiv.ofBijective _ (canonicalSection_frame_on_complement I hI le_top le_rfl)).symm
    (I.invModule.presheaf.map (homOfLE (le_top : I.supportComplement ≤ ⊤)).op m)

theorem markedPoleSectionFunction_spec {X : Scheme.{u}} (I : X.IdealSheafData) (hI : I.IsInvertible)
    (m : Γ(I.invModule, ⊤)) :
    markedPoleSectionFunction I hI m •
      I.invModule.presheaf.map (homOfLE (le_top : I.supportComplement ≤ ⊤)).op
        (sectionAt I.invModuleSection ⊤) =
      I.invModule.presheaf.map (homOfLE (le_top : I.supportComplement ≤ ⊤)).op m :=
  (Equiv.ofBijective _ (canonicalSection_frame_on_complement I hI le_top le_rfl)).apply_symm_apply _

private theorem canonicalSection_ne_zero {X : Scheme.{u}} [IsIntegral X]
    (I : X.IdealSheafData) (hI : I.IsInvertible) [Nonempty I.supportComplement] :
    sectionAt I.invModuleSection ⊤ ≠ 0 := by
  intro h
  have hInj := (canonicalSection_frame_on_complement I hI le_top le_rfl).1
  apply (zero_ne_one : (0 : Γ(X, I.supportComplement)) ≠ 1)
  apply hInj
  simp only [h, map_zero, zero_smul, one_smul]

/-- Dividing by the function recording the distinguished section gives the
linear comparison of its two literal Riemann–Roch spaces. -/
theorem exists_LSpace_equiv_div_of_orders
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (D E : Divisor K F) (t : F) (ht : t ≠ 0)
    (hOrder : ∀ v : Place K F, v.ord t = D v - E v) :
    ∃ e : LSpace E ≃ₗ[K] LSpace D, ∀ m, (e m : F) = (m : F) / t := by
  let f : LSpace E →ₗ[K] F := {
    toFun := fun m => (m : F) / t
    map_add' := fun _ _ => add_div _ _ _
    map_smul' := fun r m => by
      rw [Submodule.coe_smul, RingHom.id_apply]
      simp only [Algebra.smul_def, mul_div_assoc] }
  have hBound (m : LSpace E) : f m ∈ LSpace D := by
    apply mem_lSpace_iff_ord.mpr
    change (m : F) / t = 0 ∨ ∀ v, -D v ≤ v.ord ((m : F) / t)
    rcases eq_or_ne (m : F) 0 with hm | hm
    · exact Or.inl (by rw [hm, zero_div])
    right
    intro v
    have hE := (mem_lSpace_iff_ord.mp m.property).resolve_left hm v
    rw [div_eq_mul_inv, v.ord_mul hm (inv_ne_zero ht), v.ord_inv, hOrder]
    omega
  let g := LinearMap.codRestrict (LSpace D) f hBound
  have hInj : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    have hRaw : (x : F) / t = (y : F) / t := congrArg Subtype.val h
    simpa only [div_mul_cancel₀ _ ht] using congrArg (fun z => z * t) hRaw
  have hSurj : Function.Surjective g := by
    intro x
    have hE : (x : F) * t ∈ LSpace E := by
      apply mem_lSpace_iff_ord.mpr
      rcases eq_or_ne (x : F) 0 with hx | hx
      · exact Or.inl (by rw [hx, zero_mul])
      right
      intro v
      have hD := (mem_lSpace_iff_ord.mp x.property).resolve_left hx v
      rw [v.ord_mul hx ht, hOrder]
      omega
    refine ⟨⟨(x : F) * t, hE⟩, Subtype.ext ?_⟩
    change (x : F) * t / t = (x : F)
    exact mul_div_cancel_right₀ _ ht
  exact ⟨LinearEquiv.ofBijective g ⟨hInj, hSurj⟩, fun _ => rfl⟩

/-- The normalized rational value of an inverse Cartier ideal section gives
an exact equivalence with the Riemann–Roch space of the actual modulus.
The normalized value uses the actual restriction to the complement and the
canonical Cartier section as its frame. -/
theorem exists_markedPoleSections_equiv_LSpace
    {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c] :
    let : Algebra K X.functionField := (baseToFunctionField c).toAlgebra
    ∀ (D : Modulus K X.functionField),
      let I := curveIdeal c D
      ∀ (hI : I.IsInvertible) [Nonempty I.supportComplement],
        let : Module K Γ(I.invModule, ⊤) := moduleSectionsOfHom c I.invModule ⊤
        ∃ e : Γ(I.invModule, ⊤) ≃ₗ[K] LSpace D.toDivisor,
          ∀ m, (e m : X.functionField) =
            algebraMap Γ(X, I.supportComplement) X.functionField
              (markedPoleSectionFunction I hI m) := by
  intro fieldAlgebra D I hI complementNonempty sectionsModule
  let M := I.invModule
  obtain ⟨E, φ, hNat, hSmul, hInj, hAff, hVal⟩ :=
    Scheme.Modules.IsInvertible.exists_divisor_range_eq_lSpaceOn c M hI.isInvertible_invModule
  have hRaw := rationalPresentation_global_range c M E φ hNat hInj hAff
  let t := φ ⊤ (sectionAt I.invModuleSection ⊤)
  have ht : t ≠ 0 := by
    intro hz
    apply canonicalSection_ne_zero I hI
    exact hInj ⊤ inferInstance (hz.trans (map_zero (φ ⊤)).symm)
  have hOrd (v : Place K X.functionField) : v.ord t = (D v : ℤ) - E v :=
    ord_of_rationalPresentation_canonicalSection c D hI E φ hNat hSmul hVal ht v
  let rawMap : Γ(M, ⊤) →ₗ[K] X.functionField :=
    { toFun := φ ⊤
      map_add' := map_add (φ ⊤)
      map_smul' := fun a m => by
        change φ ⊤ (((algebraOfHom c ⊤).algebraMap a) • m) =
          algebraMap K X.functionField a * φ ⊤ m
        rw [hSmul]
        exact congrArg (· * φ ⊤ m) (germToFunctionField_algebraMap c ⊤ a) }
  have hBound (m : Γ(M, ⊤)) : rawMap m ∈ LSpace E := by
    change φ ⊤ m ∈ (LSpace E : Set X.functionField)
    rw [← hRaw]
    exact ⟨m, rfl⟩
  let rawToSpace := LinearMap.codRestrict (LSpace E) rawMap hBound
  have hRawInjective : Function.Injective rawToSpace :=
    fun _ _ h => hInj ⊤ inferInstance (congrArg Subtype.val h)
  have hRawSurjective : Function.Surjective rawToSpace := by
    intro m
    have hm : (m : X.functionField) ∈ Set.range (φ ⊤) := hRaw.symm ▸ m.property
    obtain ⟨m', hm'⟩ := hm
    exact ⟨m', Subtype.ext hm'⟩
  let rawEquiv := LinearEquiv.ofBijective rawToSpace ⟨hRawInjective, hRawSurjective⟩
  have hNormOrder (v : Place K X.functionField) : v.ord t = D.toDivisor v - E v := hOrd v
  obtain ⟨normalize, hNormalize⟩ := exists_LSpace_equiv_div_of_orders D.toDivisor E t ht hNormOrder
  refine ⟨rawEquiv.trans normalize, fun m => ?_⟩
  let U := I.supportComplement
  let a := markedPoleSectionFunction I hI m
  have hRatio : φ ⊤ m = algebraMap Γ(X, U) X.functionField a * t := by
    calc
      φ ⊤ m = φ U (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op m) :=
        (hNat ⊤ U le_top inferInstance m).symm
      _ = φ U (a • M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (sectionAt I.invModuleSection ⊤)) :=
        congrArg (φ U) (markedPoleSectionFunction_spec I hI m).symm
      _ = algebraMap Γ(X, U) X.functionField a * t := by
        rw [hSmul, hNat ⊤ U le_top inferInstance]
  change (normalize (rawEquiv m) : X.functionField) = algebraMap Γ(X, U) X.functionField a
  rw [hNormalize]
  change φ ⊤ m / t = algebraMap Γ(X, U) X.functionField a
  rw [hRatio, mul_div_cancel_right₀ _ ht]

/-- The powered ideal of a field-valued marked section is the actual modulus
ideal supported at its place. No rational-equivalence change of divisor occurs. -/
theorem markedPoleIdeal_eq_curveIdeal_single
    {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (σ : Spec (.of K) ⟶ X) :
    let : Algebra K X.functionField := (baseToFunctionField c).toAlgebra
    ∀ (P : Place K X.functionField), σ (IsLocalRing.closedPoint K) = pointOfPlace c P →
      ∀ n : ℕ, σ.ker ^ n = curveIdeal c (Finsupp.single P n) := by
  classical
  intro fieldAlgebra P hP n
  have hKer : σ.ker = closedPointIdeal (pointOfPlace c P) (pointOfPlace_closed c P) := by
    apply le_antisymm
    · apply Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp
      intro z hz
      change z = pointOfPlace c P at hz
      subst z
      change pointOfPlace c P ∈ ((Scheme.Hom.ker σ).support : Set _)
      rw [Scheme.Hom.support_ker]
      exact subset_closure ⟨_, hP⟩
    · apply Scheme.IdealSheafData.le_ker_of_range_subset_support
      rw [closedPointIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rintro _ ⟨b, rfl⟩
      exact (congrArg σ (Subsingleton.elim b (IsLocalRing.closedPoint K))).trans hP
  rw [hKer]
  by_cases hn : n = 0
  · subst n
    simp only [pow_zero, Finsupp.single_zero, curveIdeal, Finsupp.support_zero, Finset.prod_empty]
  · change (closedPointIdeal (pointOfPlace c P) (pointOfPlace_closed c P)) ^ n =
      ∏ v ∈ (Finsupp.single P n).support,
        closedPointIdeal (pointOfPlace c v) (pointOfPlace_closed c v) ^ (Finsupp.single P n) v
    rw [Finsupp.support_single P hn, Finset.prod_singleton, Finsupp.single_eq_same]

/-- The complement of the marked ideal on the actual pullback lies over the
original complement, and hence supplies its literal map of affine rings. -/
theorem markedPoleComplement_baseChange_le {X Y : Scheme.{u}} (f : Y ⟶ X)
    {I : X.IdealSheafData} {J : Y.IdealSheafData} (hIJ : I.comap f = J) :
    J.supportComplement ≤ f ⁻¹ᵁ I.supportComplement := by
  intro y hy
  apply (I.mem_supportComplement (f y)).mpr
  intro bad
  apply (J.mem_supportComplement y).mp hy
  rw [← hIJ, Scheme.IdealSheafData.support_comap]
  exact bad

private theorem pullbackLocalSection_restrict_from_top
    {X Y : Scheme.{u}} (f : Y ⟶ X) {M : X.Modules} {U : X.Opens} {V : Y.Opens}
    (h : V ≤ f ⁻¹ᵁ U) (s : Γ(M, ⊤)) :
    ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
      (Scheme.Modules.pullbackLocalSection f s) =
    ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE h).op
      (Scheme.Modules.pullbackLocalSection f (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s)) := by
  rw [← Scheme.Modules.map_homOfLE_pullbackLocalSection f (le_top : U ≤ ⊤),
    ← CategoryTheory.comp_apply, ← CategoryTheory.Functor.map_comp]
  congr 2

/-- Reading a section in the distinguished complement frame commutes with
actual base change. The map on the resulting functions is the restriction
and pullback homomorphism of the given scheme map. -/
theorem markedPoleSectionFunction_baseChange
    {X Y : Scheme.{u}} (f : Y ⟶ X) {I : X.IdealSheafData} {J : Y.IdealSheafData}
    (hI : I.IsInvertible) (hJ : J.IsInvertible) (hIJ : I.comap f = J)
    (e : (Scheme.Modules.pullback f).obj I.invModule ≅ J.invModule)
    (he : Scheme.Modules.pullbackUnitHom f I.invModuleSection ≫ e.hom = J.invModuleSection)
    (s : Γ(I.invModule, ⊤)) :
    markedPoleSectionFunction J hJ (e.hom.app ⊤ (Scheme.Modules.pullbackLocalSection f s)) =
      (f.appLE I.supportComplement J.supportComplement (markedPoleComplement_baseChange_le f hIJ))
        (markedPoleSectionFunction I hI s) := by
  let U := I.supportComplement
  let V := J.supportComplement
  let h : V ≤ f ⁻¹ᵁ U := markedPoleComplement_baseChange_le f hIJ
  let a := markedPoleSectionFunction I hI s
  let t := sectionAt I.invModuleSection ⊤
  let L := (Scheme.Modules.pullback f).obj I.invModule
  have hSection : e.hom.app ⊤ (Scheme.Modules.pullbackLocalSection f t) =
      sectionAt J.invModuleSection ⊤ := by
    change e.hom.app ⊤ (Scheme.Modules.pullbackLocalSection f (sectionAt I.invModuleSection ⊤)) = _
    rw [← pullbackSection_app f I.invModuleSection ⊤, ← he]
    rfl
  have hNat (m : Γ(L, ⊤)) :
      e.hom.app V (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op m) =
        J.invModule.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (e.hom.app ⊤ m) :=
    ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality (homOfLE (le_top : V ≤ ⊤)).op) m
  have hPull := congrArg (fun z : Γ(I.invModule, U) =>
    Scheme.Modules.pullbackLocalSection f z) (markedPoleSectionFunction_spec I hI s)
  rw [Scheme.Modules.pullbackLocalSection_smul] at hPull
  have hRest := congrArg (L.presheaf.map (homOfLE h).op) hPull
  rw [Scheme.Modules.map_smul, ← pullbackLocalSection_restrict_from_top f h t,
    ← pullbackLocalSection_restrict_from_top f h s] at hRest
  let t' : Γ(L, ⊤) := Scheme.Modules.pullbackLocalSection f t
  let s' : Γ(L, ⊤) := Scheme.Modules.pullbackLocalSection f s
  let rL := L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
  let rJ := J.invModule.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
  let aV : Γ(Y, V) := f.appLE U V h a
  have hFinal : aV • rJ (e.hom.app ⊤ t') = rJ (e.hom.app ⊤ s') := by
    calc
      aV • rJ (e.hom.app ⊤ t') = aV • e.hom.app V (rL t') :=
        congrArg (fun m : Γ(J.invModule, V) => aV • m) (hNat t').symm
      _ = e.hom.app V (aV • rL t') := (Scheme.Modules.Hom.app_smul ..).symm
      _ = e.hom.app V (rL s') := congrArg (e.hom.app V) hRest
      _ = rJ (e.hom.app ⊤ s') := hNat s'
  have hFinal' : aV • rJ (sectionAt J.invModuleSection ⊤) = rJ (e.hom.app ⊤ s') :=
    congrArg (fun m : Γ(J.invModule, ⊤) => aV • rJ m) hSection.symm |>.trans hFinal
  apply (canonicalSection_frame_on_complement J hJ le_top le_rfl).1
  change markedPoleSectionFunction J hJ (e.hom.app ⊤ s') • rJ (sectionAt J.invModuleSection ⊤) =
    aV • rJ (sectionAt J.invModuleSection ⊤)
  exact (markedPoleSectionFunction_spec J hJ (e.hom.app ⊤ s')).trans hFinal'.symm

/-- The field-fiber section defines an actual place of the curve. -/
theorem exists_markedPolePlace_of_fieldSection
    {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (σ : Spec (.of K) ⟶ X) (hσ : σ ≫ c = 𝟙 _) :
    let : Algebra K X.functionField := (baseToFunctionField c).toAlgebra
    ∃ P : Place K X.functionField, σ (IsLocalRing.closedPoint K) = pointOfPlace c P := by
  intro fieldAlgebra
  have : IsClosedImmersion (σ ≫ c) := by rw [hσ]; infer_instance
  have : IsClosedImmersion σ := IsClosedImmersion.of_comp σ c
  let x := σ (IsLocalRing.closedPoint K)
  have hRange : Set.range σ.base = {x} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact congrArg σ.base (Subsingleton.elim w (IsLocalRing.closedPoint K))
    · rintro rfl
      exact ⟨IsLocalRing.closedPoint K, rfl⟩
  have hx : IsClosed ({x} : Set X) := hRange ▸ σ.isClosedEmbedding.isClosed_range
  obtain ⟨P, hP⟩ := exists_place_range_stalk_eq c x hx
  exact ⟨P, (existsUnique_closedPoint_of_place c P).unique ⟨hx, hP⟩
    ⟨pointOfPlace_closed c P, pointOfPlace_range_stalk c P⟩⟩

/-- On an actual field fiber, the complement of a positive ideal power is the
punctured curve with the corresponding distinguished place removed. -/
theorem markedPoleComplement_eq_placeComplement
    {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (σ : Spec (.of K) ⟶ X) :
    let : Algebra K X.functionField := (baseToFunctionField c).toAlgebra
    ∀ (P : Place K X.functionField), σ (IsLocalRing.closedPoint K) = pointOfPlace c P →
      ∀ n : ℕ, n ≠ 0 → ((σ.ker ^ n).supportComplement : Set X) = {pointOfPlace c P}ᶜ := by
  classical
  intro fieldAlgebra P hP n hn
  rw [markedPoleIdeal_eq_curveIdeal_single c σ P hP n]
  ext x
  change x ∉ (curveIdeal c (Finsupp.single P n)).support ↔ x ∉ ({pointOfPlace c P} : Set X)
  rw [mem_support_curveIdeal c, Finsupp.support_single P hn]
  change (¬∃ v, v ∈ ({P} : Finset _) ∧ pointOfPlace c v = x) ↔ ¬x = pointOfPlace c P
  rw [not_iff_not]
  constructor
  · rintro ⟨v, hv, h⟩
    have hP' : v = P := Finset.mem_singleton.mp hv
    subst v
    exact h.symm
  · intro h
    exact ⟨P, Finset.mem_singleton_self _, h.symm⟩

/-- Any actual section basis of the powered Cartier ideal on a field fiber
has precisely the complete Riemann–Roch space as span of its normalized
function-field values. -/
theorem markedPoleSectionBasis_span_LSpace
    {K B : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (σ : Spec (.of K) ⟶ X) :
    let : Algebra K X.functionField := (baseToFunctionField c).toAlgebra
    ∀ (P : Place K X.functionField), σ (IsLocalRing.closedPoint K) = pointOfPlace c P →
      ∀ (n : ℕ) (I : X.IdealSheafData), I = σ.ker ^ n →
      ∀ (hI : I.IsInvertible) [Nonempty I.supportComplement],
        let : Module K Γ(I.invModule, ⊤) := moduleSectionsOfHom c I.invModule ⊤
        ∀ b : Module.Basis B K Γ(I.invModule, ⊤),
          Submodule.span K (Set.range (fun i => algebraMap Γ(X, I.supportComplement) X.functionField
              (markedPoleSectionFunction I hI (b i)))) = LSpace (Finsupp.single P (n : ℤ)) := by
  classical
  intro fieldAlgebra P hP n I hEq hI complementNonempty sectionsModule b
  have hh : I = curveIdeal c (Finsupp.single P n) :=
    hEq.trans (markedPoleIdeal_eq_curveIdeal_single c σ P hP n)
  clear hEq
  subst I
  let D : Modulus K X.functionField := Finsupp.single P n
  have hD : D.toDivisor = Finsupp.single P (n : ℤ) := by
    ext v
    by_cases h : v = P
    · subst v
      simp only [D, Modulus.toDivisor_apply, Finsupp.single_eq_same]
    · simp only [D, Modulus.toDivisor_apply, Finsupp.single_eq_of_ne h, Nat.cast_zero]
  obtain ⟨e, he⟩ := exists_markedPoleSections_equiv_LSpace c D hI
  let b' := b.map e
  have hFam : (fun i => algebraMap Γ(X, (curveIdeal c D).supportComplement) X.functionField
      (markedPoleSectionFunction (curveIdeal c D) hI (b i))) =
      (LSpace D.toDivisor).subtype ∘ b' := by
    funext i
    exact (he (b i)).symm
  rw [hFam, Set.range_comp, ← Submodule.map_span, b'.span_eq, Submodule.map_top,
    Submodule.range_subtype, hD]

end AlgebraicCurves.RelativeDivisors
