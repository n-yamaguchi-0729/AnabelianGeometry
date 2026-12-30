/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafComapMul
public import Nyll.AlgebraicCurves.Cohomology.GenericallyFreeSectionsBaseChange
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InverseIdealFrame
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.TwistModulePullbackIsoPullback
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! # Integral bases of marked pole sections and their fibre comparisons -/

@[expose] public section

noncomputable section

section MarkedPoleBasis

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.TwoAffineOpenCover
open scoped TensorProduct

namespace AlgebraicCurves.RelativeDivisors

/-- The same section on the literal scalar extension. -/
def markedSectionAfterBaseChange {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X : Scheme.{u}} (c : X ⟶ Spec (.of R))
    (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _) :
    Spec (.of S) ⟶ pullback c (specMap R S) :=
  pullback.lift (specMap R S ≫ σ) (𝟙 _)
    (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])

private theorem markedSectionAfterBaseChange_isPullback
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X : Scheme.{u}} (c : X ⟶ Spec (.of R))
    (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _) :
    IsPullback (markedSectionAfterBaseChange (S := S) c σ hσ) (specMap R S)
      (pullback.fst c (specMap R S)) σ := by
  let σS := markedSectionAfterBaseChange (S := S) c σ hσ
  have hS : σS ≫ pullback.snd c (specMap R S) = 𝟙 _ := pullback.lift_snd _ _ _
  have hBig : IsPullback (σS ≫ pullback.snd c (specMap R S)) (specMap R S) (specMap R S)
      (σ ≫ c) := by
    rw [hS, hσ]
    exact IsPullback.id_horiz (specMap R S)
  exact hBig.of_right (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback c (specMap R S)).flip

/-- The marked section ideal power pulls back to the power of the actual
base-changed section ideal. -/
theorem markedIdealPower_comap
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X : Scheme.{u}} (c : X ⟶ Spec (.of R)) [IsSeparated c]
    (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _) (n : ℕ) :
    (σ.ker ^ n).comap (pullback.fst c (specMap R S)) =
      (markedSectionAfterBaseChange (S := S) c σ hσ).ker ^ n := by
  have : IsClosedImmersion (σ ≫ c) := by rw [hσ]; infer_instance
  have : IsClosedImmersion σ := IsClosedImmersion.of_comp σ c
  let π := pullback.fst c (specMap R S)
  let σS := markedSectionAfterBaseChange (S := S) c σ hσ
  have hPB : IsPullback σS (specMap R S) π σ :=
    markedSectionAfterBaseChange_isPullback (S := S) c σ hσ
  have hBase : σ.ker.comap π = σS.ker := by
    calc
      σ.ker.comap π = (pullback.fst π σ).ker :=
        (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion σ π).symm
      _ = (hPB.isoPullback.hom ≫ pullback.fst π σ).ker :=
        (Scheme.Hom.ker_comp_of_isIso hPB.isoPullback.hom (pullback.fst π σ)).symm
      _ = σS.ker := congrArg Scheme.Hom.ker hPB.isoPullback_hom_fst
  induction n with
  | zero =>
      simp only [pow_zero, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.comap_top]
  | succ n ih =>
      rw [pow_succ, pow_succ, Stacks.IdealSheaf.comap_mul, ih, hBase]

private theorem markedPoleModule_isInvertible_on_baseChange
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X : Scheme.{u}} (c : X ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _) (n : ℕ) :
    ((markedSectionAfterBaseChange (S := S) c σ hσ).ker ^ n).IsInvertible := by
  have : MorphismProperty.IsStableUnderBaseChange
      (C := Scheme.{u}) (fun {_ _} f => SmoothOfRelativeDimension 1 f) :=
    smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
  have : SmoothOfRelativeDimension 1 (pullback.snd c (specMap R S)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := fun {_ _ : Scheme.{u}} f => SmoothOfRelativeDimension 1 f)
      (IsPullback.of_hasPullback c (specMap R S)) inferInstance
  exact (Scheme.Hom.isInvertible_ker_of_comp_eq_id
    (markedSectionAfterBaseChange (S := S) c σ hσ) (pullback.lift_snd _ _ _)).pow n

private theorem exists_literal_markedPoleModule_baseChange
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X : Scheme.{u}} (c : X ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _) (n : ℕ) :
    let π := pullback.fst c (specMap R S)
    let I := σ.ker ^ n
    let J := (markedSectionAfterBaseChange (S := S) c σ hσ).ker ^ n
    ∃ e : (Scheme.Modules.pullback π).obj I.invModule ≅ J.invModule,
      Scheme.Modules.pullbackUnitHom π I.invModuleSection ≫ e.hom = J.invModuleSection := by
  intro π I J
  exact Scheme.Modules.exists_invModuleIso_pullback_preserving_section π
    ((Scheme.Hom.isInvertible_ker_of_comp_eq_id σ hσ).pow n)
    (markedPoleModule_isInvertible_on_baseChange (S := S) c σ hσ n)
    (markedIdealPower_comap (S := S) c σ hσ n)

/-- Restricting the base change to the complement of a marked divisor
uses the same open subscheme as forming the complement after base change. -/
theorem markedPoleComplement_preimage
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X : Scheme.{u}} (c : X ⟶ Spec (.of R)) [IsSeparated c]
    (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _) (n : ℕ) :
    let π := pullback.fst c (specMap R S)
    π ⁻¹ᵁ (σ.ker ^ n).supportComplement =
      ((markedSectionAfterBaseChange (S := S) c σ hσ).ker ^ n).supportComplement := by
  intro π
  rw [← markedIdealPower_comap (S := S) c σ hσ n]
  apply SetLike.coe_injective
  change π ⁻¹' ((σ.ker ^ n).support : Set X)ᶜ =
    (((σ.ker ^ n).comap π).support : Set _)ᶜ
  rw [Scheme.IdealSheafData.support_comap, Set.preimage_compl]
  rfl

/-- Evaluating a sheaf isomorphism on actual global sections, with the scalar
ring supplied by the structure morphism. -/
private def globalSectionsIsoOver {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) {M N : X.Modules} (e : M ≅ N) :
    let : Module R Γ(M, ⊤) := moduleSectionsOfHom f M ⊤
    let : Module R Γ(N, ⊤) := moduleSectionsOfHom f N ⊤
    Γ(M, ⊤) ≃ₗ[R] Γ(N, ⊤) := by
  intro sourceModule targetModule
  exact
    { toFun := fun z => e.hom.app ⊤ z
      invFun := fun z => e.inv.app ⊤ z
      left_inv := fun z => congrArg (fun k : M ⟶ M => k.app ⊤ z) e.hom_inv_id
      right_inv := fun z => congrArg (fun k : N ⟶ N => k.app ⊤ z) e.inv_hom_id
      map_add' := fun z w => map_add (e.hom.app ⊤).hom z w
      map_smul' := fun a m =>
        Scheme.Modules.Hom.app_smul e.hom ((algebraOfHom f ⊤).algebraMap a) m }

/-- After a single principal localization, the inverse power of the marked
section ideal has a finite basis. Its scalar extension is the basis of the
actual inverse ideal power on every literal fiber over that open. -/
theorem exists_away_basis_of_markedPoleSections
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] {X : Scheme.{u}}
    (c : X ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _) (n : ℕ) :
    let I := σ.ker ^ n
    let : Module R Γ(I.invModule, ⊤) := moduleSectionsOfHom c I.invModule ⊤
    ∃ r : R, r ≠ 0 ∧
      let A := Localization.Away r
      let πA := pullback.fst c (specMap R A)
      let cA := pullback.snd c (specMap R A)
      let IA := (markedSectionAfterBaseChange (S := A) c σ hσ).ker ^ n
      let : Module A Γ(IA.invModule, ⊤) := moduleSectionsOfHom cA IA.invModule ⊤
      ∃ (rank : ℕ) (bA : Module.Basis (Fin rank) A Γ(IA.invModule, ⊤))
        (aA : (Scheme.Modules.pullback πA).obj I.invModule ≅ IA.invModule)
        (eA : A ⊗[R] Γ(I.invModule, ⊤) ≃ₗ[A] Γ(IA.invModule, ⊤)),
        Scheme.Modules.pullbackUnitHom πA I.invModuleSection ≫ aA.hom = IA.invModuleSection ∧
          (∀ (a : A) (m : Γ(I.invModule, ⊤)),
            eA (a ⊗ₜ[R] m) = a • aA.hom.app ⊤ (Scheme.Modules.pullbackLocalSection πA m)) ∧
          ∀ (S : Type u) [CommRing S] [Algebra R S] [Algebra A S] [IsScalarTower R A S],
            let πS := pullback.fst c (specMap R S)
            let cS := pullback.snd c (specMap R S)
            let IS := (markedSectionAfterBaseChange (S := S) c σ hσ).ker ^ n
            let : Module S Γ(IS.invModule, ⊤) := moduleSectionsOfHom cS IS.invModule ⊤
            ∃ (aS : (Scheme.Modules.pullback πS).obj I.invModule ≅ IS.invModule)
              (eS : S ⊗[A] Γ(IA.invModule, ⊤) ≃ₗ[S] Γ(IS.invModule, ⊤))
              (bS : Module.Basis (Fin rank) S Γ(IS.invModule, ⊤)),
              Scheme.Modules.pullbackUnitHom πS I.invModuleSection ≫ aS.hom = IS.invModuleSection ∧
                (∀ (s : S) (a : A) (m : Γ(I.invModule, ⊤)),
                  eS (s ⊗ₜ[A] eA (a ⊗ₜ[R] m)) =
                    (a • s) • aS.hom.app ⊤ (Scheme.Modules.pullbackLocalSection πS m)) ∧
                ∀ i, bS i = eS ((1 : S) ⊗ₜ[A] bA i) := by
  intro I modI
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have hInv : I.IsInvertible := (Scheme.Hom.isInvertible_ker_of_comp_eq_id σ hσ).pow n
  obtain ⟨r, hr, hFin, hFree, fA, hfA, hFibers⟩ :=
    AlgebraicCurves.Cohomology.exists_away_finite_free_sections_and_baseChange
      c I.invModule hInv.isInvertible_invModule
  refine ⟨r, hr, ?_⟩
  intro A πA cA IA modIA
  let MA := (Scheme.Modules.pullback πA).obj I.invModule
  let : Module A Γ(MA, ⊤) := moduleSectionsOfHom cA MA ⊤
  obtain ⟨aA, haA⟩ := exists_literal_markedPoleModule_baseChange (S := A) c σ hσ n
  let tA := globalSectionsIsoOver cA aA
  let eA := fA.trans tA
  have : Module.Finite A Γ(MA, ⊤) := hFin
  have : Module.Free A Γ(MA, ⊤) := hFree
  have : Module.Finite A Γ(IA.invModule, ⊤) := Module.Finite.equiv tA
  have : Module.Free A Γ(IA.invModule, ⊤) := Module.Free.of_equiv tA
  have : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers r) A
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hr))
  let bA := Module.finBasis A Γ(IA.invModule, ⊤)
  refine ⟨_, bA, aA, eA, haA, ?_, ?_⟩
  · intro a m
    change tA (fA (a ⊗ₜ[R] m)) = a • tA (Scheme.Modules.pullbackLocalSection πA m)
    rw [hfA, _root_.map_smul]
  · intro S _ _ _ _ πS cS IS modIS
    let MS := (Scheme.Modules.pullback πS).obj I.invModule
    let : Module S Γ(MS, ⊤) := moduleSectionsOfHom cS MS ⊤
    obtain ⟨aS, haS⟩ := exists_literal_markedPoleModule_baseChange (S := S) c σ hσ n
    obtain ⟨fS, hfS⟩ := hFibers S
    let tS := globalSectionsIsoOver cS aS
    let eS := (tA.symm.baseChange A S _ _).trans (fS.trans tS)
    let bS := (bA.baseChange S).map eS
    refine ⟨aS, eS, bS, haS, ?_, ?_⟩
    · intro s a m
      change tS (fS ((tA.symm.baseChange A S _ _) (s ⊗ₜ[A] tA (fA (a ⊗ₜ[R] m))))) =
        (a • s) • tS (Scheme.Modules.pullbackLocalSection πS m)
      rw [LinearEquiv.baseChange_tmul, tA.symm_apply_apply, hfS, _root_.map_smul]
    · intro i
      simp only [bS, Module.Basis.map_apply, Module.Basis.baseChange_apply]

/-- An actual field or test algebra whose structure map avoids the omitted
closed subset factors through the selected principal localization. -/
@[instance_reducible] def localizedPoleBasisScalarAlgebra
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) (hr : IsUnit (algebraMap R S r)) : Algebra (Localization.Away r) S :=
  (IsLocalization.Away.lift (S := Localization.Away r) r hr).toAlgebra

/-- The factorization uses the given structure map to the original base. -/
theorem localizedPoleBasisScalarAlgebra_tower {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) (hr : IsUnit (algebraMap R S r)) :
    let : Algebra (Localization.Away r) S := localizedPoleBasisScalarAlgebra r hr
    IsScalarTower R (Localization.Away r) S := by
  intro givenAlgebra
  exact IsScalarTower.of_algebraMap_eq'
    (IsLocalization.Away.lift_comp (S := Localization.Away r) r hr).symm

/-- The actual generic field receives the basis through the scalar-extension
map furnished by the original fraction-field embedding. -/
theorem isUnit_image_markedPoleBasis_generic {R F : Type u} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] {r : R} (hr : r ≠ 0) :
    IsUnit (algebraMap R F r) :=
  ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hr).isUnit

/-- At an actual prime in the chosen principal open, the same basis extends
along the geometric residue map induced by the closure of its residue field. -/
theorem isUnit_image_markedPoleBasis_geometricSpecial {R : Type u} [CommRing R]
    (p : Ideal R) [p.IsPrime] {r : R} (hr : r ∉ p) :
    let : Algebra R (AlgebraicClosure p.ResidueField) :=
      Algebra.compHom (AlgebraicClosure p.ResidueField) (algebraMap R p.ResidueField)
    IsUnit (algebraMap R (AlgebraicClosure p.ResidueField) r) := by
  intro residueAlgebra
  have h : algebraMap R p.ResidueField r ≠ 0 :=
    fun he => hr (Ideal.algebraMap_residueField_eq_zero.mp he)
  change IsUnit (algebraMap p.ResidueField (AlgebraicClosure p.ResidueField)
    (algebraMap R p.ResidueField r))
  exact (h.isUnit.map (algebraMap p.ResidueField (AlgebraicClosure p.ResidueField)))

end AlgebraicCurves.RelativeDivisors

end MarkedPoleBasis
