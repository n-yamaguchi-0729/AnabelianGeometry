/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.GenericFlatness.ImageBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Push
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.ZeroSchemeIdealCompEq
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealZeroSchemeIdealInvModuleSection
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.InvertibleISupportedIn
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleComapZeroSchemeIdeal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackTensorPullbackIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleZeroSchemeIdealEq
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import StacksFrontier.AlgebraicGeometry.AffinePushforward.Basic
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleCoeffIdealLeIdealZeroSchemeIdealEq

public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.LocallyFreePushforwardFibre
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.SndApplyEqNotMemSupport
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealZeroSchemeIdealEqSpan
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization

/-! # Divisors in a relative linear system of rank one

In a local frame for the pushforward, the coefficient of any section
missing a point on each fibre is invertible. Indeed its basic open pulls
back to an open containing the nonvanishing locus of the section.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra
open AlgebraicGeometry.SmoothProperCurve

universe u

namespace AlgebraicGeometry.RelPicard

open Scheme.Modules in
private theorem scalarUnit {X T : Scheme.{u}} (q : X ⟶ T) {M : X.Modules}
    (line : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M)
    (hits : ∀ x : T, ∃ y : X, q y = x ∧ y ∉ (zeroSchemeIdeal s).support)
    (a : Γ(T, ⊤)) (m : Γ(M, ⊤)) (eq : sectionAt s ⊤ = q.appTop a • m) : IsUnit a := by
  apply RingedSpace.isUnit_of_isUnit_germ
  intro x hx
  obtain ⟨y, rfl, hy⟩ := hits x
  obtain ⟨U, v, mem, basis⟩ := line.exists_isFrameOn y
  let j := homOfLE (le_top : U ≤ ⊤)
  obtain ⟨b, hb, _⟩ := basis.existsUnique le_rfl le_rfl (M.presheaf.map j.op m)
  let f := X.presheaf.map j.op (q.appTop a)
  have localEq : sectionAt s U = (f * b) • M.presheaf.map (homOfLE (le_refl U)).op v := by
    rw [← sectionAt_res s j, eq, Scheme.Modules.map_smul, mul_smul, hb]
  have mem' := (line.nonvanishing_in_frame s (basis.map (homOfLE (le_refl U))) localEq y mem).mp hy
  apply (T.mem_basicOpen a (q y) hx).mp
  change y ∈ q ⁻¹ᵁ T.basicOpen a
  rw [Scheme.preimage_basicOpen_top]
  rw [Scheme.basicOpen_mul] at mem'
  have sub : y ∈ X.basicOpen (X.presheaf.map j.op (q.appTop a)) := mem'.1
  rw [Scheme.basicOpen_res] at sub
  exact sub.2

private theorem generatorZeros {X T : Scheme.{u}} (q : X ⟶ T) {M : X.Modules}
    (line : Scheme.Modules.IsInvertible M)
    (τ : (Scheme.Modules.pushforward q).obj M ≅ 𝟙_ T.Modules) :
    ∃ I : X.IdealSheafData, ∀ s : 𝟙_ X.Modules ⟶ M,
      (∀ x : T, ∃ y : X, q y = x ∧ y ∉ (Scheme.Modules.zeroSchemeIdeal s).support) →
      Scheme.Modules.zeroSchemeIdeal s = I := by
  let F := (Scheme.Modules.pushforward q).obj M
  let e : Γ(F, ⊤) := τ.inv.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1)
  let equiv := Scheme.Modules.unitHomEquivTop M
  let g := equiv (show Γ(M, ⊤) from e)
  refine ⟨Scheme.Modules.zeroSchemeIdeal g, ?_⟩
  intro s hs
  let m : Γ(F, ⊤) := s.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1)
  let u := Scheme.Modules.ofUnitSection ⊤ (τ.hom.app ⊤ m)
  have write : τ.hom.app ⊤ m = u • Scheme.Modules.toUnitSection ⊤ 1 := by
    apply Scheme.Modules.ofUnitSection_injective
    rw [Scheme.Modules.ofUnitSection_smul, Scheme.Modules.ofUnitSection_toUnitSection, mul_one]
  have coeff : m = u • e := by
    unfold e
    erw [← Scheme.Modules.Hom.app_smul, ← write, ← ConcreteCategory.comp_apply,
      ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id, Scheme.Modules.Hom.id_app]
    rfl
  have unit := scalarUnit q line s hs u (show Γ(M, ⊤) from e) coeff
  symm
  apply line.zeroSchemeIdeal_eq_of_app_eq_smul g s _ (unit.map q.appTop.hom)
  have eval : g.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1) = (show Γ(M, ⊤) from e) :=
    equiv.symm_apply_apply _
  erw [eval]
  exact coeff

private theorem onFrame {X T : Scheme.{u}} (q : X ⟶ T) (V : T.Opens)
    (M : X.Modules) (line : Scheme.Modules.IsInvertible M)
    (frame : ((Scheme.Modules.pushforward q).obj M).restrict V.ι ≅ 𝟙_ V.toScheme.Modules) :
    ∃ I : (q ⁻¹ᵁ V).toScheme.IdealSheafData, ∀ (J : X.IdealSheafData), J.IsInvertible →
      (∀ x : T, ∃ y : X, q y = x ∧ y ∉ J.support) →
      ∀ N : T.Modules, Scheme.Modules.HasUnitModel N V →
        (J.invModule ≅ M ⊗ (Scheme.Modules.pullback q).obj N) → J.comap (q ⁻¹ᵁ V).ι = I := by
  let W := q ⁻¹ᵁ V
  let θ := (Scheme.Modules.restrictFunctorIsoPullback W.ι).app M
  have localLine : Scheme.Modules.IsInvertible (M.restrict W.ι) := by
    refine ⟨fun w => ?_⟩
    obtain ⟨O, hO, ⟨triv⟩⟩ := (line.pullback W.ι).exists_trivialization w
    exact ⟨O, hO, ⟨(Scheme.Modules.pullback O.ι).mapIso θ ≪≫ triv⟩⟩
  let τ :=
    (Stacks.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso q V).symm.app M ≪≫ frame
  obtain ⟨I, generate⟩ := generatorZeros (q ∣_ V) localLine τ
  refine ⟨I, ?_⟩
  rintro J hj avoid N ⟨triv⟩ e
  obtain ⟨j⟩ := Scheme.Modules.nonempty_pullback_tensor_pullback_iso_of_trivial_on_open q V M N triv
  let k := (Scheme.Modules.pullback W.ι).mapIso e ≪≫ j ≪≫ θ.symm
  let s := Scheme.Modules.pullbackUnitHom W.ι J.invModuleSection ≫ k.hom
  have cuts : Scheme.Modules.zeroSchemeIdeal s = J.comap W.ι := by
    unfold s
    erw [Scheme.Modules.zeroSchemeIdeal_comp_eq_of_retraction _ k.hom k.inv k.hom_inv_id,
      ← hj.isInvertible_invModule.comap_zeroSchemeIdeal, hj.zeroSchemeIdeal_invModuleSection]
  refine cuts.symm.trans (generate s ?_)
  intro x
  obtain ⟨y, hy, notin⟩ := avoid x.val
  let z : W.toScheme := ⟨y, show q y ∈ V by rw [hy]; exact x.property⟩
  refine ⟨z, Subtype.ext ((morphismRestrict_base_coe q V z).trans hy), ?_⟩
  rw [cuts, Scheme.IdealSheafData.support_comap]
  exact notin

/-- If every fibre meets the complement of both zero loci, the invertible
direct image determines the ideal independently of a twist from the base. -/
theorem ideal_eq_of_invertible_direct_image {X T : Scheme.{u}} (q : X ⟶ T)
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M)
    (line : Scheme.Modules.IsInvertible ((Scheme.Modules.pushforward q).obj M))
    (I J : X.IdealSheafData) (hi : I.IsInvertible) (hj : J.IsInvertible)
    (left : ∀ x : T, ∃ y, q y = x ∧ y ∉ I.support)
    (right : ∀ x : T, ∃ y, q y = x ∧ y ∉ J.support)
    (N₁ N₂ : T.Modules) (hN₁ : Scheme.Modules.IsInvertible N₁)
    (hN₂ : Scheme.Modules.IsInvertible N₂)
    (e₁ : I.invModule ≅ M ⊗ (Scheme.Modules.pullback q).obj N₁)
    (e₂ : J.invModule ≅ M ⊗ (Scheme.Modules.pullback q).obj N₂) : I = J := by
  choose A a fa using hN₁.exists_trivialization
  choose B b fb using hN₂.exists_trivialization
  choose P p fp using line.exists_trivialization
  let V := fun x : T => A x ⊓ B x ⊓ P x
  have mem (x : T) : x ∈ V x := ⟨⟨a x, b x⟩, p x⟩
  let cover : X.OpenCover := Scheme.Cover.mkOfCovers T
    (fun x => (q ⁻¹ᵁ V x).toScheme) (fun x => (q ⁻¹ᵁ V x).ι)
    (fun z => ⟨q z, ⟨z, mem (q z)⟩, rfl⟩) (fun _ => inferInstance)
  apply Stacks.GenericFlatness.idealSheafData_eq_of_comap_eq_openCover cover
  intro x
  obtain ⟨_, eq⟩ := onFrame q (V x) M hM
    (Scheme.Modules.restrictIsoOfLE inf_le_right (fp x).some)
  have restrict {N : T.Modules} {O : T.Opens} (u : Scheme.Modules.HasUnitModel N O)
      (le : V x ≤ O) : Scheme.Modules.HasUnitModel N (V x) :=
    ⟨((Scheme.Modules.restrictFunctorIsoPullback (V x).ι).app N).symm ≪≫
      Scheme.Modules.restrictIsoOfLE le u.some⟩
  exact (eq I hi left N₁ (restrict (fa x) (inf_le_left.trans inf_le_left)) e₁).trans
    (eq J hj right N₂ (restrict (fb x) (inf_le_left.trans inf_le_right)) e₂).symm

theorem relEffCartierDiv_I_eq_of_lineBundle_iso_tensor_pullback_of_forall_fibre
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec
      (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (M : (pullback c t).Modules) (hM : Scheme.Modules.IsInvertible M)
    (hfib : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H0 = 1)
    {d₁ d₂ : ℕ} (D₁ : RelEffCartierDiv c d₁ t) (D₂ : RelEffCartierDiv c d₂ t)
    (N₁ N₂ : T.Modules) (hN₁ : Scheme.Modules.IsInvertible N₁) (hN₂ :
      Scheme.Modules.IsInvertible N₂)
    (e₁ : D₁.lineBundle ≅ M ⊗ (Scheme.Modules.pullback (pullback.snd c t)).obj N₁)
    (e₂ : D₂.lineBundle ≅ M ⊗ (Scheme.Modules.pullback (pullback.snd c t)).obj N₂) :
    D₁.I = D₂.I := by
  have rank := isLocallyFreeOfRank_pushforward_of_forall_fibre R c ε h𝔉 t M hM 1 hfib
  exact ideal_eq_of_invertible_direct_image (pullback.snd c t) M hM
    ((Scheme.Modules.isLocallyFreeOfRank_one_iff_isInvertible _).mp rank)
    D₁.I D₂.I D₁.isInvertible_I D₂.isInvertible_I
    (RelEffCartierDiv.exists_snd_apply_eq_and_notMem_support c t D₁)
    (RelEffCartierDiv.exists_snd_apply_eq_and_notMem_support c t D₂)
    N₁ N₂ hN₁ hN₂ e₁ e₂

end AlgebraicGeometry.RelPicard
