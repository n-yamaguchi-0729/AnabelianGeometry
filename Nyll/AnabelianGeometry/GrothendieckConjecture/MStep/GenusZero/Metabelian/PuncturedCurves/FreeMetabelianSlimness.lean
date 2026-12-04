/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.OpenOuterGaloisAction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.OuterCentralizerRestriction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.GenusZero.Metabelian.PuncturedCurves.PuncturedGenusZeroIsom
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.GenusZero.Metabelian.PuncturedCurves.RationalModelRealization
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.GenusZero.Metabelian.PuncturedCurves.RationalModelScalarRigidity
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.GenusZero.Metabelian.PuncturedCurves.SplitRationalModelConstantComparison
public import Nyll.AnabelianGeometry.ProjectiveLine.ConfigurationScalarExtension
public import Nyll.ProCGroups.CrowellExactSequence.Applications.MetabelianCenter
public import Nyll.ProCGroups.FreeProC.FreeBasisComparison
public import Nyll.ProCGroups.FreeProC.MetabelianClosedSubgroupAction
public import Nyll.ProCGroups.Topologies.ContinuousOuterCongr
public import Nyll.GaloisCohomology.FieldTheory.NumberFieldFiniteGeneration

/-! # Slimness of the outer group of a nonabelian free metabelian pro-p group -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace AlgebraicCurve
open CategoryTheory CategoryTheory.Limits
open ProCGroups ProCGroups.Abelian ProCGroups.ContinuousAut ProCGroups.FreeProC
open ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients
open ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.ProjectiveLine

namespace AnabelianGeometry.WeightFiltration

local instance compactOriginalArithmeticKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

private theorem metabelian_marking_surjective
    (k : Type) [Field k] [CharZero k] (X : GenusZeroHyperbolicCurve k)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X.toScheme)
    (p : ℕ) [Fact p.Prime] : Function.Surjective (X.metabelianMarking x p) := by
  let q := arithmeticFundamentalGroupHom k (AlgebraicClosure k) X.toBase x
  intro σ
  obtain ⟨g, hg⟩ :=
    arithmeticFundamentalGroupHom_surjective k (AlgebraicClosure k) X.toBase x σ
  refine ⟨arithmeticProPMetabelianMk p q g, ?_⟩
  change arithmeticMetabelianProjection (arithmeticProPProjection p q)
    (arithmeticMetabelianMk (arithmeticProPProjection p q).toMonoidHom.ker
      (arithmeticProPMk p q.toMonoidHom.ker g)) = σ
  rw [arithmeticMetabelianProjection_apply_mk, arithmeticProPProjection_apply_mk]
  exact hg

private abbrev rationalGenericPoint
    (k : Type) [Field k] [CharZero k]
    (s : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) :=
  let X := rationalConfigurationGenusZeroHyperbolicCurve k s hs
  let b := Spec.algebraMap k (AlgebraicClosure k)
  let Y := (pullback b X.toBase : Scheme)
  Y.genericExtensionMorphism (AlgebraicClosure Y.functionField) ≫ pullback.snd b X.toBase

private theorem arithmeticOuter_eq_refl_of_stabilization
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    (s : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (p : ℕ) [Fact p.Prime] :
    let X := rationalConfigurationGenusZeroHyperbolicCurve k s hs
    let x := rationalGenericPoint k s hs
    let q := X.metabelianMarking x p
    ∀ L : OverQuotientEquiv q.toMonoidHom q.toMonoidHom,
      (∀ A : Subgroup (TopologicalAbelianization q.toMonoidHom.ker),
        IsClosed (A : Set (TopologicalAbelianization q.toMonoidHom.ker)) →
          A.map L.geometricAbelianAction.toMonoidHom = A) →
      OuterEquiv.refl q.toMonoidHom = OuterEquiv.mk L := by
  intro X x q L hL
  let R := genusZeroProPMetabelianIsomEquiv k X X x x p
  obtain ⟨g, hg⟩ := R.surjective (OuterEquiv.mk L)
  have hClass := (genusZeroProPMetabelianIsomEquiv_apply k X X x x p g).symm.trans hg
  have hAction := (congrArg OuterEquiv.geometricAbelianAction hClass).trans
    (OuterEquiv.geometricAbelianAction_mk L)
  have hg₀ := rationalConfigurationSchemeIso_eq_refl_of_preserves_closed_subgroups k s hs p g
    (fun B hB =>
      (congrArg (fun a : TopologicalAbelianization q.toMonoidHom.ker ≃ₜ*
          TopologicalAbelianization q.toMonoidHom.ker => B.map a.toMonoidHom) hAction).trans
        (hL B hB))
  let id : {J : X.toScheme ≅ X.toScheme // J.hom ≫ X.toBase = X.toBase} :=
    ⟨Iso.refl X.toScheme, Category.id_comp X.toBase⟩
  have hg_id : g = id := Subtype.ext hg₀
  have hRefl := proPMetabelianOuterOfSchemeIso_refl k X.toBase x p (inferInstance : Field.FG k)
  exact hRefl.symm.trans ((congrArg (fun J : {J : X.toScheme ≅ X.toScheme //
    J.hom ≫ X.toBase = X.toBase} =>
      proPMetabelianOuterOfSchemeIso k X.toBase X.toBase J.val J.property x x p) hg_id).symm.trans
        hClass)

private theorem exists_extension_preserving_closed_subgroups
    {P Γ V Δ : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Γ] [TopologicalSpace Γ]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
    [Group Δ] [TopologicalSpace Δ] [T2Space Δ]
    (π : P →ₜ* Γ) (H : OpenSubgroup Γ) (q : V →ₜ* Δ) (hσ : Function.Surjective q)
    (j : Δ →* Γ) (hj : Function.Injective j)
    (S : MarkedModelPreimage π q.toMonoidHom H.toSubgroup j)
    (d : π.toMonoidHom.ker ≃ₜ* π.toMonoidHom.ker)
    (hcenter : Subgroup.center π.toMonoidHom.ker = ⊥)
    (hcomm : ∀ g : P, π g ∈ H →
      Commute (MulAut.toOuter _ d.toMulEquiv)
        (MulAut.toOuter _ (MulAut.conjNormal g : MulAut π.toMonoidHom.ker)))
    (hab : ∀ A : Subgroup (TopologicalAbelianization π.toMonoidHom.ker),
      IsClosed (A : Set (TopologicalAbelianization π.toMonoidHom.ker)) →
        A.map (TopologicalAbelianization.congr d).toMonoidHom = A) :
    let K := S.geometricKernelEquiv π q.toMonoidHom H.toSubgroup j hj
    ∃ L : OverQuotientEquiv q.toMonoidHom q.toMonoidHom,
      (∀ x : q.toMonoidHom.ker, L.val x = ((K.trans d).trans K.symm x : V)) ∧
      ∀ A : Subgroup (TopologicalAbelianization q.toMonoidHom.ker),
        IsClosed (A : Set (TopologicalAbelianization q.toMonoidHom.ker)) →
          A.map L.geometricAbelianAction.toMonoidHom = A := by
  intro K
  obtain ⟨L, hL, _⟩ := existsUnique_overQuotientEquiv_of_centralizes_open_outer_action
    π H q j hj S hσ hcenter d hcomm
  refine ⟨L, hL, fun A hA => ?_⟩
  have hker : kernelContinuousMulEquiv L.val q.toMonoidHom q.toMonoidHom L.property =
      (K.trans d).trans K.symm :=
    ContinuousMulEquiv.ext fun t => Subtype.ext (hL t)
  have habel : L.geometricAbelianAction =
      TopologicalAbelianization.congr ((K.trans d).trans K.symm) :=
    congrArg TopologicalAbelianization.congr hker
  have h := abelianization_congr_preserves_closedSubgroups_of_conj K.symm d hab A hA
  exact (congrArg (fun a : TopologicalAbelianization q.toMonoidHom.ker ≃ₜ*
    TopologicalAbelianization q.toMonoidHom.ker => A.map a.toMonoidHom) habel).trans h

private theorem rationalConfiguration_inner_of_marked_preimage
    {P Γ : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Γ] [TopologicalSpace Γ] (π : P →ₜ* Γ) (H : OpenSubgroup Γ)
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    (s : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (p : ℕ) [Fact p.Prime] :
    let X := rationalConfigurationGenusZeroHyperbolicCurve k s hs
    let x := rationalGenericPoint k s hs
    let q := X.metabelianMarking x p
    let D := π.toMonoidHom.ker
    ∀ (j : Gal(AlgebraicClosure k/k) →* Γ) (_hj : Function.Injective j)
      (_S : MarkedModelPreimage π q.toMonoidHom H.toSubgroup j) (d : D ≃ₜ* D),
      Subgroup.center D = ⊥ →
      (∀ g, π g ∈ H →
        Commute (MulAut.toOuter D d.toMulEquiv)
          (MulAut.toOuter D (MulAut.conjNormal g : MulAut D))) →
      (∀ A : Subgroup (TopologicalAbelianization D),
        IsClosed (A : Set (TopologicalAbelianization D)) →
          A.map (TopologicalAbelianization.congr d).toMonoidHom = A) →
      d.toMulEquiv ∈ MulAut.innerSubgroup D := by
  intro X x q D j hj S d hcenter hcomm hab
  let : T2Space Gal(AlgebraicClosure k/k) := krullTopology_t2
  obtain ⟨L, hL, hstab⟩ := exists_extension_preserving_closed_subgroups
    π H q (metabelian_marking_surjective k X x p) j hj S d hcenter hcomm hab
  exact mem_innerSubgroup_of_arithmetic_extension_eq_refl π H q j hj S d L hL
    (arithmeticOuter_eq_refl_of_stabilization k s hs p L hstab)

private theorem rationalConfiguration_inner_of_finite_constant_action
    (s : Finset (Projectivization ℚ (ℚ × ℚ))) (hs : 3 ≤ s.card) (p : ℕ) [Fact p.Prime]
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ E] :
    let X := rationalConfigurationGenusZeroHyperbolicCurve ℚ s hs
    let x := rationalGenericPoint ℚ s hs
    let q := X.metabelianMarking x p
    let D := q.toMonoidHom.ker
    ∀ d : D ≃ₜ* D, Subgroup.center D = ⊥ →
      (∀ g, q g ∈ E.fixingSubgroup →
        Commute (MulAut.toOuter D d.toMulEquiv)
          (MulAut.toOuter D (MulAut.conjNormal g : MulAut D))) →
      (∀ A : Subgroup (TopologicalAbelianization D),
        IsClosed (A : Set (TopologicalAbelianization D)) →
          A.map (TopologicalAbelianization.congr d).toMonoidHom = A) →
      d.toMulEquiv ∈ MulAut.innerSubgroup D := by
  intro X x q D d hcenter hcomm hab
  let κ := AlgebraicClosure ℚ
  let : NumberField E := NumberField.of_module_finite ℚ E
  let : T2Space Gal(AlgebraicClosure E/E) := krullTopology_t2
  let T := configurationScalarExtension ℚ E s
  have hT : 3 ≤ T.card := (configurationScalarExtension_card ℚ E s).symm ▸ hs
  let Y := rationalConfigurationGenusZeroHyperbolicCurve E T hT
  let y := rationalGenericPoint E T hT
  let a := Y.metabelianMarking y p
  let H := nativeConstantCoverFixingGroup ℚ κ E
  have hpreimage : ∃ j : Gal(AlgebraicClosure E/E) →ₜ* Gal(κ/ℚ),
      Function.Injective j ∧ Nonempty (MarkedModelPreimage q a.toMonoidHom H.toSubgroup
        j.toMonoidHom) :=
    exists_rationalConfigurationMetabelianConstantPreimage ℚ κ E s x y p
  obtain ⟨j, hj, ⟨S⟩⟩ := hpreimage
  have hcommH : ∀ g, q g ∈ H →
      Commute (MulAut.toOuter D d.toMulEquiv)
        (MulAut.toOuter D (MulAut.conjNormal g : MulAut D)) := hcomm
  exact rationalConfiguration_inner_of_marked_preimage q H E T hT p
    j.toMonoidHom hj S d hcenter hcommH hab

private theorem nonempty_rationalConfiguration_metabelianKernelEquiv
    {P I : Type 1} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [Finite I] {p : ℕ} [Fact p.Prime] {μ : I → P}
    (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := FiniteGroupClass.pGroup p) I P μ)
    {r : ℕ} (hcard : Cardinal.mk I = r)
    (s : Finset (Projectivization ℚ (ℚ × ℚ))) (hs : 3 ≤ s.card) (hrank : s.card - 1 = r) :
    let X := rationalConfigurationGenusZeroHyperbolicCurve ℚ s hs
    let x := rationalGenericPoint ℚ s hs
    let q := X.metabelianMarking x p
    Nonempty (MaxSolvQuot P 2 ≃ₜ* q.toMonoidHom.ker) := by
  intro X x q
  let Y := (pullback (Spec.algebraMap ℚ (AlgebraicClosure ℚ)) X.toBase : Scheme)
  let z := Y.genericExtensionMorphism (AlgebraicClosure Y.functionField)
  obtain ⟨F, hF, ⟨a⟩⟩ := exists_freeProPMetabelianKernel_rationalConfiguration ℚ s
    (lt_of_lt_of_le (by decide : 0 < 3) hs) z p
  have hr : Cardinal.mk F.basis = r := by rw [hF, hrank]
  let : Finite F.basis := Cardinal.lt_aleph0_iff_finite.mp
    (hr.symm ▸ (Cardinal.natCast_lt_aleph0 (n := r)))
  let i : I ≃ F.basis := (Cardinal.eq.mp (hcard.trans hr.symm)).some
  obtain ⟨b, _⟩ := exists_freeProCEquiv_of_finite_basisEquiv hμ F.isEpimorphicallyFree i
  exact ⟨(topMaxSolvQuotCongr b 2).trans a⟩

private theorem center_and_closed_subgroups_of_free_metabelian_model
    {P I : Type 1} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [Finite I] {p : ℕ} [Fact p.Prime] {μ : I → P}
    (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := FiniteGroupClass.pGroup p) I P μ)
    {r : ℕ} (hcard : Cardinal.mk I = r) (hr : 2 ≤ r)
    {D : Type 1} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    (e : MaxSolvQuot P 2 ≃ₜ* D) (α : ContinuousAut (MaxSolvQuot P 2))
    (U : OpenSubgroup (Outer (MaxSolvQuot P 2)))
    (hφ : ∀ v ∈ U, Commute v (QuotientGroup.mk' (innerSubgroup (MaxSolvQuot P 2)) α)) :
    Subgroup.center D = ⊥ ∧
      ∀ B : Subgroup (TopologicalAbelianization D),
        IsClosed (B : Set (TopologicalAbelianization D)) →
          B.map (TopologicalAbelianization.congr
            (toContinuousMulEquiv (ContinuousAut.congr e α))).toMonoidHom = B := by
  constructor
  · have hcenter := CrowellExactSequence.center_eq_bot_freeProPMetabelian p
      (actualFreeProPBasisData hμ) hcard hr
    rw [← Subgroup.map_center_eq e, hcenter, Subgroup.map_bot]
  · obtain ⟨c, hc⟩ := exists_freeProPAbelianizationPadicEquiv p (actualFreeProPBasisData hμ)
    have hstab := metabelianAbelianization_preserves_closed_subgroups_of_centralizes_open
      hμ c hc U α hφ
    exact abelianization_congr_preserves_closedSubgroups_of_conj e (toContinuousMulEquiv α) hstab

/-- Every open subgroup of the continuous outer automorphism group of the
actual metabelian quotient of a finite-rank free pro-p group of rank at least
two has trivial centralizer. -/
theorem continuousOuter_eq_one_of_centralizes_open_freeProPMetabelian
    {P I : Type 1} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [Finite I] {p : ℕ} [Fact p.Prime] {μ : I → P}
    (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := FiniteGroupClass.pGroup p) I P μ)
    {r : ℕ} (hcard : Cardinal.mk I = r) (hr : 2 ≤ r)
    (U : OpenSubgroup (Outer (MaxSolvQuot P 2))) (φ : Outer (MaxSolvQuot P 2))
    (hφ : ∀ v ∈ U, Commute v φ) : φ = 1 := by
  classical
  let M := MaxSolvQuot P 2
  obtain ⟨α, rfl⟩ := QuotientGroup.mk'_surjective (innerSubgroup M) φ
  let s := rationalIntegerPunctures ℚ (r + 1)
  have hs : s.card = r + 1 := rationalIntegerPunctures_card ℚ (r + 1)
  have hs₃ : 3 ≤ s.card := by omega
  have hs_rank : s.card - 1 = r := by rw [hs, Nat.add_sub_cancel]
  let X := rationalConfigurationGenusZeroHyperbolicCurve ℚ s hs₃
  let x := rationalGenericPoint ℚ s hs₃
  let q := X.metabelianMarking x p
  let D := q.toMonoidHom.ker
  obtain ⟨e⟩ := nonempty_rationalConfiguration_metabelianKernelEquiv hμ hcard s hs₃ hs_rank
  let δ := ContinuousAut.congr e α
  let δ₀ := toContinuousMulEquiv δ
  let J := outerCongr e
  obtain ⟨E, hE, hEδ⟩ := exists_finiteIntermediateField_of_open_outer_action_conjugate q
    (metabelian_marking_surjective ℚ X x p) e α U hφ
  let : FiniteDimensional ℚ E := hE
  obtain ⟨hc, hab⟩ := center_and_closed_subgroups_of_free_metabelian_model
    hμ hcard hr e α U hφ
  have hinner : δ ∈ innerSubgroup D :=
    rationalConfiguration_inner_of_finite_constant_action s hs₃ p E δ₀ hc hEδ hab
  apply J.injective
  calc
    _ = QuotientGroup.mk' (innerSubgroup D) δ := outerCongr_mk e α
    _ = 1 := (QuotientGroup.eq_one_iff _).mpr hinner
    _ = J 1 := (map_one J).symm

/-- In particular the center of each open subgroup is trivial, so the
continuous outer automorphism group is slim. -/
theorem center_eq_bot_openSubgroup_freeProPMetabelianOuter
    {P I : Type 1} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [Finite I] {p : ℕ} [Fact p.Prime] {μ : I → P}
    (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := FiniteGroupClass.pGroup p) I P μ)
    {r : ℕ} (hcard : Cardinal.mk I = r) (hr : 2 ≤ r)
    (U : OpenSubgroup (Outer (MaxSolvQuot P 2))) :
    Subgroup.center U = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro a ha
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply continuousOuter_eq_one_of_centralizes_open_freeProPMetabelian hμ hcard hr U
  intro v hv
  exact congrArg Subtype.val (Subgroup.mem_center_iff.mp ha ⟨v, hv⟩)

end AnabelianGeometry.WeightFiltration
