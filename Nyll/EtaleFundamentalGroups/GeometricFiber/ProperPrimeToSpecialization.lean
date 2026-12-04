/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.BaseChange.SmoothProperGeometricExtension
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteFiniteDVRBaseChange
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalFundamentalGroup
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverImage
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteGeometricSpecializationSurjective
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualFiniteDescent

/-! # Descent to the original proper family for prime-to-characteristic covers -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.PreGaloisCategory
open AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ProC

namespace EtaleFundamentalGroups

universe u

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

/-- A geometric generic Galois cover of order invertible at a complete
strict DVR is pulled back from the original smooth proper family. The
finite ramified extension used to construct its normalization is eliminated
by the actual proper base change equivalence on covers. -/
theorem exists_original_smoothProper_geometricGalois_cover
    (B K Ω : Type u) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [HenselianLocalRing B] [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [IsSepClosed (IsLocalRing.ResidueField B)]
    [Field K] [Field Ω] [IsSepClosed Ω] [Algebra B K] [IsFractionRing B K]
    [Algebra K Ω] [Algebra B Ω] [IsScalarTower B K Ω]
    (c : ℕ) [CharP (IsLocalRing.ResidueField B) c]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of B))
    [IsProper f] [Smooth f] [GeometricallyConnected f] :
    let η := Spec.map (CommRingCat.ofHom (algebraMap B K))
    let Xk : Scheme.{u} := Limits.pullback f η
    let fk : Xk ⟶ Spec (.of K) := pullback.snd f η
    let φΩ := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
    let XΩ : Scheme.{u} := Limits.pullback φΩ fk
    let pΩ : XΩ ⟶ Spec (.of Ω) := pullback.fst φΩ fk
    let pX : XΩ ⟶ X := pullback.snd φΩ fk ≫ pullback.fst f η
    let : ConnectedSpace XΩ := GeometricallyConnected.connectedSpace_of_subsingleton (f := pΩ)
    ∀ (Z : FiniteEtale XΩ) [IsGalois Z],
      (c = 0 ∨ Nat.Coprime (Nat.card (Aut Z)) c) →
      ∃ V : FiniteEtale X, Nonempty ((FiniteEtale.pullback pX).obj V ≅ Z) := by
  intro η Xk fk φΩ XΩ pΩ pX hXΩ Z hZ hdegree
  obtain ⟨W, hCommW, hDomainW, hDVRW, hAlgW, hFinW, hHensW, hSepW,
    ϑ, _, X', r, f', hs, q, hqr, _, T, ⟨eT⟩⟩ :=
    exists_finite_strictHenselianDVR_smoothProperGalois_extension B K Ω c f Z hdegree
  have hinj : Function.Injective (algebraMap B W) := by
    intro a b he
    apply IsFractionRing.injective B K
    apply (algebraMap K Ω).injective
    have h := congrArg ϑ he
    rw [ϑ.commutes, ϑ.commutes, IsScalarTower.algebraMap_apply B K Ω,
      IsScalarTower.algebraMap_apply B K Ω] at h
    exact h
  let : (FiniteEtale.pullback r).IsEquivalence :=
    pullback_isEquivalence_of_finiteCompleteStrictDVRBaseChange hinj f f' r hs
  obtain ⟨V, ⟨eV⟩⟩ := Functor.EssSurj.mem_essImage (FiniteEtale.pullback r) T
  exact ⟨V, ⟨(finiteEtalePullbackCompObjIso q r pX hqr V).symm ≪≫
    (FiniteEtale.pullback q).mapIso eV ≪≫ eT⟩⟩

/-- Every element killed by the geometric generic projection to the original
proper family is killed by every finite prime-to-characteristic quotient. -/
theorem ker_smoothProper_geometricGeneric_le_primeToResidualCore
    (B K Ω : Type u) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [HenselianLocalRing B] [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [IsSepClosed (IsLocalRing.ResidueField B)]
    [Field K] [Field Ω] [IsSepClosed Ω] [Algebra B K] [IsFractionRing B K]
    [Algebra K Ω] [Algebra B Ω] [IsScalarTower B K Ω]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField B) p]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of B))
    [IsProper f] [Smooth f] [GeometricallyConnected f] :
    let η := Spec.map (CommRingCat.ofHom (algebraMap B K))
    let fk := pullback.snd f η
    let φΩ := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
    let XΩ : Scheme.{u} := Limits.pullback φΩ fk
    let pΩ := pullback.fst φΩ fk
    let pX := pullback.snd φΩ fk ≫ pullback.fst f η
    let : ConnectedSpace XΩ := GeometricallyConnected.connectedSpace_of_subsingleton (f := pΩ)
    ∀ {E : Type u} [Field E] [IsSepClosed E] (x : Spec (.of E) ⟶ XΩ),
      (fundamentalGroupHom pX x).toMonoidHom.ker ≤
        proCResidualCore (FiniteGroupClass.sigmaGroup ({p}ᶜ : Set ℕ)) π₁ᵉᵗ(x) := by
  intro η fk φΩ XΩ pΩ pX hXΩ E hE hsep x γ hγ
  apply (mem_proCResidualCore_iff_finite_quotients
    (FiniteGroupClass.sigmaGroup_fullFormation ({p}ᶜ : Set ℕ)) γ).mpr
  intro Q _ _ _ hQ χ _hχ
  let : Finite Q := hQ.1
  let N := OpenNormalSubgroup.ker χ
  obtain ⟨W, hW, y, hy, e, hcard, he⟩ :=
    exists_galoisCover_lift_fundamentalGroup_equiv_openNormal_compatible x N
  let : IsGalois W := hW
  let z := (fiberObjEquivHom x W).symm (Over.homMk y hy)
  have hdiv : Nat.card (Aut W) ∣ Nat.card Q := by
    rw [Nat.card_congr (evaluationEquivOfIsGalois (fiber x) W z), hcard]
    change χ.toMonoidHom.ker.index ∣ Nat.card Q
    rw [Subgroup.index_ker]
    exact χ.toMonoidHom.range.card_subgroup_dvd_card
  have hp : p.Prime := Fact.out
  have hnot : ¬ p ∣ Nat.card (Aut W) := fun h =>
    hQ.2 p hp (not_not.mpr rfl) (h.trans hdiv)
  have hcoprime : (Nat.card (Aut W)).Coprime p := (hp.coprime_iff_not_dvd.mpr hnot).symm
  obtain ⟨V, ⟨a⟩⟩ := exists_original_smoothProper_geometricGalois_cover B K Ω p f W
    (Or.inr hcoprime)
  let w := (fiber x).map a.inv z
  have hw : γ • w = w := by
    apply (ConcreteCategory.bijective_of_isIso ((pullbackFiberIso pX x).hom.app V)).injective
    change (pullbackFiberIso pX x).hom.app V
      (γ.asIso.hom.app ((FiniteEtale.pullback pX).obj V) w) = _
    have hg : fundamentalGroupHom pX x γ = 1 := hγ
    rw [pullbackFiberIso_hom_fundamentalGroupHom_apply, hg]
    rfl
  have hz : γ • z = z := by
    apply (ConcreteCategory.bijective_of_isIso ((fiber x).map a.inv)).injective
    exact (mulAction_naturality (fiber x) γ a.inv z).symm.trans hw
  have hstab : γ ∈ MulAction.stabilizer π₁ᵉᵗ(x) z := hz
  rw [← pointedFundamentalGroupHom_range_eq_stabilizer W y x hy] at hstab
  obtain ⟨v, hv⟩ := hstab
  have hval : (e v).val = γ :=
    (he v).trans ((pointedFundamentalGroupHom_apply W.hom y x hy v).symm.trans hv)
  exact hval ▸ (e v).property

/-- Actual geometric specialization of a smooth proper family over a
complete strict DVR is an isomorphism on the maximal prime-to-p quotients.
The generic fibre is formed by extending the fraction-field fibre to Ω. -/
theorem properComplete_geometricSpecialization_primeTo_bijective
    (B K Ω : Type u) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [HenselianLocalRing B] [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [IsSepClosed (IsLocalRing.ResidueField B)]
    [Field K] [Field Ω] [IsSepClosed Ω] [Algebra B K] [IsFractionRing B K]
    [Algebra K Ω] [Algebra B Ω] [IsScalarTower B K Ω]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField B) p]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of B))
    [IsProper f] [Smooth f] [GeometricallyConnected f]
    {k Eₛ : Type u} [Field k] [IsSepClosed k] [Field Eₛ]
    (s : Spec (.of k) ⟶ Spec (.of B)) (ι : IsLocalRing.ResidueField B →+* k)
    (hs : s = Spec.map (CommRingCat.ofHom ι) ≫
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)))
    (xₛ : Spec (.of Eₛ) ⟶ Limits.pullback f s) :
    let η := Spec.map (CommRingCat.ofHom (algebraMap B K))
    let fk := pullback.snd f η
    let φΩ := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
    let XΩ : Scheme.{u} := Limits.pullback φΩ fk
    let pX := pullback.snd φΩ fk ≫ pullback.fst f η
    ∀ {E : Type u} [Field E] [IsSepClosed E] (x : Spec (.of E) ⟶ XΩ)
      (t : fiber (x ≫ pX) ≅ fiber (xₛ ≫ pullback.fst f s)),
      let sp := (ContinuousMonoidHom.toContinuousMonoidHom
        (fundamentalGroupEquivProperCompleteGeometricClosedFiber B f s ι hs xₛ).symm).comp
          ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
            (fundamentalGroupHom pX x))
      Function.Bijective (residualQuotientMap
        (FiniteGroupClass.sigmaGroup_fullFormation ({p}ᶜ : Set ℕ)).hereditary sp) := by
  intro η fk φΩ XΩ pX E hE hsep x t sp
  let ηΩ := Spec.map (CommRingCat.ofHom (algebraMap B Ω))
  have hbase : φΩ ≫ η = ηΩ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun r : B →+* Ω => Spec.map (CommRingCat.ofHom r))
      (IsScalarTower.algebraMap_eq B K Ω).symm
  have hcart : IsPullback pX (pullback.fst φΩ fk) f ηΩ := by
    rw [← hbase]
    exact (IsPullback.of_hasPullback φΩ fk).flip.paste_horiz (IsPullback.of_hasPullback f η)
  let e := hcart.isoPullback
  let π := pullback.fst f ηΩ
  have hpX : e.hom ≫ π = pX := hcart.isoPullback_hom_fst
  let : ConnectedSpace XΩ :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := pullback.fst φΩ fk)
  let : ConnectedSpace (Limits.pullback f ηΩ : Scheme) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := pullback.snd f ηΩ)
  let : (FiniteEtale.pullback e.hom).IsEquivalence :=
    (MorphismProperty.Over.pullbackIso (@IsFiniteEtale) ⊤ e.symm).isEquivalence_functor
  have he := (fundamentalGroupHom_bijective_of_pullback_isEquivalence e.hom x).2
  have hπ := fundamentalGroupHom_smoothProper_fiberFst_surjective_of_strictHenselian
    B f ηΩ (x ≫ e.hom)
  have hpoint : (x ≫ e.hom) ≫ π = x ≫ pX :=
    (Category.assoc _ _ _).trans (congrArg (x ≫ ·) hpX)
  have hpXsurj : Function.Surjective (fundamentalGroupHom pX x) := by
    intro w
    let transport := Equiv.cast (congrArg (fun y => π₁ᵉᵗ(y)) hpoint)
    obtain ⟨v, rfl⟩ := transport.surjective w
    obtain ⟨u, rfl⟩ := hπ v
    obtain ⟨γ, rfl⟩ := he u
    refine ⟨γ, ?_⟩
    have castPoint {y z : Spec (.of E) ⟶ X} (h : y = z) (v : π₁ᵉᵗ(y)) :
        Equiv.cast (congrArg (fun a => π₁ᵉᵗ(a)) h) v = h ▸ v := by
      cases h
      rfl
    have hcast (v : π₁ᵉᵗ((x ≫ e.hom) ≫ π)) : transport v = hpoint ▸ v := castPoint hpoint v
    rw [hcast]
    exact (fundamentalGroupHom_comp_of_eq e.hom π pX hpX.symm x hpoint γ).symm
  let ep := fundamentalGroupEquivProperCompleteGeometricClosedFiber B f s ι hs xₛ
  have hsp : Function.Surjective sp :=
    ep.symm.surjective.comp ((continuousConjAut t).surjective.comp hpXsurj)
  let C := FiniteGroupClass.sigmaGroup_fullFormation ({p}ᶜ : Set ℕ)
  refine ⟨(residualQuotientMap_injective_iff_ker_le C sp hsp).mpr ?_,
    residualQuotientMap_surjective C.hereditary sp hsp⟩
  intro γ hγ
  apply ker_smoothProper_geometricGeneric_le_primeToResidualCore B K Ω p f x
  apply (continuousConjAut t).injective
  apply ep.symm.injective
  change sp γ = ep.symm ((continuousConjAut t) 1)
  rw [map_one, map_one]
  exact hγ

end EtaleFundamentalGroups
