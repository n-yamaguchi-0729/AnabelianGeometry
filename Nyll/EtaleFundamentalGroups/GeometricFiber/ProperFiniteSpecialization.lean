/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperPrimeToSpecialization
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.LimitPresentation
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedComposition

/-! # Finite proper specialization at every residue characteristic -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.PreGaloisCategory
open AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ProC

namespace EtaleFundamentalGroups

attribute [local instance] AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isIso

universe u v

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

/-- Every finite quotient of the geometric generic fibre of degree
invertible in the complete strict DVR descends to the original smooth
proper family. This includes all finite quotients in residue characteristic zero. -/
theorem ker_smoothProper_geometricGeneric_le_finite_kernel
    (B K Ω : Type u) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [HenselianLocalRing B] [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [IsSepClosed (IsLocalRing.ResidueField B)]
    [Field K] [Field Ω] [IsSepClosed Ω] [Algebra B K] [IsFractionRing B K]
    [Algebra K Ω] [Algebra B Ω] [IsScalarTower B K Ω]
    (c : ℕ) [CharP (IsLocalRing.ResidueField B) c]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of B))
    [IsProper f] [Smooth f] [GeometricallyConnected f] :
    let η := Spec.map (CommRingCat.ofHom (algebraMap B K))
    let fk := pullback.snd f η
    let φΩ := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
    let XΩ : Scheme.{u} := Limits.pullback φΩ fk
    let pΩ := pullback.fst φΩ fk
    let pX := pullback.snd φΩ fk ≫ pullback.fst f η
    let : ConnectedSpace XΩ := GeometricallyConnected.connectedSpace_of_subsingleton (f := pΩ)
    ∀ {E : Type u} [Field E] [IsSepClosed E] (x : Spec (.of E) ⟶ XΩ)
      {Q : Type v} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
      [Finite Q] [DiscreteTopology Q]
      (χ : π₁ᵉᵗ(x) →ₜ* Q) (_hχ : c = 0 ∨ Nat.Coprime (Nat.card Q) c),
      (fundamentalGroupHom pX x).ker ≤ χ.ker := by
  intro η fk φΩ XΩ pΩ pX hXΩ E hE hsep x Q hQ hQT hQTG hQF hQD χ hχ γ hγ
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
  obtain ⟨V, ⟨a⟩⟩ := exists_original_smoothProper_geometricGalois_cover B K Ω c f W
    (hχ.imp_right fun hCop => hCop.coprime_dvd_left hdiv)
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

/-- For residue characteristic zero the geometric generic projection of
the original complete strict DVR model is injective. -/
theorem smoothProper_geometricGeneric_injective_of_residueCharZero
    (B K Ω : Type u) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [HenselianLocalRing B] [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [IsSepClosed (IsLocalRing.ResidueField B)] [CharZero (IsLocalRing.ResidueField B)]
    [Field K] [Field Ω] [IsSepClosed Ω] [Algebra B K] [IsFractionRing B K]
    [Algebra K Ω] [Algebra B Ω] [IsScalarTower B K Ω]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of B))
    [IsProper f] [Smooth f] [GeometricallyConnected f] :
    let η := Spec.map (CommRingCat.ofHom (algebraMap B K))
    let fk := pullback.snd f η
    let φΩ := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
    let XΩ := Limits.pullback φΩ fk
    let pX := pullback.snd φΩ fk ≫ pullback.fst f η
    ∀ {E : Type u} [Field E] [IsSepClosed E] (x : Spec (.of E) ⟶ XΩ),
      Function.Injective (fundamentalGroupHom pX x) := by
  intro η fk φΩ XΩ pX E hE hSep x
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro γ hγ
  apply Subgroup.mem_bot.mpr
  let G := ProfiniteGrp.of π₁ᵉᵗ(x)
  change (γ : G) = 1
  apply ProfiniteGrp.toLimit_injective G
  apply Subtype.ext
  funext N
  change N.quotientProj γ = N.quotientProj 1
  rw [map_one]
  exact ker_smoothProper_geometricGeneric_le_finite_kernel B K Ω 0 f x
    N.quotientProj (Or.inl rfl) hγ


private theorem eq_one_of_pointTransport
    {X : Scheme.{u}} {E : Type u} [Field E]
    {x y : Spec (.of E) ⟶ X} (h : x = y) {a : π₁ᵉᵗ(x)}
    (ha : (h ▸ a : π₁ᵉᵗ(y)) = 1) : a = 1 := by
  subst y
  exact ha

/-- The finite kernel descent uses any actual Cartesian model of the
geometric generic fibre and the supplied geometric point. -/
theorem ker_smoothProper_geometricGeneric_le_finite_kernel_of_isPullback
    (B K Ω : Type u) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [HenselianLocalRing B] [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [IsSepClosed (IsLocalRing.ResidueField B)]
    [Field K] [Field Ω] [IsSepClosed Ω] [Algebra B K] [IsFractionRing B K]
    [Algebra K Ω] [Algebra B Ω] [IsScalarTower B K Ω]
    (c : ℕ) [CharP (IsLocalRing.ResidueField B) c]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of B))
    [IsProper f] [Smooth f] [GeometricallyConnected f]
    (a : Y ⟶ X) (b : Y ⟶ Spec (.of Ω))
    (h : IsPullback a b f (Spec.algebraMap B Ω))
    {E : Type u} [Field E] [IsSepClosed E] (x : Spec (.of E) ⟶ Y)
    {Q : Type v} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Finite Q] [DiscreteTopology Q]
    (χ : π₁ᵉᵗ(x) →ₜ* Q) (hχ : c = 0 ∨ Nat.Coprime (Nat.card Q) c) :
    (fundamentalGroupHom a x).ker ≤ χ.ker := by
  let η := Spec.algebraMap B K
  let fk := pullback.snd f η
  let φ := Spec.algebraMap K Ω
  let T := pullback φ fk
  let pX := pullback.snd φ fk ≫ pullback.fst f η
  have hbase : φ ≫ η = Spec.algebraMap B Ω := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun r : B →+* Ω => Spec.map (CommRingCat.ofHom r))
      (IsScalarTower.algebraMap_eq B K Ω).symm
  have hT : IsPullback pX (pullback.fst φ fk) f (Spec.algebraMap B Ω) := by
    rw [← hbase]
    exact (IsPullback.of_hasPullback φ fk).flip.paste_horiz (IsPullback.of_hasPullback f η)
  let e : Y ≅ T := h.isoIsPullback _ _ hT
  have he : e.hom ≫ pX = a := h.isoIsPullback_hom_fst _ _ hT
  let : GeometricallyConnected b :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) h inferInstance
  let : ConnectedSpace Y := GeometricallyConnected.connectedSpace_of_subsingleton (f := b)
  let : ConnectedSpace T :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := pullback.fst φ fk)
  let : (FiniteEtale.pullback e.hom).IsEquivalence := by
    unfold AlgebraicGeometry.FiniteEtale.pullback
    infer_instance
  let A := fundamentalGroupEquivOfPullbackEquivalence e.hom x
  let χ' := χ.comp (ContinuousMonoidHom.ofClass A.symm)
  intro z hz
  have hp : (x ≫ e.hom) ≫ pX = x ≫ a :=
    (Category.assoc _ _ _).trans (congrArg (x ≫ ·) he)
  have hk : fundamentalGroupHom pX (x ≫ e.hom) (A z) = 1 :=
    eq_one_of_pointTransport hp
      ((fundamentalGroupHom_comp_of_eq e.hom pX a he.symm x hp z).trans hz)
  have hval := ker_smoothProper_geometricGeneric_le_finite_kernel B K Ω c f
    (x ≫ e.hom) χ' hχ hk
  change χ (A.symm (A z)) = 1 at hval
  rw [A.symm_apply_apply] at hval
  exact hval

end EtaleFundamentalGroups
