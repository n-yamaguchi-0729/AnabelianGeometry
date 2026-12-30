/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.SetTheory.Cardinal.ENat
public import Mathlib.Tactic.Set
public import Nyll.SchemeTheory.FunctionFields.Functoriality
public import Nyll.SchemeTheory.FunctionFields.ScalarFunctoriality
public import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra
public import Nyll.SchemeTheory.RingTheory.FieldExtensions.Transcendence
public import Nyll.ValuedFieldTheory.Valuation.ResidueTranscendence
public import Nyll.SchemeTheory.Morphisms.AffineCompactification
public import Nyll.SchemeTheory.LocalGeometry.Dimension
public import Nyll.SchemeTheory.Morphisms.OpenImmersionCriteria
import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ResidueField

import StacksFrontier.AlgebraicGeometry.Morphisms.Valuative.Extension
import StacksFrontier.AlgebraicGeometry.NagataCompactification.Basic
import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Variety
import StacksFrontier.RingTheory.DiscreteValuationRing.TFAE
import StacksFrontier.AlgebraicGeometry.Blowup.CartierBoundaryDivisorReduction
import StacksFrontier.AlgebraicGeometry.Blowup.AdmissibleSurjective
import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.SchemeTheoreticallyDense
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Codimension

/-!
# Valuation models and codimension-one boundaries

Proper birational maps preserve normal codimension-one stalks. Valuation rings of
function fields produce proper models with codimension-one centers and detect the
boundary of a nonproper variety. Function-field maps and section algebras use their
existing canonical owners.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology
open AlgebraicCurve

universe u

namespace SchemeTheory.ValuativeProperness

/-- The normal one-dimensional local criterion, Stacks Tag 00PD. -/
theorem StalkValuations.valuationRing_of_ringKrullDim_eq_one
    {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    (h1 : ringKrullDim R = 1) (hn : IsIntegrallyClosed R) : ValuationRing R := by
  have crit := (isDiscreteValuationRing_tfae R).out 5 2
  obtain ⟨_, h, _⟩ := crit.mp ⟨inferInstance, inferInstance, inferInstance, hn, h1⟩
  exact h

/-- Passing to an open restriction does not change the local homomorphism up to iso. -/
theorem NormalCompactification.isIso_stalkMap_of_isIso_morphismRestrict
    {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Y.Opens)
    [IsIso (g ∣_ U)] (x : X) (hx : g.base x ∈ U) : IsIso (g.stalkMap x) := by
  let i := (g ⁻¹ᵁ U).ι
  let t : (g ⁻¹ᵁ U).toScheme := ⟨x, hx⟩
  have : IsIso (g.stalkMap (i t) ≫ i.stalkMap t) := by
    have iso : IsIso ((i ≫ g).stalkMap t) := by
      rw [show i ≫ g = _ from (morphismRestrict_ι g U).symm]
      infer_instance
    erw [Scheme.Hom.stalkMap_comp] at iso
    exact iso
  exact IsIso.of_isIso_comp_right (g.stalkMap (i t)) (i.stalkMap t)

end SchemeTheory.ValuativeProperness

namespace AlgebraicGeometry

/-- Extend the inverse section across the given point. Its dominance gives
injectivity on stalks and the section identity gives surjectivity. -/
theorem
    exists_base_eq_isIso_stalkMap_of_isProper_of_ringKrullDim_stalk_eq_one
    {k : Type u} [Field k] {P' P : Scheme.{u}} (p : P ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p]
    [IsIntegral P] [IsIntegral P'] (π : P' ⟶ P) [IsProper π]
    (W : P.Opens) (hW : (W : Set P).Nonempty) [IsIso (π ∣_ W)]
    (w : P) (hw₁ : ringKrullDim (P.presheaf.stalk w) = 1)
    (hwn : IsIntegrallyClosed (P.presheaf.stalk w)) :
    ∃ w' : P', π.base w' = w ∧ IsIso (π.stalkMap w') := by
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian P := ⟨⟩
  have : ValuationRing (P.presheaf.stalk w) :=
    SchemeTheory.ValuativeProperness.StalkValuations.valuationRing_of_ringKrullDim_eq_one hw₁ hwn
  let r := π ∣_ W
  let j := (π ⁻¹ᵁ W).ι
  have start : (inv r ≫ j) ≫ π = W.ι ≫ 𝟙 P := by
    rw [Category.assoc, show j ≫ π = r ≫ W.ι from (morphismRestrict_ι π W).symm,
      IsIso.inv_hom_id_assoc, Category.comp_id]
  obtain ⟨V, sub, hw, s, base, agree⟩ := exists_open_extension_of_valuationRing_stalk
    (𝟙 P) π w W (inv r ≫ j) start (W.isOpen.dense hW w) (.inr inferInstance)
  rw [Category.comp_id] at base
  let t : V.toScheme := ⟨w, hw⟩
  have : Nonempty V.toScheme := ⟨t⟩
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  have dom : IsDominant (P.homOfLE sub ≫ s) := by
    rw [agree]
    have ne : (π ⁻¹ᵁ W : Set P').Nonempty := by
      obtain ⟨x, hx⟩ := hW
      exact ⟨j (inv r ⟨x, hx⟩), (inv r ⟨x, hx⟩).property⟩
    have : IsDominant j := AlgebraicGeometry.Opens.isDominant_ι ((π ⁻¹ᵁ W).isOpen.dense ne)
    infer_instance
  have : IsDominant s := IsDominant.of_comp (P.homOfLE sub) s
  have composite : IsIso (π.stalkMap (s t) ≫ s.stalkMap t) := by
    have iso : IsIso ((s ≫ π).stalkMap t) := by rw [base]; infer_instance
    erw [Scheme.Hom.stalkMap_comp] at iso
    exact iso
  have : IsIso (s.stalkMap t) := by
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩
    · intro a b hab
      apply IsFractionRing.injective (P'.presheaf.stalk (s t)) P'.functionField
      apply (s.denseFieldMap s.denseRange).injective
      rw [s.functionFieldMap_algebraMap_stalk, s.functionFieldMap_algebraMap_stalk, hab]
    · intro a
      obtain ⟨b, hb⟩ := (ConcreteCategory.bijective_of_isIso
        (π.stalkMap (s t) ≫ s.stalkMap t)).surjective a
      exact ⟨π.stalkMap (s t) b, hb⟩
  exact ⟨s t, congrArg (fun m : V.toScheme ⟶ P => m t) base,
    IsIso.of_isIso_comp_right (π.stalkMap (s t)) (s.stalkMap t)⟩

/-- Normalize the integral compactification. Over the full normal source
the normalization is an isomorphism. -/
theorem
    exists_isProper_isIntegrallyClosed_stalk_isOpenImmersion_comp_eq_of_isSeparated
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    ∃ (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k)) (D : P.Opens)
      (τ : (D : Scheme.{u}) ⟶ X) (V : X.Opens) (ι : (V : Scheme.{u}) ⟶ (D : Scheme.{u})),
      IsProper p ∧ IsIntegral P ∧ (∀ y : P, IsIntegrallyClosed (P.presheaf.stalk y)) ∧
      IsProper τ ∧ τ ≫ f = D.ι ≫ p ∧
      Nonempty (V : Scheme.{u}) ∧ IsOpenImmersion ι ∧ ι ≫ τ = V.ι := by
  obtain ⟨c, hc⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace f
  let j := c.immersion.toImage
  let q := c.immersion.imageι ≫ c.toBase
  have hq : j ≫ q = f := by
    dsimp only [j, q]
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, c.immersion_toBase]
  have : IsIntegral (Over.mk f).left := inferInstanceAs (IsIntegral X)
  have : IsIntegral c.immersion.image := c.immersion.isIntegral_image
  obtain ⟨P, ν, integral, normal, finite, _, _, restrict⟩ :=
    exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral k q
  have : IsIso (ν ∣_ j.opensRange) := by
    apply restrict
    rintro _ ⟨x, rfl⟩
    have : IsIntegrallyClosed ((Over.mk f).left.presheaf.stalk x) := hX x
    exact IsIntegrallyClosed.of_equiv (asIso (j.stalkMap x)).symm.commRingCatIsoToRingEquiv
  let τ := (ν ∣_ j.opensRange) ≫ j.isoOpensRange.inv
  have : IsIso τ := inferInstance
  have : Nonempty (⊤ : X.Opens).toScheme := ⟨X.topIso.inv (Classical.choice inferInstance)⟩
  refine ⟨P, ν ≫ q, ν ⁻¹ᵁ j.opensRange, τ, ⊤, (⊤ : X.Opens).ι ≫ inv τ, inferInstance,
    integral, normal, inferInstance, ?_, inferInstance, inferInstance, ?_⟩
  · have fac : τ ≫ j = (ν ⁻¹ᵁ j.opensRange).ι ≫ ν := by
      unfold τ
      rw [Category.assoc, j.isoOpensRange_inv_comp]
      exact morphismRestrict_ι _ _
    exact (congrArg (τ ≫ ·) hq.symm).trans ((Category.assoc τ j q).symm.trans
      ((congrArg (· ≫ q) fac).trans (Category.assoc _ _ _)))
  · rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

private theorem finite_residue_trdeg {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) :
    let : Algebra k (X.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
    ∃ n : ℕ, Algebra.trdeg k (X.residueField x) = n := by
  intro alg
  have : FinTrdeg k (X.residueField x) := residueField_finTrdeg k f x
  exact Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k (X.residueField x))

private theorem point_dimensions {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) :
    let : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
    let : Algebra k (X.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
    ∃ n m : ℕ, Algebra.trdeg k X.functionField = n ∧
      Algebra.trdeg k (X.residueField x) = m ∧ topologicalKrullDim X = n ∧
      ringKrullDim (X.presheaf.stalk x) + (m : WithBot ℕ∞) = n := by
  intro algF algx
  let η := genericPoint X
  let : Algebra k (X.residueField η) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation η).hom.toAlgebra
  let ρ : X.functionField →+* X.residueField η := (X.residue η).hom
  let e : X.functionField ≃ₐ[k] X.residueField η :=
    AlgEquiv.ofCommutes (e := RingEquiv.ofBijective ρ
      ⟨ρ.injective, IsLocalRing.residue_surjective⟩) (fun _ => rfl)
  obtain ⟨n, hn⟩ := finite_residue_trdeg f η
  obtain ⟨m, hm⟩ := finite_residue_trdeg f x
  have dim : topologicalKrullDim X = n := by
    have ht : topologicalKrullDim X =
        (Cardinal.toENat (Algebra.trdeg k (X.residueField η)) : WithBot ℕ∞) :=
      topologicalKrullDim_eq_trdeg_residueField k X f η (genericPoint_spec X)
    rw [ht, hn, Cardinal.toENat_nat]
    rfl
  refine ⟨n, m, e.trdeg_eq.trans hn, hm, dim, ?_⟩
  have res : (Cardinal.toENat (Algebra.trdeg k (X.residueField x)) : WithBot ℕ∞) =
      topologicalKrullDim ↥(closure ({x} : Set X)) :=
    toENat_trdeg_residueField_eq_topologicalKrullDim_closure f x
  have add := ringKrullDim_stalk_add_topologicalKrullDim_closure_of_isIntegral f x
  rw [← res, hm, Cardinal.toENat_nat, dim] at add
  exact add

private theorem nontrivial_centre {R F : Type u} [CommRing R] [IsLocalRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] (O : ValuationSubring F)
    (σ : R →+* O) [IsLocalHom σ] (eq : O.subtype.comp σ = algebraMap R F)
    (h : ringKrullDim R ≠ 0) : O ≠ ⊤ := by
  intro ht
  have : IsLocalHom O.subtype := IsLocalHom.of_surjective _ fun a =>
    ⟨⟨a, by rw [ht]; exact ValuationSubring.mem_top _⟩, rfl⟩
  have : IsLocalHom (algebraMap R F) := by
    rw [← eq]
    exact RingHom.isLocalHom_comp O.subtype σ
  apply h
  apply ringKrullDim_eq_zero_of_isField
  apply IsLocalRing.isField_iff_maximalIdeal_eq.mpr
  rw [← IsLocalRing.maximalIdeal_comap (algebraMap R F),
    IsLocalRing.isField_iff_maximalIdeal_eq.mp (Field.toIsField F),
    ← RingHom.ker_eq_comap_bot]
  exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R F)

/-- The centre in the target is computed by restricting the canonical valuation
of the height-one stalk. The residue dimensions on both schemes are finite. -/
theorem
    exists_valuationSubring_functionField_of_ringKrullDim_stalk_eq_one
    {k : Type u} [Field k] {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
    [IsIntegral X] [LocallyOfFiniteType fX] [QuasiCompact fX] [IsIntegral Y] [IsProper fY]
    (U : X.Opens) (α : (U : Scheme.{u}) ⟶ Y) (hα : α ≫ fY = U.ι ≫ fX) (hdom : DenseRange α.base)
    (z : X) (hzU : z ∈ U) (hz₁ : ringKrullDim (X.presheaf.stalk z) = 1)
    (hzn : IsIntegrallyClosed (X.presheaf.stalk z))
    (hnd : ringKrullDim (Y.presheaf.stalk (α.base ⟨z, hzU⟩)) ≠ 0) :
    ∃ (O : ValuationSubring Y.functionField) (_ : O ≠ ⊤) (ℓ₀ : Spec (CommRingCat.of O) ⟶ Y)
      (_ : Spec.map (CommRingCat.ofHom (algebraMap O Y.functionField)) ≫ ℓ₀ =
        Y.fromSpecStalk (genericPoint Y))
      (d : ℕ) (_ : ((d + 1 : ℕ) : WithBot ℕ∞) = topologicalKrullDim Y)
      (g : Fin d → Y.functionField) (_ : ∀ i, g i ∈ O)
      (_ : ∀ Q : MvPolynomial (Fin d) k,
        O.valuation (Q.eval₂ ((Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom.comp
          (fY.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)) g) < 1 → Q = 0)
      (φ : CommRingCat.of O ⟶ X.presheaf.stalk z),
      IsLocalHom φ.hom ∧ Spec.map φ ≫ ℓ₀ = U.fromSpecStalkOfMem z hzU ≫ α := by
  let V := U.toScheme
  let v : V := ⟨z, hzU⟩
  let y := α v
  have : Nonempty V := ⟨v⟩
  have : IsIntegral V := isIntegral_of_isOpenImmersion U.ι
  let R := V.presheaf.stalk v
  let S := Y.presheaf.stalk y
  let a : X.presheaf.stalk z ≅ R := (U.stalkIso v).symm
  have dr : ringKrullDim R = 1 :=
    (ringKrullDim_eq_of_ringEquiv a.commRingCatIsoToRingEquiv).symm.trans hz₁
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ fX)
  have : IsIntegrallyClosed (X.presheaf.stalk z) := hzn
  have : ValuationRing R :=
    SchemeTheory.ValuativeProperness.StalkValuations.valuationRing_of_ringKrullDim_eq_one dr
      (IsIntegrallyClosed.of_equiv a.commRingCatIsoToRingEquiv)
  let B := (ValuationRing.valuation R V.functionField).valuationSubring
  let b : R ≃+* B := ValuationRing.equivInteger R V.functionField
  let ψ := α.denseFieldMap hdom
  let O := B.comap ψ
  let φ := b.symm.toRingHom.comp (B.comapHom ψ)
  have : IsLocalHom b.symm.toRingHom := IsLocalHom.of_surjective _ b.symm.surjective
  have : IsLocalHom φ := RingHom.isLocalHom_comp b.symm.toRingHom (B.comapHom ψ)
  have compat (t : S) : ψ (algebraMap S Y.functionField t) =
      ((b ((α.stalkMap v).hom t) : B) : V.functionField) :=
    α.functionFieldMap_algebraMap_stalk hdom v t
  let σ : S →+* O := (algebraMap S Y.functionField).codRestrict O.toSubring
    (fun t => ValuationSubring.mem_comap.mpr (by rw [compat]; exact (b _).property))
  have factor : φ.comp σ = (α.stalkMap v).hom := by
    apply RingHom.ext
    intro t
    change b.symm (B.comapHom ψ (σ t)) = _
    apply b.injective
    rw [b.apply_symm_apply]
    exact Subtype.ext (compat t)
  have : IsLocalHom (φ.comp σ) := by rw [factor]; infer_instance
  have : IsLocalHom σ := isLocalHom_of_comp σ φ
  let centre := Spec.map (CommRingCat.ofHom σ) ≫ Y.fromSpecStalk y
  refine ⟨O, nontrivial_centre O σ rfl hnd, centre, ?_, ?_⟩
  · dsimp only [centre]
    rw [← Spec.map_comp_assoc]
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes y)
  let f := U.ι ≫ fX
  let : Algebra k V.functionField := (baseToFunctionField f).toAlgebra
  let : Algebra k Y.functionField := (baseToFunctionField fY).toAlgebra
  let : Algebra Y.functionField V.functionField := ψ.toAlgebra
  have : IsScalarTower k Y.functionField V.functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    exact (congrArg (fun g : V ⟶ Spec (.of k) => baseToFunctionField g c) hα.symm).trans
      (Scheme.Hom.functionFieldMap_baseToFunctionField fY α hdom c).symm
  let : Algebra k (V.residueField v) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ V.Γevaluation v).hom.toAlgebra
  obtain ⟨n, m, hn, hm, _, add⟩ := point_dimensions f v
  obtain ⟨d, l, hd, _, dim, sum⟩ := point_dimensions fY y
  have hm' : 1 + m = n := by
    rw [dr] at add
    exact_mod_cast add
  have hd' : d ≠ 0 := by
    intro zero
    rw [zero, Nat.cast_zero] at sum
    exact hnd (le_antisymm ((le_add_of_nonneg_right (Nat.cast_nonneg l)).trans sum.le)
      ringKrullDim_nonneg_of_nontrivial)
  let g : k →+* R := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
    V.presheaf.germ ⊤ v trivial).hom
  have stored (c : k) : ((b (g c) : B) : V.functionField) = algebraMap k V.functionField c := by
    have : Nonempty (⊤ : V.Opens) := ⟨⟨v, trivial⟩⟩
    exact V.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := v) trivial
      (f.appTop ((Scheme.ΓSpecIso (.of k)).inv c))
  have hk (c : k) : algebraMap k V.functionField c ∈ B :=
    (stored c) ▸ (b (g c)).property
  let ρ := (algebraMap k V.functionField).codRestrict B.toSubring hk
  let : Algebra k (IsLocalRing.ResidueField B) := ((IsLocalRing.residue B).comp ρ).toAlgebra
  let e : V.residueField v ≃ₐ[k] IsLocalRing.ResidueField B :=
    AlgEquiv.ofCommutes (e := IsLocalRing.ResidueField.mapEquiv b)
      (fun c => congrArg (IsLocalRing.residue B) (show b (g c) = ρ c from Subtype.ext (stored c)))
  have bound : ((n - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg k (IsLocalRing.ResidueField B) := by
    rw [← e.trdeg_eq, hm, show n - 1 = m by omega]
  have restriction := ValuationSubring.le_trdeg_residueField_comap_of_le_trdeg_residueField
    B hk d n hd hn bound
  have constants (c : k) : baseToFunctionField fY c ∈ O := by
    apply ValuationSubring.mem_comap.mpr
    change algebraMap Y.functionField V.functionField (algebraMap k Y.functionField c) ∈ B
    rw [← IsScalarTower.algebraMap_apply]
    exact hk c
  obtain ⟨w, hw, hi⟩ := ValuationSubring.exists_algebraicIndependent_residue_of_le_trdeg
    (baseToFunctionField fY) O constants (d := d - 1) restriction
  let t := CommRingCat.ofHom φ
  refine ⟨d - 1, ?_, w, hw, ?_, t ≫ a.inv, ?_, ?_⟩
  · rw [show d - 1 + 1 = d by omega, dim]
  · exact ValuationSubring.eq_zero_of_valuation_eval2_lt_one (baseToFunctionField fY) O
      constants w hw hi
  · have : IsLocalHom a.inv.hom := IsLocalHom.of_surjective _
      (ConcreteCategory.bijective_of_isIso a.inv).surjective
    exact RingHom.isLocalHom_comp a.inv.hom φ
  · have h : Spec.map t ≫ centre = V.fromSpecStalk v ≫ α := by
      dsimp only [centre, t]
      rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, factor]
      exact Scheme.SpecMap_stalkMap_fromSpecStalk α (x := v)
    rw [Spec.map_comp, Category.assoc, h]
    have lhs : Spec.map a.inv ≫ V.fromSpecStalk v = U.fromSpecStalkOfMem z hzU := by
      apply (cancel_mono U.ι).mp
      rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
        ← Scheme.SpecMap_stalkMap_fromSpecStalk]
      change Spec.map (U.stalkIso v).hom ≫ Spec.map (U.ι.stalkMap v) ≫ _ = _
      rw [← Category.assoc, ← Spec.map_comp, ← Scheme.Opens.stalkIso_inv]
      erw [Iso.inv_hom_id, Spec.map_id, Category.id_comp]
      rfl
    exact (Category.assoc (Spec.map a.inv) (V.fromSpecStalk v) α).symm.trans
      (congrArg (· ≫ α) lhs)

/-- A dense integral open that is scheme-theoretically dense gives an integral ambient scheme. -/
private theorem integral_of_dense_integral_open {Y : Scheme.{u}} (W : Y.Opens)
    [IsIntegral W.toScheme] [QuasiCompact W.ι] (hd : W.IsSchemeTheoreticallyDense) :
    IsIntegral Y := by
  have : IsSchemeTheoreticallyDominant W.ι :=
    (Scheme.Opens.isSchemeTheoreticallyDense_iff_isSchemeTheoreticallyDominant W).mp hd
  have : IsIso W.ι.imageι := (isSchemeTheoreticallyDominant_iff_isIso_imageι W.ι).mp inferInstance
  have : IsIntegral W.ι.image := W.ι.isIntegral_image
  exact IsIntegral.of_isIso W.ι.imageι

private theorem generic_point_on_boundary {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (J : Y.IdealSheafData) (hJ : Stacks.Divisors.IsEffectiveCartierDivisor J)
    (hne : (J.support : Set Y).Nonempty) :
    ∃ y ∈ (J.support : Set Y), ringKrullDim (Y.presheaf.stalk y) = 1 := by
  rw [← Scheme.IdealSheafData.range_subschemeι] at hne
  obtain ⟨_, x, rfl⟩ := hne
  let Z : irreducibleComponents J.subscheme :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  let η := (genericPoints.ofComponent Z).val
  refine ⟨J.subschemeι η, ?_, ringKrullDim_stalk_eq_one_of_isEffectiveCartierDivisor
    J hJ η ⟨Z, genericPoints.isGenericPoint_ofComponent Z⟩⟩
  rw [← Scheme.IdealSheafData.range_subschemeι]
  exact Set.mem_range_self η

/-- Make the entire boundary Cartier by Stacks 080Y, then normalize. This preserves the
original open and produces a codimension-one point over its complement. -/
theorem
    exists_isProper_notMem_ringKrullDim_stalk_eq_one_of_not_isProper
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hX : ¬ IsProper f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral P]
    (hn : ∀ y : P, IsIntegrallyClosed (P.presheaf.stalk y))
    (D : P.Opens) (τ : (D : Scheme.{u}) ⟶ X) [IsProper τ] (hτ : τ ≫ f = D.ι ≫ p)
    (V : X.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ (D : Scheme.{u}))
    [IsOpenImmersion ι] (hτι : ι ≫ τ = V.ι) :
    ∃ (P' : Scheme.{u}) (π : P' ⟶ P) (V' : X.Opens)
      (ι' : (V' : Scheme.{u}) ⟶ (π ⁻¹ᵁ D : Scheme.{u})),
      IsIntegral P' ∧ (∀ y : P', IsIntegrallyClosed (P'.presheaf.stalk y)) ∧ IsProper π ∧
      Nonempty (V' : Scheme.{u}) ∧ IsOpenImmersion ι' ∧ ι' ≫ (π ∣_ D) ≫ τ = V'.ι ∧
      ∃ w : P', w ∉ (π ⁻¹ᵁ D : Set P') ∧ ringKrullDim (P'.presheaf.stalk w) = 1 := by
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian P := {}
  obtain ⟨v⟩ := (inferInstance : Nonempty V.toScheme)
  have hD : (D : Set P).Nonempty := ⟨(ι v).val, (ι v).property⟩
  have hproper : D ≠ ⊤ := by
    intro h
    have : IsIso D.ι := by rw [h]; exact inferInstanceAs (IsIso P.topIso.hom)
    have : IsProper (τ ≫ f) := by rw [hτ]; infer_instance
    have : IsDominant (ι ≫ τ) := by
      rw [hτι]
      exact AlgebraicGeometry.Opens.isDominant_ι (V.isOpen.dense ⟨v.val, v.property⟩)
    have : IsDominant τ := IsDominant.of_comp ι τ
    have : Surjective τ := Surjective.of_universallyClosed_of_isDominant (f := τ)
    have : UniversallyClosed f := UniversallyClosed.of_comp_surjective τ f
    exact hX ⟨⟩
  obtain ⟨I, hI, hd, J, hJ, hW, dense⟩ :=
    cartierBoundaryDivisorReduction D (NoetherianSpace.isCompact _)
  let b := blowUpToBase I
  let W := b ⁻¹ᵁ D
  have isoB : IsIso (b ∣_ D) :=
    isIso_blowUpToBase_restrict_of_subset_compl_support I D
      (fun _ h h' => Set.disjoint_left.mp hd h h')
  have : IsDominant b := by
    rw [isDominant_iff]
    apply (D.isOpen.dense hD).mono
    intro x hx
    exact ⟨(inv (b ∣_ D) ⟨x, hx⟩).val, by
      change b (W.ι (inv (b ∣_ D) ⟨x, hx⟩)) = x
      erw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, ← Scheme.Hom.comp_apply,
        IsIso.inv_hom_id_assoc]
      rfl⟩
  have : Surjective b := Surjective.of_universallyClosed_of_isDominant (f := b)
  have : IsLocallyNoetherian (blowUp I) := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace (blowUp I) := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian (blowUp I) := {}
  have : Nonempty W.toScheme := ⟨inv (b ∣_ D) (ι v)⟩
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion ((b ∣_ D) ≫ D.ι)
  have : IsIntegral (blowUp I) := integral_of_dense_integral_open W dense
  have he : (J.support : Set (blowUp I)).Nonempty := by
    by_contra h
    apply hproper
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨y, rfl⟩ := b.surjective x
    change y ∈ (blowUpToBase I ⁻¹ᵁ D)
    rw [← hW]
    exact fun hy => h ⟨y, hy⟩
  obtain ⟨y, hy, hdim⟩ := generic_point_on_boundary J hJ he
  obtain ⟨P', ν, hP', hnormal, hfinite, hsurj, hdimν, hiso⟩ :=
    exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral k (b ≫ p)
  have isoN : IsIso (ν ∣_ b ⁻¹ᵁ D) := by
    apply hiso
    intro x hx
    have := hn (b x)
    open SchemeTheory.ValuativeProperness in
      have iso := NormalCompactification.isIso_stalkMap_of_isIso_morphismRestrict b D x hx
      exact IsIntegrallyClosed.of_equiv (asIso (b.stalkMap x)).commRingCatIsoToRingEquiv
  let π := ν ≫ b
  have : IsIso (π ∣_ D) := by
    dsimp only [π]
    rw [morphismRestrict_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ isoN isoB
  obtain ⟨w, hw⟩ := hsurj y
  refine ⟨P', π, V, ι ≫ inv (π ∣_ D), hP', hnormal, inferInstance, inferInstance,
    inferInstance, ?_, w, ?_, ?_⟩
  · rw [Category.assoc, IsIso.inv_hom_id_assoc, hτι]
  · change ν w ∉ (blowUpToBase I ⁻¹ᵁ D)
    rw [hw, ← hW]
    exact fun h => h hy
  · rw [hdimν, hw]
    exact hdim

/-- Spread a local point of a modification directly on the source open.
Transport the resulting chart back into the ambient source via its image. -/
theorem
    exists_isProper_isIso_morphismRestrict_ringKrullDim_stalk_eq_one_of_ringKrullDim_stalk_eq_one
    {k : Type u} [Field k] {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
    [IsIntegral X] [LocallyOfFiniteType fX] [QuasiCompact fX] [IsIntegral Y] [IsProper fY]
    (U : X.Opens) (α : (U : Scheme.{u}) ⟶ Y) (hα : α ≫ fY = U.ι ≫ fX) (hdom : DenseRange α.base)
    (z : X) (hzU : z ∈ U) (hz₁ : ringKrullDim (X.presheaf.stalk z) = 1)
    (hzn : IsIntegrallyClosed (X.presheaf.stalk z))
    (hnd : ringKrullDim (Y.presheaf.stalk (α.base ⟨z, hzU⟩)) ≠ 0) :
    ∃ (Y' : Scheme.{u}) (fY' : Y' ⟶ Spec (.of k)) (_ : IsIntegral Y') (_ : IsProper fY')
      (β : Y' ⟶ Y) (_ : β ≫ fY = fY') (W : Y.Opens) (_ : Dense (W : Set ↥Y)) (_ : IsIso (β ∣_ W))
      (U' : X.Opens) (hU' : U' ≤ U) (hzU' : z ∈ U')
      (α' : (U' : Scheme.{u}) ⟶ Y') (_ : α' ≫ β = X.homOfLE hU' ≫ α),
      ringKrullDim (Y'.presheaf.stalk (α'.base ⟨z, hzU'⟩)) = 1 := by
  let v : U.toScheme := ⟨z, hzU⟩
  obtain ⟨A, nontrivial, c, generic, n, dim, basis, integral, independent, map, localMap, square⟩ :=
    exists_valuationSubring_functionField_of_ringKrullDim_stalk_eq_one
      fX fY U α hα hdom z hzU hz₁ hzn hnd
  obtain ⟨M, b, D, j, t, y, hM, hb, ne, hj, section_eq, image, centre, point, codim⟩ :=
    exists_isProper_ringKrullDim_stalk_eq_one_of_valuationSubring_functionField k fY
      A nontrivial c generic n dim basis integral independent
  let ψ := map ≫ U.ι.stalkMap v
  have lift : (Spec.map ψ ≫ t) ≫ b = U.toScheme.fromSpecStalk v ≫ α := by
    have cancel : Spec.map (U.ι.stalkMap v) ≫ U.fromSpecStalkOfMem z hzU =
        U.toScheme.fromSpecStalk v := by
      apply (cancel_mono U.ι).mp
      erw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
      exact Scheme.SpecMap_stalkMap_fromSpecStalk U.ι (x := v)
    dsimp only [ψ]
    erw [Category.assoc, centre, Spec.map_comp, Category.assoc, square, ← Category.assoc, cancel]
  have : Nonempty U.toScheme := ⟨v⟩
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  obtain ⟨W, hv, r, germ, hbase⟩ := spread_out_of_isGermInjective' α b _ lift
  let E := U.ι.isoImage W
  have hz : z ∈ U.ι ''ᵁ W := ⟨v, hv, rfl⟩
  have projection : E.inv ≫ W.ι = X.homOfLE (U.ι_image_le W) := by
    rw [← cancel_mono U.ι, Scheme.homOfLE_ι, Category.assoc]
    exact U.ι.isoImage_inv_ι W
  refine ⟨M, b ≫ fY, hM, inferInstance, b, rfl, D, D.isOpen.dense ne,
    isIso_morphismRestrict_of_isOpenImmersion_of_range_eq b D j section_eq image,
    U.ι ''ᵁ W, U.ι_image_le W, hz, E.inv ≫ r, ?_, ?_⟩
  · rw [Category.assoc, hbase, ← Category.assoc, projection]
  · let x : (U.ι ''ᵁ W).toScheme := ⟨z, hz⟩
    let w := IsLocalRing.closedPoint (U.toScheme.presheaf.stalk v)
    have hw : E.inv x = W.fromSpecStalkOfMem v hv w := by
      apply W.ι.isOpenEmbedding.injective
      have left := congrArg (fun a : (U.ι ''ᵁ W).toScheme ⟶ U.toScheme => a x) projection
      have right := congrArg (fun a : Spec (U.toScheme.presheaf.stalk v) ⟶ U.toScheme => a w)
        (W.fromSpecStalkOfMem_ι v hv)
      refine left.trans ?_
      refine Eq.trans ?_ (right.trans Scheme.fromSpecStalk_closedPoint).symm
      apply U.ι.isOpenEmbedding.injective
      exact congrArg (fun a : (U.ι ''ᵁ W).toScheme ⟶ X => a x)
        (X.homOfLE_ι (U.ι_image_le W))
    have hmap : IsLocalHom map.hom := localMap
    have : IsLocalHom ψ.hom := @RingHom.isLocalHom_comp _ _ _ _ _ _
      (U.ι.stalkMap v).hom map.hom inferInstance hmap
    have eq : (E.inv ≫ r) x = y := by
      erw [Scheme.Hom.comp_apply, hw, ← Scheme.Hom.comp_apply, ← germ, Scheme.Hom.comp_apply]
      exact (congrArg t (IsLocalRing.comap_closedPoint ψ.hom)).trans point
    change ringKrullDim (M.presheaf.stalk ((E.inv ≫ r) x)) = 1
    rw [eq, codim]

end AlgebraicGeometry
