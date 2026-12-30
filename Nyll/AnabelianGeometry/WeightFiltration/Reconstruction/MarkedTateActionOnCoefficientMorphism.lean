/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAbelJacobiCoefficientAction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.CoefficientProjection
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.AlignedConstantCoverKummerLabel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteGeometricSpecializationFunctor

/-! # Literal Tate coordinates when a relative morphism is supplied over the base -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open GoodReductionJacobian ProCGroups ProCGroups.Abelian
open GoodReductionJacobian.RelativeGroupLaw
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.WeightFiltration

namespace GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication

variable {F K Ω : Type} [Field F] [CharZero F] [Field K] [CharZero K]
  [Algebra F K] [IsSepClosure F K] [IsSepClosed K]
  [Field Ω] [IsSepClosed Ω] [Algebra F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {J : Scheme} {f : J ⟶ Spec (.of F)} [IsProper f] [Smooth f] [GeometricallyConnected f]
  (G : RelativeGroupLaw F f) (hc : G.IsCommutative) (p : ℕ) [Fact p.Prime]
  {X : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
  (s : X ⟶ Spec (.of F)) (aj : X ⟶ J) (hs : aj ≫ f = s)

local notation "b" => Spec.algebraMap F K
local notation "symmJ" => pullbackSymmetry f b
local notation "uK" => Subtype.val (RelativeGroupLaw.one
  (RelativeGroupLaw.baseChange (Spec.algebraMap F K) G) (𝟙 (Spec (CommRingCat.of K))))
local notation "uZ" => uK ≫ Iso.hom symmJ

/-- The actual coefficient base-change map for a morphism over the specified base. -/
def coefficientModelMapOver : pullback b s ⟶ pullback b f :=
  pullback.lift (pullback.fst b s) (pullback.snd b s ≫ aj)
    ((pullback.condition (f := b) (g := s)).trans (by rw [Category.assoc, hs]))

omit [CharZero F] [CharZero K] [IsSepClosure F K] [IsSepClosed K]
  [IsProper f] [Smooth f] [GeometricallyConnected f] [CompactSpace X] [QuasiSeparatedSpace X] in
/-- Changing the order of the pullback factors commutes with the
actual geometric map supplied over the specified coefficient field. -/
theorem coefficientModelMapOver_comp_swap :
    coefficientModelMapOver (K := K) s aj hs ≫ (symmJ).inv =
      (pullbackSymmetry s b).inv ≫ properFamilyFiberMap s f aj hs b := by
  let g := coefficientModelMapOver (K := K) s aj hs
  let e := (symmJ).inv
  let a := (pullbackSymmetry s b).inv
  let m := properFamilyFiberMap s f aj hs b
  have hg₁ : g ≫ pullback.snd b f = pullback.snd b s ≫ aj :=
    pullback.lift_snd _ _ _
  have hg₂ : g ≫ pullback.fst b f = pullback.fst b s := pullback.lift_fst _ _ _
  have he₁ : e ≫ pullback.fst f b = pullback.snd b f := pullbackSymmetry_inv_comp_fst f b
  have he₂ : e ≫ pullback.snd f b = pullback.fst b f := pullbackSymmetry_inv_comp_snd f b
  have hm₁ : m ≫ pullback.fst f b = pullback.fst s b ≫ aj :=
    properFamilyFiberMap_fst s f aj hs b
  have hm₂ : m ≫ pullback.snd f b = pullback.snd s b :=
    properFamilyFiberMap_snd s f aj hs b
  apply pullback.hom_ext
  · change (g ≫ e) ≫ pullback.fst f b = (a ≫ m) ≫ pullback.fst f b
    rw [Category.assoc g, he₁, hg₁, Category.assoc a, hm₁, ← Category.assoc a,
      show a ≫ pullback.fst s b = pullback.snd b s from pullbackSymmetry_inv_comp_fst s b]
  · change (g ≫ e) ≫ pullback.snd f b = (a ≫ m) ≫ pullback.snd f b
    rw [Category.assoc g, he₂, hg₂, Category.assoc a, hm₂]
    exact (pullbackSymmetry_inv_comp_snd s b).symm

variable [ConnectedSpace (Limits.pullback (Spec.algebraMap F K) s : Scheme)]
  (y : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap F K) s)

local notation "aK" => coefficientModelMapOver s aj hs
local notation "jpoint" => y ≫ aK
local notation "z" => y ≫ Limits.pullback.snd b s

/-- The original arithmetic projection and the actual coefficient embedding
differ by conjugation. The same correction transports the Tate action. -/
theorem originalPrimePowerTateHom_geometric_rep_over_conjugateLabel
    (hcoef : y ≫ Limits.pullback.fst b s = ξ K Ω)
    (hbase : z ≫ s = ξ F Ω)
    (t : fiber jpoint ≅ fiber uZ)
    (σ : Gal(K/F)) (d : π₁ᵉᵗ(y)) :
    let back := pointedFundamentalGroupHom (symmJ).inv uZ uK
      ((Category.assoc _ _ _).trans
        ((congrArg (uK ≫ ·) (symmJ).hom_inv_id).trans (Category.comp_id uK)))
    let toUnit := fun v : π₁ᵉᵗ(y) => back (t.conjAut (fundamentalGroupHom aK y v))
    let δ := coefficientProjectionConjugator F K Ω s z hbase
    ∃ d' : π₁ᵉᵗ(y),
      geometricPrimaryGaloisAut F K s y p (δ * σ * δ⁻¹)
          (AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) d) =
        AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) d' ∧
      (originalPrimePowerTateHom G hc p (toUnit d')).toAdd =
        TateModule.map p (AlgPoints.map σ.toAlgHom)
          (originalPrimePowerTateHom G hc p (toUnit d)).toAdd := by
  subst s
  exact originalPrimePowerTateHom_geometric_rep_conjugateLabel G hc p aj y
    hcoef hbase t σ d

/-- The coefficient action on the original geometric coordinate of a
specified relative morphism agrees with the actual action on its Tate point. -/
theorem originalPrimePowerTateHom_geometric_rep_over_of_aligned
    (hcoef : y ≫ Limits.pullback.fst b s = ξ K Ω)
    (hbase : z ≫ s = ξ F Ω)
    (halign : fieldFiberExtensionIso F K Ω ≪≫ (eqToIso (congrArg fiber hbase)).symm =
      ((nonempty_fiber_iso (z ≫ s) (ξ F K)).some).symm)
    (t : fiber jpoint ≅ fiber uZ)
    (σ : Gal(K/F)) (d : π₁ᵉᵗ(y)) :
    let back := pointedFundamentalGroupHom (symmJ).inv uZ uK
      ((Category.assoc _ _ _).trans
        ((congrArg (uK ≫ ·) (symmJ).hom_inv_id).trans (Category.comp_id uK)))
    let toUnit := fun v : π₁ᵉᵗ(y) => back (t.conjAut (fundamentalGroupHom aK y v))
    ∃ d' : π₁ᵉᵗ(y),
      geometricPrimaryGaloisAut F K s y p σ
          (AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) d) =
        AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) d' ∧
      (originalPrimePowerTateHom G hc p (toUnit d')).toAdd =
        TateModule.map p (AlgPoints.map σ.toAlgHom)
          (originalPrimePowerTateHom G hc p (toUnit d)).toAdd := by
  have hδ := coefficientProjectionConjugator_eq_one_of_aligned F K Ω
    s z hbase halign
  have H := originalPrimePowerTateHom_geometric_rep_over_conjugateLabel
      G hc p s aj hs y hcoef hbase t σ d
  dsimp only at H
  simpa only [hδ, _root_.one_mul, inv_one, _root_.mul_one] using H

end GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
