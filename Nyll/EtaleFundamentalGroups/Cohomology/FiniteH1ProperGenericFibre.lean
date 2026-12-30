/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1PullbackKernel
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1IsomorphismPullback
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperPrimeToSpecialization

/-! # Prime-to-residue-characteristic classes on the proper geometric generic fibre -/

@[expose] public section

noncomputable section

attribute [local instance] AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isIso

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups.Cohomology

universe u

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

/-- Prime-to-residue-characteristic finite classes of the actual proper
geometric generic fibre all come from the original smooth proper family. -/
theorem constantFiniteH1Pullback_properComplete_geometricGenericFiber_surjective
    (R K L : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [IsSepClosed (IsLocalRing.ResidueField R)]
    [Field K] [Field L] [IsSepClosed L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
    {X : Scheme.{u}} [ConnectedSpace X] (f : X ⟶ Spec (.of R))
    [IsProper f] [Smooth f] [GeometricallyConnected f]
    (A : AddCommGrpCat.{u}) [Finite A] (hcop : Nat.Coprime p (Nat.card A))
    {E : Type u} [Field E] [IsSepClosed E]
    (x : Spec (.of E) ⟶ pullback f (Spec.algebraMap R L)) :
    Function.Surjective
      (constantCohomologyPullback (pullback.fst f (Spec.algebraMap R L)) A 1) := by
  let η := Spec.algebraMap R K
  let ηL := Spec.algebraMap R L
  let φ := Spec.algebraMap K L
  let fK := pullback.snd f η
  let Y := pullback φ fK
  let q := pullback.snd φ fK ≫ pullback.fst f η
  have hbase : φ ≫ η = ηL := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun r : R →+* L => Spec.map (CommRingCat.ofHom r))
      (IsScalarTower.algebraMap_eq R K L).symm
  have hcart : IsPullback q (pullback.fst φ fK) f ηL := by
    rw [← hbase]
    exact (IsPullback.of_hasPullback φ fK).flip.paste_horiz (IsPullback.of_hasPullback f η)
  let e := hcart.isoPullback
  let π := pullback.fst f ηL
  have heπ : e.hom ≫ π = q := hcart.isoPullback_hom_fst
  let y := x ≫ e.inv
  let : ConnectedSpace Y :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := pullback.fst φ fK)
  let : ConnectedSpace (pullback f ηL : Scheme) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := pullback.snd f ηL)
  let : (FiniteEtale.pullback e.hom).IsEquivalence := by
    unfold AlgebraicGeometry.FiniteEtale.pullback
    infer_instance
  have he := (fundamentalGroupHom_bijective_of_pullback_isEquivalence e.hom y).2
  have hπ := fundamentalGroupHom_smoothProper_fiberFst_surjective_of_strictHenselian
    R f ηL (y ≫ e.hom)
  have hpoint : (y ≫ e.hom) ≫ π = y ≫ q :=
    (Category.assoc _ _ _).trans (congrArg (y ≫ ·) heπ)
  have hq : Function.Surjective (fundamentalGroupHom q y) := by
    intro w
    let a := Equiv.cast (congrArg (fun z => Aut (fiber z)) hpoint)
    obtain ⟨v, rfl⟩ := a.surjective w
    obtain ⟨u, rfl⟩ := hπ v
    obtain ⟨γ, rfl⟩ := he u
    have castPoint {z z' : Spec (.of E) ⟶ X} (h : z = z') (v : Aut (fiber z)) :
        Equiv.cast (congrArg (fun z => Aut (fiber z)) h) v = h ▸ v := by
      cases h
      rfl
    exact ⟨γ, (fundamentalGroupHom_comp_of_eq e.hom π q heπ.symm y hpoint γ).symm.trans
      (castPoint hpoint _).symm⟩
  have hker := ker_smoothProper_geometricGeneric_le_primeToResidualCore R K L p f y
  have hLift := constantFiniteH1Pullback_surjective_of_primeToResidualKernel q y A
    hcop Fact.out hq hker
  exact constantFiniteH1Pullback_surjective_of_iso_square e.symm (Iso.refl X) x A π q
    ((Category.comp_id π).trans hcart.isoPullback_inv_fst.symm) hLift

end EtaleFundamentalGroups.Cohomology
