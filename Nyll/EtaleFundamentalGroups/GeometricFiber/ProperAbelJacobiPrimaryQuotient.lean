/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Tate.PrimePowerProP
public import Nyll.AbelianVarieties.Tate.PrimePowerMapContinuity
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPrimaryTateLinear
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperAbelJacobiPrimarySpecialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteGeometricSpecializationSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceBasePointComparison
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.ProsolvableCriterion
public import Nyll.ProCGroups.Abelian.AbelianProPAcrossUniverses

/-! # Tate reduction through proper abelian pro-p specialization -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open GoodReductionJacobian NeronModelInfra
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
open ProCGroups ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.GeometricFundamentalGroup

attribute [local instance] FiniteEtale.finiteEtaleOverCategory
  FiniteEtale.finiteEtaleHasPullbacksAlong FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong
attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The path on a fibre restricts to the corresponding path on the total space. -/
private def pathAlong {Y X : Scheme} (j : Y ⟶ X)
    {L M : Type} [Field L] [Field M] {x : Spec (.of L) ⟶ Y} {y : Spec (.of M) ⟶ Y}
    (r : fiber x ≅ fiber y) : fiber (x ≫ j) ≅ fiber (y ≫ j) :=
  (pullbackFiberIso j x).symm ≪≫ Functor.isoWhiskerLeft (FiniteEtale.pullback j) r ≪≫
    pullbackFiberIso j y

/-- Repointing the actual geometric fibres conjugates both sides of the original
specialization, when the path on the total space is transported accordingly. -/
private theorem properSpecialization_repoint
    (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsSepClosed (IsLocalRing.ResidueField R)]
    {C : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c]
    {K k K₁ K₂ k₁ k₂ : Type} [Field K] [Field k] [IsSepClosed k]
    [Field K₁] [Field K₂] [Field k₁] [Field k₂]
    (s : Spec (.of k) ⟶ Spec (.of R)) (ι : IsLocalRing.ResidueField R →+* k)
    (hs : s = Spec.map (CommRingCat.ofHom ι) ≫
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (v : Spec (.of K) ⟶ Spec (.of R))
    (x : Spec (.of K₁) ⟶ pullback c v) (x' : Spec (.of K₂) ⟶ pullback c v)
    (y : Spec (.of k₁) ⟶ pullback c s) (y' : Spec (.of k₂) ⟶ pullback c s)
    (rx : fiber x ≅ fiber x') (ry : fiber y ≅ fiber y')
    (t : fiber (x ≫ pullback.fst c v) ≅ fiber (y ≫ pullback.fst c s))
    (a : π₁ᵉᵗ(x)) :
    properCompleteGeometricSpecializationHom R c s ι hs v x' y'
        ((pathAlong (pullback.fst c v) rx).symm ≪≫ t ≪≫ pathAlong (pullback.fst c s) ry)
        (rx.conjAut a) =
      ry.conjAut (properCompleteGeometricSpecializationHom R c s ι hs v x y t a) := by
  let px := pullback.fst c v
  let py := pullback.fst c s
  let ex := pathAlong px rx
  let ey := pathAlong py ry
  let tt := ex.symm ≪≫ t ≪≫ ey
  let b := properCompleteGeometricSpecializationHom R c s ι hs v x y t a
  apply (fundamentalGroupEquivProperCompleteGeometricClosedFiber R c s ι hs y').injective
  change fundamentalGroupHom py y'
      (properCompleteGeometricSpecializationHom R c s ι hs v x' y' tt (rx.conjAut a)) =
    fundamentalGroupHom py y' (ry.conjAut b)
  rw [properCompleteGeometricSpecializationHom_triangle]
  have hx : ex.conjAut (fundamentalGroupHom px x a) =
      fundamentalGroupHom px x' (rx.conjAut a) := fundamentalGroupHom_conjAut px x x' rx a
  have hy : ey.conjAut (fundamentalGroupHom py y b) =
      fundamentalGroupHom py y' (ry.conjAut b) := fundamentalGroupHom_conjAut py y y' ry b
  have hb : fundamentalGroupHom py y b = t.conjAut (fundamentalGroupHom px x a) :=
    properCompleteGeometricSpecializationHom_triangle R c s ι hs v x y t a
  have ht : ex ≪≫ tt = t ≪≫ ey := by
    change ex ≪≫ (ex.symm ≪≫ t ≪≫ ey) = t ≪≫ ey
    rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  change tt.conjAut (fundamentalGroupHom px x' (rx.conjAut a)) =
    fundamentalGroupHom py y' (ry.conjAut b)
  rw [← hx, ← hy, hb, ← Iso.trans_conjAut, ht, Iso.trans_conjAut]

/-- Finiteness of the actual scheme kernel gives finiteness of the torsion level. -/
private theorem finite_fieldTorsionLevel
    {R E : Type} [CommRing R] [Field E] [Algebra R E]
    {J : Scheme} {j : J ⟶ Spec (.of R)} (G : RelativeGroupLaw R j) (hc : G.IsCommutative)
    (hA : AbelianSchemePropertyBundle R j) (N : ℕ+) :
    Finite (torsionLevel (G.AlgPoints hc E) N) := by
  let M := G.AlgPoints hc E
  have : Finite (Submodule.torsionBy ℤ M ((N : ℕ) : ℤ)) :=
    finite_torsionBy_algPoints G hc hA E N N.ne_zero
  let k : torsionLevel M N → Submodule.torsionBy ℤ M ((N : ℕ) : ℤ) := fun x =>
    ⟨x.val, (Submodule.mem_torsionBy_iff _ _).mpr ((natCast_zsmul _ _).trans x.property)⟩
  exact Finite.of_injective k (fun x y h => Subtype.ext (congrArg Subtype.val h))

section Valuation

variable {R K : Type} [CommRing R] [IsDomain R] [HenselianLocalRing R]
  [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Field K] [IsSepClosed K] [CharZero K] [Algebra R K]
  {C J : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyConnected c]
  {j : J ⟶ Spec (.of R)} [IsProper j] [Smooth j] [GeometricallyConnected j]
  (G : RelativeGroupLaw R j) (hc : G.IsCommutative)
  (V : ValuationSubring K) [Algebra R V] [IsScalarTower R V K]
  [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]
  [Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]
  [IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]
  (mark : SchemeHomOver (𝟙 (Spec (.of R))) c)
  (aj : SchemeHomOver c j) (haj : mark.1 ≫ aj.1 = (G.one (𝟙 (Spec (.of R)))).1)
  (p : ℕ) [Fact p.Prime]

/-- The original geometric generic base map of the complete family. -/
abbrev completeGenericBaseMap (R K : Type) [CommRing R] [Field K] [Algebra R K] :
    Spec (.of K) ⟶ Spec (.of R) := Spec.algebraMap R K

local notation "genericMark" => markedProperFiberPoint c mark (Spec.algebraMap R K)
local notation "genericUnit" => Subtype.val (RelativeGroupLaw.one
  (RelativeGroupLaw.baseChange (Spec.algebraMap R K) G) (𝟙 (Spec (CommRingCat.of K))))
local notation "genericAJ" => properFamilyFiberMap c j (Subtype.val aj) (Subtype.property aj)
  (Spec.algebraMap R K)

include haj in
/-- A proper geometric specialization that vanishes in the actual abelian
pro-p quotient kills the valuation reduction of the repointed Abel–Jacobi sequence. -/
theorem valuationTateSpecialization_abelJacobi_of_proper_primary_specialization_eq_one
    (hA : AbelianSchemePropertyBundle R j)
    {k L E : Type} [Field k] [IsSepClosed k] [Field L] [IsSepClosed L]
    [Field E] [IsSepClosed E]
    (s : Spec (.of k) ⟶ Spec (.of R)) (ι : IsLocalRing.ResidueField R →+* k)
    (hs : s = Spec.map (CommRingCat.ofHom ι) ≫
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (x : Spec (.of L) ⟶ Limits.pullback c (completeGenericBaseMap R K))
    (y : Spec (.of E) ⟶ pullback c s)
    (r : fiber x ≅ fiber genericMark)
    (t : fiber (x ≫ pullback.fst c (completeGenericBaseMap R K)) ≅
      fiber (y ≫ pullback.fst c s))
    (γ : π₁ᵉᵗ(x))
    (hγ : AbelianProPQuotient.mk p (π₁ᵉᵗ(y))
      (properCompleteGeometricSpecializationHom R c s ι hs
        (completeGenericBaseMap R K) x y t γ) = 1) :
    valuationTateSpecialization V G hc p ((originalPrimePowerTateHom G hc p
      (pointedFundamentalGroupHom genericAJ genericMark genericUnit
        (markedProperFiberPoint_abelJacobi_eq_unit c mark (completeGenericBaseMap R K) G aj haj)
        (r.conjAut γ))).toAdd) = 0 := by
  let a := markedProperFiberPoint_abelJacobi_eq_unit c mark (completeGenericBaseMap R K) G aj haj
  let ajMap := pointedFundamentalGroupHom genericAJ genericMark genericUnit a
  let M := G.AlgPoints hc (IsLocalRing.ResidueField V)
  let f : π₁ᵉᵗ(x) →ₜ* Multiplicative (TateModule p M) := by
    let red : Multiplicative (TateModule p (G.AlgPoints hc K)) →ₜ*
        Multiplicative (TateModule p M) :=
      ⟨(valuationTateSpecialization V G hc p).toAddMonoidHom.toMultiplicative,
        TateModule.continuous_primePowerMap p (valuationSpecialization V G hc)⟩
    exact red.comp ((originalPrimePowerTateHom G hc p).comp
      (ajMap.comp (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut r))))
  let sp := properCompleteGeometricSpecializationHom R c s ι hs (completeGenericBaseMap R K) x y t
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have hsurj : Function.Surjective sp :=
    properCompleteGeometricSpecializationHom_surjective R c s ι hs
      (completeGenericBaseMap R K) x y t
  have hker : sp.toMonoidHom.ker ≤ f.toMonoidHom.ker := by
    intro z hz
    let ys := markedProperFiberPoint c mark s
    have : ConnectedSpace ↥(pullback c s) :=
      GeometricallyConnected.connectedSpace_of_subsingleton (pullback.snd c s)
    let ry : fiber y ≅ fiber ys := Classical.choice (nonempty_fiber_iso y ys)
    let t' := (pathAlong (pullback.fst c (completeGenericBaseMap R K)) r).symm ≪≫ t ≪≫
      pathAlong (pullback.fst c s) ry
    have h := properSpecialization_repoint R c s ι hs
      (completeGenericBaseMap R K) x genericMark y ys r ry t z
    have hz' : sp z = 1 := hz
    have hmark : properCompleteGeometricSpecializationHom R c s ι hs (completeGenericBaseMap R K)
        genericMark ys t' (r.conjAut z) = 1 := by
      exact h.trans ((congrArg ry.conjAut hz').trans (map_one _))
    have hp : IsUnit (p : K) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    let w := ajMap (r.conjAut z)
    have hred := valuationTateSpecialization_markedAbelJacobi_of_curve_specialization_eq_one
      c G hc V mark aj haj hA p hp s ι hs t' (r.conjAut z) hmark
    apply Multiplicative.toAdd.injective
    change valuationTateSpecialization V G hc p (originalPrimePowerTateHom G hc p w).toAdd = 0
    rw [originalPrimePowerTateHom_apply]
    exact hred
  let g := factorThroughOfSurjective sp hsurj f hker
  let : T2Space (TateModule p M) := (TateModule.restrictedHomeomorph M p).symm.t2Space
  let : T2Space (Multiplicative (TateModule p M)) :=
    (Homeomorph.ofAdd (X := TateModule p M)).t2Space
  have hp := TateModule.hasPGroupOpenNormalBasis_of_finite_levels p M
    (fun n => finite_fieldTorsionLevel (E := IsLocalRing.ResidueField V) G hc hA
      ((⟨p, (Fact.out : p.Prime).pos⟩ : ℕ+) ^ n))
  have hk : sp γ ∈ AbelianProPQuotient.kernel p (π₁ᵉᵗ(y)) := hγ
  have hgker : sp γ ∈ g.toMonoidHom.ker :=
    AbelianProPQuotient.kernel_le_ker_acrossUniverses p g hp hk
  have hg : g (sp γ) = 1 := hgker
  have hh := DFunLike.congr_fun (factorThroughOfSurjective_comp sp hsurj f hker) γ
  have hf : f γ = 1 := hh.symm.trans hg
  exact congrArg Multiplicative.toAdd hf

end Valuation

end AnabelianGeometry.GeometricFundamentalGroup
