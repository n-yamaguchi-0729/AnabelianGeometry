/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianCuspidalCriterion
public import Nyll.AnabelianGeometry.CuspidalInertia.RecognizedCuspLifts
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PrimaryBoundarySeparation

/-! # The original geometric cusp lifts in the arithmetic metabelian group -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve SchemeTheory NeronModelInfra
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.Abelian ProCGroups.ProC ProCGroups.Completion
open ProCGroups.FiniteGeneration ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.CuspidalInertia AnabelianGeometry.GeometricFundamentalGroup
open scoped commutatorElement

namespace AnabelianGeometry.WeightFiltration

attribute [local instance]
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

/-- A marked open square over the original coefficient change has the
geometric boundary of that same open immersion. -/
theorem marked_model_range_eq_coefficient_preimage
    {S T C U X : Scheme} (b : T ⟶ S) (c : C ⟶ S) (i : U ⟶ C)
    (e : X ≅ pullback c b) (j : pullback b (i ≫ c) ⟶ X)
    (hbase : j ≫ e.hom ≫ pullback.snd c b = pullback.fst b (i ≫ c))
    (hproj : j ≫ e.hom ≫ pullback.fst c b = pullback.snd b (i ≫ c) ≫ i) :
    Set.range j = (e.hom ≫ pullback.fst c b) ⁻¹' Set.range i := by
  let E := e ≪≫ pullbackSymmetry c b
  let d := coefficientModelMap b c i
  have hE : j ≫ E.hom = d := by
    apply pullback.hom_ext
    · simpa only [E, d, Iso.trans_hom, Category.assoc,
        pullbackSymmetry_hom_comp_fst, coefficientModelMap, pullback.lift_fst] using hbase
    · simpa only [E, d, Iso.trans_hom, Category.assoc,
        pullbackSymmetry_hom_comp_snd, coefficientModelMap, pullback.lift_snd] using hproj
  have hr : E.hom ≫ pullback.snd b c = e.hom ≫ pullback.fst c b := by
    simp only [E, Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd]
  let sq := coefficientBaseChange_isPullback b c i
  have hf : sq.isoPullback.hom ≫ pullback.fst (pullback.snd b c) i = d :=
    sq.isoPullback_hom_fst
  have hd : Set.range d = (pullback.snd b c) ⁻¹' Set.range i := by
    rw [← hf]
    change Set.range (pullback.fst (pullback.snd b c) i ∘ sq.isoPullback.hom) = _
    have hs : Function.Surjective sq.isoPullback.hom := sq.isoPullback.hom.homeomorph.surjective
    rw [Set.range_comp, Set.range_eq_univ.mpr hs, Set.image_univ, Scheme.Pullback.range_fst]
  rw [← hr]
  change Set.range j = E.hom ⁻¹' ((pullback.snd b c) ⁻¹' Set.range i)
  rw [← hd, ← hE]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, E.hom.homeomorph.injective hz⟩

private theorem cuspConjugates_map_iff
    {S G K : Type*} [Group G] [Group K] (e : G ≃* K) (C : S → Subgroup G)
    (I : Subgroup K) :
    (∃ (s : S) (g : G), I = ((C s).map (MulAut.conj g).toMonoidHom).map e.toMonoidHom) ↔
      ∃ (s : S) (a : K), I = ((C s).map e.toMonoidHom).map (MulAut.conj a).toMonoidHom := by
  have h (s : S) (g : G) :
      ((C s).map (MulAut.conj g).toMonoidHom).map e.toMonoidHom =
          ((C s).map e.toMonoidHom).map (MulAut.conj (e g)).toMonoidHom := by
    rw [Subgroup.map_map, Subgroup.map_map]
    apply congrArg ((C s).map)
    apply MonoidHom.ext
    intro x
    change e (g * x * g⁻¹) = e g * e x * (e g)⁻¹
    simp only [map_mul, map_inv]
  constructor
  · rintro ⟨s, g, hg⟩
    exact ⟨s, e g, hg.trans (h s g)⟩
  · rintro ⟨s, a, ha⟩
    obtain ⟨g, rfl⟩ := e.surjective a
    exact ⟨s, g, ha.trans (h s g).symm⟩

private theorem cuspRecognition_transport_generator
    {S G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H]
    (e : G ≃ₜ* H) (C : S → Subgroup G) (J : Subgroup H) (P : Prop)
    (hgen : ∃ y : H, y ≠ 1 ∧ (Subgroup.zpowers y).topologicalClosure = J)
    (hcriterion : ∀ z : G, z ≠ 1 → (Subgroup.zpowers (e z)).topologicalClosure = J →
      ((∃ (s : S) (g : G), J = ((C s).map (MulAut.conj g).toMonoidHom).map e.toMonoidHom) ↔ P)) :
    (∃ (s : S) (a : H), J = ((C s).map e.toMonoidHom).map (MulAut.conj a).toMonoidHom) ↔ P := by
  obtain ⟨y, hy, hJ⟩ := hgen
  obtain ⟨z, rfl⟩ := e.surjective y
  have hz : z ≠ 1 := fun h => hy ((congrArg e h).trans e.map_one)
  exact (cuspConjugates_map_iff e.toMulEquiv C J).symm.trans (hcriterion z hz hJ)

private theorem abelianization_range_map
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G ≃ₜ* H) (J : Subgroup G) :
    (J.map (TopologicalAbelianization.mk G)).map (TopologicalAbelianization.congr f).toMonoidHom =
      (J.map f.toMonoidHom).map (TopologicalAbelianization.mk H) := by
  rw [Subgroup.map_map, Subgroup.map_map]
  exact congrArg (J.map) (MonoidHom.ext (TopologicalAbelianization.congr_apply_mk f))

variable
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsSepClosure k κ]
    {C X : Scheme} [IsIntegral C] [IsIntegral X]
    [CompactSpace X] [QuasiSeparatedSpace X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (i : X ⟶ C) [IsOpenImmersion i]
    [IsIntegral (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [IsNormalIntegral (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [IsLocallyNoetherian (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [ConnectedSpace (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [CompactSpace (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [Algebra κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField]
    [IsCurveOver κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField]
    [Algebra.EssFiniteType κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] [IsAlgClosed Ω]
    [Algebra (pullback (specMap k κ) (i ≫ c) : Scheme).functionField Ω]
    [IsSepClosure (pullback (specMap k κ) (i ≫ c) : Scheme).functionField Ω]
    [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
    [IsScalarTower κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField Ω]
    (M : CurveModel κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField)
    (Miso : M.C ≅ pullback c (specMap k κ))
    (hMiso : Miso.hom ≫ pullback.snd c (specMap k κ) = M.toBase)
    (j : (pullback (specMap k κ) (i ≫ c) : Scheme) ⟶ M.C) [IsOpenImmersion j]
    [QuasiCompact j] [QuasiSeparated j] (hj : DenseRange j)
    (hfield : algebraMap (pullback (specMap k κ) (i ≫ c) : Scheme).functionField
      (pullback (specMap k κ) (i ≫ c) : Scheme).functionField =
       (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    (hproj : j ≫ Miso.hom ≫ pullback.fst c (specMap k κ) =
      pullback.snd (specMap k κ) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k κ) (i ≫ c))
    (Q : ∀ s : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat s.val.toValuationSubring Ω))
    [∀ s, (Q s).IsMaximal]
    (p : ℕ) [Fact p.Prime]

local notation "Y" => (pullback (specMap k κ) (i ≫ c) : Scheme)
local notation "ξY" => Scheme.genericExtensionMorphism Y Ω
local notation "u" => pullback.snd (specMap k κ) (i ≫ c)
local notation "Δ" => π₁ᵉᵗ(ξY)
local notation "P" => Δ ⧸ proCResidualCore (FiniteGroupClass.pGroup p) Δ
local notation "Gₘ" => MaxSolvQuot P 2
local notation "q" => arithmeticFundamentalGroupHom k κ (i ≫ c) (ξY ≫ u)
local notation "r" => arithmeticProPMetabelianProjection p q
local notation "e" => geometricProPMetabelianKernelEquiv k κ X (i ≫ c) ξY p
local notation "π" => (ContinuousMonoidHom.quotientMk
  (proCResidualCore (FiniteGroupClass.pGroup p) Δ))
local notation "D" => retainedCuspInertia k κ c i M j hj hfield Q π
local instance liftRecognitionGeometricTDS : TotallyDisconnectedSpace Gₘ :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (topDerivedTop P 2) (topDerivedTop_isClosedInst (G := P) (m := 2))

local instance liftRecognitionKernelTDS : TotallyDisconnectedSpace (r).toMonoidHom.ker :=
  (e).toHomeomorph.totallyDisconnectedSpace

local instance liftRecognitionKernelCompact : CompactSpace (r).toMonoidHom.ker :=
  (e).toHomeomorph.compactSpace

local notation "hG" => proPMetabelian_hasPGroupOpenNormalBasis p Δ
local notation "hP" => HasOpenNormalBasisInClass.of_surjective
  (FiniteGroupClass.pGroup_formation p) hG (ContinuousMonoidHom.toContinuousMonoidHom e)
    (ContinuousMulEquiv.surjective e)

local notation "I" => criterionCuspKernel k κ c i M j hj hfield Q p

include hj hfield hproj hbase hMiso in
/-- Proposition 5.4 expressed intrinsically in the arithmetic kernel,
with a topological generator taken directly from that kernel. -/
theorem metabelian_cuspKernel_iff_cyclotomic_and_normallyTerminal
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (hconst : ξY ≫ pullback.fst (specMap k κ) (i ≫ c) = ξ κ Ω)
    (hactual : (ξY ≫ u) ≫ (i ≫ c) = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
      ((nonempty_fiber_iso ((ξY ≫ u) ≫ (i ≫ c)) (ξ k κ)).some).symm)
    (L : ClosedSubgroup (r).toMonoidHom.ker)
    (hgen : ∃ z : (r).toMonoidHom.ker,
      z ≠ 1 ∧ (Subgroup.zpowers z).topologicalClosure = L.toSubgroup) :
    (∃ (s : M.openBoundaryPlaces j) (a : (r).toMonoidHom.ker),
      L.toSubgroup = (criterionCuspKernel k κ c i M j hj hfield Q p s).toSubgroup.map
        (MulAut.conj a).toMonoidHom) ↔
      IsCyclotomicType p r hP L ∧ IsNormallyTerminal L.toSubgroup := by
  exact cuspRecognition_transport_generator e (fun s => (D s).toSubgroup) L.toSubgroup
    (IsCyclotomicType p r hP L ∧ IsNormallyTerminal L.toSubgroup) hgen
    (metabelian_cusp_iff_cyclotomic_and_normallyTerminal k κ c i M Miso hMiso
      j hj hfield hproj hbase Q p hthree hconst hactual halign L)

include hj hfield hproj hbase hMiso in
/-- The actual marked metabelian cusp lifts are recovered as subgroups of
the original arithmetic metabelian quotient. -/
theorem metabelian_marked_cuspLift_iff_recognized
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (hconst : ξY ≫ pullback.fst (specMap k κ) (i ≫ c) = ξ κ Ω)
    (hactual : (ξY ≫ u) ≫ (i ≫ c) = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
      ((nonempty_fiber_iso ((ξY ≫ u) ≫ (i ≫ c)) (ξ k κ)).some).symm)
    (L : Subgroup (ArithmeticProPMetabelianQuotient p q)) :
    L ∈ arithmeticCuspLifts (r).toMonoidHom.ker
        (fun s => ((I s).toSubgroup).map (r).toMonoidHom.ker.subtype) ↔
      IsRecognizedCuspLift p r hP L := by
  apply mem_arithmeticCuspLifts_iff_isRecognized p r hP I
  · intro s
    exact ⟨criterion_cuspKernel_exists_generator k κ c i M j hj hfield Q p hthree s,
      criterion_cusp_conditions k κ c i M Miso hMiso j hj hfield hproj hbase Q p
        hthree hconst hactual halign s⟩
  · intro J hgen hcyc hterm
    exact (metabelian_cuspKernel_iff_cyclotomic_and_normallyTerminal k κ c i M Miso hMiso
      j hj hfield hproj hbase Q p hthree hconst hactual halign J hgen).mpr ⟨hcyc, hterm⟩

omit [Field.FG k] [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
  [IsNormalIntegral Y] [IsLocallyNoetherian Y] [Algebra.EssFiniteType κ (Y).functionField]
  [IsAlgClosed Ω] [Algebra k Ω] [IsScalarTower k κ Ω] [QuasiCompact j] [QuasiSeparated j] in
include hj hfield in
/-- Different actual geometric cusps give distinct abelian images in the
original arithmetic kernel. -/
theorem criterion_cuspKernel_abelianization_injective
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j)) :
    Function.Injective fun s : M.openBoundaryPlaces j =>
      (I s).toSubgroup.map (TopologicalAbelianization.mk (r).toMonoidHom.ker) := by
  let F := TopologicalAbelianization.congr e
  let E := metabelianPrimaryAbelianEquiv k κ (i ≫ c) ξY p
  have hF (s : M.openBoundaryPlaces j) :
      ((D s).toSubgroup.map (TopologicalAbelianization.mk Gₘ)).map F.toMonoidHom =
        (I s).toSubgroup.map (TopologicalAbelianization.mk (r).toMonoidHom.ker) :=
    abelianization_range_map e (D s).toSubgroup
  intro s t h
  apply primary_boundaryPlaceInertiaHom_range_injective M j hj hfield Q p hthree
  apply Subgroup.map_injective (f := E.toMonoidHom) E.injective
  exact (criterion_primary_line k κ c i M j hj hfield Q p s).trans
    ((Subgroup.map_injective (f := F.toMonoidHom) F.injective
      ((hF s).trans (h.trans (hF t).symm))).trans
      (criterion_primary_line k κ c i M j hj hfield Q p t).symm)

omit [Field.FG k] [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
  [IsNormalIntegral Y] [IsLocallyNoetherian Y] [CompactSpace Y] [IsCurveOver κ (Y).functionField]
  [Algebra.EssFiniteType κ (Y).functionField] [IsAlgClosed Ω]
  [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω] [IsScalarTower κ (Y).functionField Ω]
  [QuasiCompact j] [QuasiSeparated j] in
include hj hfield in
/-- The original cusp subgroup in the arithmetic kernel maps to the
original pro-p geometric abelian inertia range. -/
theorem criterion_cuspKernel_proPAbelian_range (s : M.openBoundaryPlaces j) :
    let b := (metabelianAbelianProjection P).toMonoidHom.comp (e).symm.toMonoidHom
    (I s).toSubgroup.map b =
      (genericPlaceInertia Y s.val (Q s)).map
        ((TopologicalAbelianization.mkₜ P).comp π).toMonoidHom := by
  intro b
  change ((D s).toSubgroup.map (e).toMonoidHom).map b = _
  have hb : b.comp (e).toMonoidHom = (metabelianAbelianProjection P).toMonoidHom :=
    MonoidHom.ext fun x => congrArg (metabelianAbelianProjection P) ((e).symm_apply_apply x)
  rw [Subgroup.map_map, hb]
  let μ := (continuousToMaxSolvQuot P 2).comp π
  let J := genericPlaceInertia Y s.val (Q s)
  change (J.map μ.toMonoidHom).map (metabelianAbelianProjection P).toMonoidHom = _
  exact (Subgroup.map_map J (metabelianAbelianProjection P).toMonoidHom μ.toMonoidHom).trans
    (congrArg (J.map) (MonoidHom.ext (fun x => metabelianAbelianProjection_apply_mk P (π x))))

end AnabelianGeometry.WeightFiltration
