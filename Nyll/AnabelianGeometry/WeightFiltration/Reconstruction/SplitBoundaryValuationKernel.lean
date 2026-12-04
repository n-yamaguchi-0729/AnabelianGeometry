/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module


public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveProPRank
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimaryBoundaryTateRange
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitBoundaryPrimaryAction
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ValuationCyclotomicBoundaryKernel

/-! # The split compactification kernel on valuation-inertia coinvariants -/

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open SchemeTheory EtaleFundamentalGroups.Inertia ProCGroups.Abelian NeronModelInfra
open AnabelianGeometry.ArithmeticIsomorphisms

open ProCGroups ProCGroups.ProC

open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

variable
    (k K : Type) [Field k] [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra k K] [IsSepClosure k K]
    {C U : Scheme} [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) (i : U ⟶ C)


variable
    [IsIntegral (Limits.pullback (specMap k K) (i ≫ c))] [CompactSpace ↑(Limits.pullback (specMap
      k K) (i ≫ c))]
    {F : Type} [Field F] [Algebra K F]
    (M : CurveModel K F)
    (eC : M.C ≅ pullback c (specMap k K))
    (heC : eC.hom ≫ pullback.snd c (specMap k K) = M.toBase)
    (j : (Limits.pullback (specMap k K) (i ≫ c)) ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hproj : j ≫ eC.hom ≫ pullback.fst c (specMap k K) = pullback.snd (specMap k K) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k K) (i ≫ c))
    [Algebra F (Limits.pullback (specMap k K) (i ≫ c)).functionField]
    (hfield : algebraMap F (Limits.pullback (specMap k K) (i ≫ c)).functionField =
      (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra (Limits.pullback (specMap k K) (i ≫ c)).functionField Ω]
      [Algebra F Ω]
    [IsScalarTower F (Limits.pullback (specMap k K) (i ≫ c)).functionField Ω]
    [IsSepClosed Ω] [IsSepClosure (Limits.pullback (specMap k K) (i ≫ c)).functionField Ω]
      [IsSepClosure F Ω]
    [∀ p : M.openBoundaryPlaces j, Algebra p.val.toValuationSubring Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower p.val.toValuationSubring F Ω]
    [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower K p.val.toValuationSubring Ω]
    (Q : ∀ p : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [∀ p, (Q p).IsMaximal]

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
  [Algebra R k] [IsFractionRing R k] [Algebra R K] [IsScalarTower R k K]
  (V : ValuationSubring K) [Algebra R V] [IsScalarTower R V K]
  [IsLocalHom (algebraMap R V)] (q : ℕ) [Fact q.Prime]
  [CharP (IsLocalRing.ResidueField R) q]

include R eC heC hj hproj hbase hfield Q in
/-- The compactification kernel maps to zero in the torsion-free coinvariants
of inertia reindexed by the fixed change of coefficient comparison. -/
theorem splitBoundary_valuationInertia_compactificationKernel_conjugateLabel :
    let η := Spec.map (CommRingCat.ofHom (algebraMap (Limits.pullback (specMap k K) (i ≫
      c)).functionField Ω))
    let xi := η ≫ (Limits.pullback (specMap k K) (i ≫ c)).fromSpecStalk (genericPoint
      (↑(Limits.pullback (specMap k K) (i ≫ c)) : Type))
    ∀ (_hcoef : xi ≫ pullback.fst (specMap k K) (i ≫ c) = ξ K Ω)
      (hactualBase : (xi ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c) = ξ k Ω),
    (∀ p : M.openBoundaryPlaces j,
      ∃ (mark : SchemeHomOver (𝟙 (Spec (.of k))) c)
        (x : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase),
        M.pointEquivPlace x = p.val ∧
        x.1 ≫ eC.hom ≫ pullback.fst c (specMap k K) = specMap k K ≫ mark.1) →
    let δ := coefficientProjectionConjugator k K Ω (i ≫ c)
      (xi ≫ pullback.snd (specMap k K) (i ≫ c)) hactualBase
    ∀ (f : (V.inertiaSubgroup k) →* (V.inertiaSubgroup k)),
    (∀ d : V.inertiaSubgroup k, (f d).val.val = δ * d.val.val * δ⁻¹) →
    let ι := ((V.decompositionSubgroup k).subtype.comp (V.inertiaSubgroup k).subtype).comp f
    let ρ := (geometricPrimaryGaloisRepresentation k K (i ≫ c) xi q
      (ContinuousMulEquiv.refl (AbelianProPQuotient q (π₁ᵉᵗ(xi))))).comp ι
    let a := AbelianProPQuotient.mapLinear q (π₁ᵉᵗ(xi)) (fundamentalGroupHom j xi)
    LinearMap.ker a ≤ LinearMap.ker (inertiaTorsionFreeProjection q ρ) := by
  intro η xi hcoef hactualBase hsplit δ f hf ι ρ a
  let : Finite (M.openBoundaryPlaces j) := M.openBoundaryPlaces_finite j
  let : Fintype (M.openBoundaryPlaces j) := Fintype.ofFinite _
  let : Algebra K M.C.functionField := M.functionFieldAlgebra
  let : Algebra.EssFiniteType K F := (Algebra.EssFiniteType.iff_of_algEquiv M.ffAlgEquiv).mpr
    (AlgebraicCurve.essFiniteType_functionField M.toBase)
  let : IsCurveOver K F :=
    isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
      M.toBase M.ffEquiv M.ffEquiv_algebraMap
  let : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  let : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  let : IsIntegrallyClosed Γ(Spec (.of K), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  let : IsNormalIntegral M.C := IsNormalIntegral.of_stalks M.C
    (fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk M.toBase x).2)
  let b := boundaryPlaceInertiaHom M j hj hfield Q
  let hp : IsUnit (q : K) := isUnit_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)
  let : Module.Finite ℤ_[q] (Additive (AbelianProPQuotient q (π₁ᵉᵗ(xi)))) :=
    (finite_free_abelianProP_curve M j q hp xi).2
  apply ker_le_inertiaTorsionFreeProjection_of_valuationCyclotomicBoundary (R := R)
    V q ρ a (fun s => cyclotomicBoundaryLinear K q (b s))
  · intro s d
    have h := splitBoundary_primary_action_conjugateLabel
      k K c i M eC heC j hj hproj hbase hfield Q hcoef hactualBase hsplit q d.val.val s
    change (cyclotomicBoundaryLinear K q (b s)).comp
        (TateModule.rep q (Additive Kˣ) Gal(K/k) d.val.val) =
      (geometricPrimaryGaloisRepresentation k K (i ≫ c) xi q
        (ContinuousMulEquiv.refl (AbelianProPQuotient q (π₁ᵉᵗ(xi)))) ((f d).val.val)).comp
          (cyclotomicBoundaryLinear K q (b s))
    rw [hf]
    exact h
  · intro z hz
    let m := fundamentalGroupHom j xi
    have hsurj : Function.Surjective m :=
      FiniteEtale.fundamentalGroupHom_surjective_of_isOpenImmersion j xi
    have hrange : (continuousPiCoprod b).toMonoidHom.range =
      (TopologicalAbelianization.map m).toMonoidHom.ker :=
      boundaryInertiaMap_range M j hj hfield Q
    have hz' : z.toMul ∈ (AbelianProPQuotient.map q m).toMonoidHom.ker :=
      congrArg Additive.toMul (LinearMap.mem_ker.mp hz)
    exact exists_cyclotomicBoundarySum_of_mem_primaryKernel q m hsurj b hrange z hz'

include R eC heC hj hproj hbase hfield Q in
/-- The original compactification kernel of a split open curve is
annihilated on torsion-free valuation-inertia coinvariants. -/
theorem splitBoundary_valuationInertia_compactificationKernel :
    let η := Spec.map (CommRingCat.ofHom (algebraMap (Limits.pullback (specMap k K) (i ≫
      c)).functionField Ω))
    let xi := η ≫ (Limits.pullback (specMap k K) (i ≫ c)).fromSpecStalk (genericPoint
      (↑(Limits.pullback (specMap k K) (i ≫ c)) : Type))
    ∀ (_hcoef : xi ≫ pullback.fst (specMap k K) (i ≫ c) = ξ K Ω)
      (hactualBase : (xi ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c) = ξ k Ω)
      (_halign : fieldFiberExtensionIso k K Ω ≪≫
        (eqToIso (congrArg fiber hactualBase)).symm =
          ((nonempty_fiber_iso
            ((xi ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c))
            (ξ k K)).some).symm),
    (∀ p : M.openBoundaryPlaces j,
      ∃ (mark : SchemeHomOver (𝟙 (Spec (.of k))) c)
        (x : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase),
        M.pointEquivPlace x = p.val ∧
        x.1 ≫ eC.hom ≫ pullback.fst c (specMap k K) = specMap k K ≫ mark.1) →
    let ι := (V.decompositionSubgroup k).subtype.comp (V.inertiaSubgroup k).subtype
    let ρ := (geometricPrimaryGaloisRepresentation k K (i ≫ c) xi q
      (ContinuousMulEquiv.refl (AbelianProPQuotient q (π₁ᵉᵗ(xi))))).comp ι
    let a := AbelianProPQuotient.mapLinear q (π₁ᵉᵗ(xi)) (fundamentalGroupHom j xi)
    LinearMap.ker a ≤ LinearMap.ker (inertiaTorsionFreeProjection q ρ) := by
  intro η xi hcoef hactualBase halign hsplit ι ρ a
  let p₀ := pullback.snd (specMap k K) (i ≫ c)
  have hf (d : V.inertiaSubgroup k) :
      ((MonoidHom.id (V.inertiaSubgroup k)) d).val.val =
        coefficientProjectionConjugator k K Ω (i ≫ c) (xi ≫ p₀) hactualBase * d.val.val *
          (coefficientProjectionConjugator k K Ω (i ≫ c) (xi ≫ p₀) hactualBase)⁻¹ := by
    have hδ := coefficientProjectionConjugator_eq_one_of_aligned k K Ω
      (i ≫ c) (xi ≫ p₀) hactualBase halign
    simp only [MonoidHom.id_apply, hδ, _root_.one_mul, inv_one, _root_.mul_one]
  have H := splitBoundary_valuationInertia_compactificationKernel_conjugateLabel (R := R)
    k K c i M eC heC j hj hproj hbase hfield Q V q hcoef hactualBase hsplit
      (MonoidHom.id _) hf
  let r := geometricPrimaryGaloisRepresentation k K (i ≫ c) xi q
    (ContinuousMulEquiv.refl (AbelianProPQuotient q (π₁ᵉᵗ(xi))))
  have hcomp : r.comp (ι.comp (MonoidHom.id _)) = ρ :=
    congrArg (fun m ↦ r.comp m) (MonoidHom.comp_id ι)
  have hkernel : LinearMap.ker a ≤
      LinearMap.ker (inertiaTorsionFreeProjection q (r.comp (ι.comp (MonoidHom.id _)))) := H
  rw [hcomp] at hkernel
  exact hkernel

end AnabelianGeometry.WeightFiltration
