/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.CoverCuspOrbitSourceAction
public import Nyll.AnabelianGeometry.CuspidalInertia.CuspCoverOrbitNaturality
public import Nyll.AnabelianGeometry.CuspidalInertia.RecognizedCuspLifts
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianCuspCoefficientAction

/-! # Descent of the geometric cover markings to the coefficient action -/

@[expose] public section

noncomputable section

open AlgebraicCurve IsDedekindDomain KummerTheory
open EtaleFundamentalGroups.Inertia AnabelianGeometry.WeightFiltration
open scoped Pointwise

namespace AnabelianGeometry.CuspidalInertia

attribute [local instance] Place.instIsDedekindDomainIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  normalizationInertiaImageAction

/-- Every marked lift has a representative in any group surjecting
onto the geometric kernel, at one of the original boundary labels. -/
theorem exists_arithmeticCuspMark_representative
    {E D S : Type*} [Group E] [Group D] (G : Subgroup E)
    (J : S → Subgroup G)
    (hJ : ∀ (a : E) L, L ∈ arithmeticCuspLifts G (fun s => (J s).map G.subtype) →
      L.map (MulAut.conj a).toMonoidHom ∈
        arithmeticCuspLifts G (fun s => (J s).map G.subtype))
    (q : D →* G) (hq : Function.Surjective q) :
    let T := arithmeticCuspLifts G (fun s => (J s).map G.subtype)
    let : MulAction E T := arithmeticCuspLiftAction G _ hJ
    ∀ x : T, ∃ (s : S) (a : D), x = q a • arithmeticCuspMark G J s := by
  intro T act x
  obtain ⟨s, a, ha⟩ := x.property
  obtain ⟨β, rfl⟩ := hq a
  exact ⟨s, β, Subtype.ext ha⟩

/-- For a normalizing arithmetic lift, the action on every cover cusp
is the literal semilinear action of that lift on the covering field. -/
theorem coverCuspOrbit_place_coefficient_action
    {κ F L Ω : Type} [Field κ] [Field F] [Field L] [Field Ω]
    [Algebra κ F] [Algebra κ L] [Algebra F L] [IsScalarTower κ F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω] [IsSepClosure F Ω]
    {E Γ S : Type*} [Group E] [Group Γ] (π : E →* Γ) (H : Subgroup E)
    (J : S → Subgroup π.ker)
    (hI : ∀ (a : E) (I : Subgroup E),
      I ∈ arithmeticCuspLifts π.ker (fun s => (J s).map π.ker.subtype) →
      I.map (MulAut.conj a).toMonoidHom ∈
        arithmeticCuspLifts π.ker (fun s => (J s).map π.ker.subtype))
    (q : Gal(Ω/F) →* π.ker) (hq : Function.Surjective q)
    (j : Gal(Ω/F) →* E) (hj : π.ker.subtype.comp q = j)
    (b : H) (σ : Γ) (hb : π b = σ)
    (v : S → Place κ F) (gF : SemilinearAut κ F) (gL : SemilinearAut κ L)
    (a : Ω ≃+* Ω)
    (hf : ∀ x : F, a (algebraMap F Ω x) = algebraMap F Ω (SemilinearAut.toRingAut gF x))
    (hg : ∀ x : L, a (algebraMap L Ω x) = algebraMap L Ω (SemilinearAut.toRingAut gL x))
    (hcom : ∀ ρ : Gal(Ω/F),
      (q (semilinearGaloisConjugateEquiv (SemilinearAut.toRingAut gF) a hf ρ) : E) =
        (b : E) * (q ρ : E) * (b : E)⁻¹)
    (hplace : ∀ s, ∃ w, v w = gF • v s)
    [∀ s, Algebra (v s).toValuationSubring Ω]
    [∀ s, IsScalarTower (v s).toValuationSubring F Ω]
    [∀ s, IsScalarTower (v s).toValuationSubring L Ω]
    (Q : ∀ s, Ideal (integralClosure (v s).toValuationSubring Ω)) [∀ s, (Q s).IsMaximal]
    (hmark : ∀ s, (arithmeticCuspMark π.ker J s).val = ((Q s).inertia Gal(Ω/F)).map j)
    (hπ : Function.Surjective (π.comp H.subtype)) :
    let I := fun s => (J s).map π.ker.subtype
    let T := arithmeticCuspLifts π.ker I
    let t := arithmeticCuspMark π.ker J
    let : MulAction E T := arithmeticCuspLiftAction π.ker I hI
    let : MulAction H T := MulAction.compHom T H.subtype
    let H₀ := H.subgroupOf π.ker
    let O := MulAction.orbitRel.Quotient H₀ T
    let O' := MulAction.orbitRel.Quotient (π.comp H.subtype).ker T
    let e := coverCuspKernelOrbitEquiv π H (T := T)
    let : MulAction Γ O' := cuspOrbitGaloisAction (π.comp H.subtype) hπ
    ∀ (B : O → Place κ L),
      (∀ (s : S) (ρ : Gal(Ω/F)), ∃ P : HeightOneSpectrum (Place.integralClosureAt L (v s)),
        B (Quotient.mk (MulAction.orbitRel H₀ T) (q ρ • t s)) = Place.placeOfPrime P ∧
        P.asIdeal = absoluteNormalizationPrimeContraction
          (A := (v s).toValuationSubring) (L := L) (Omega := Ω) (ρ • Q s)) →
      ∀ z : O', B (e (σ • z)) = gL • B (e z) := by
  intro I T t act hAct H₀ O O' e gal B hB z
  have hrange : ∀ x : T, ∃ (s : S) (ρ : Gal(Ω/F)), x = q ρ • t s :=
    exists_arithmeticCuspMark_representative π.ker J hI q hq
  have ht (s : S) : (t s).val = ((Q s).inertia Gal(Ω/F)).map (π.ker.subtype.comp q) :=
    (hmark s).trans (congrArg ((Q s).inertia Gal(Ω/F)).map hj.symm)
  rw [← hb]
  let j := cuspOrbitSubgroupMapEquiv π.ker.subtype H₀ (T := T)
  let B' : MulAction.orbitRel.Quotient (H₀.map π.ker.subtype) T → Place κ L := B ∘ j.symm
  have hB' (s : S) (ρ : Gal(Ω/F)) :
      ∃ P : HeightOneSpectrum (Place.integralClosureAt L (v s)),
        P.asIdeal = absoluteNormalizationPrimeContraction
          (A := (v s).toValuationSubring) (L := L) (Omega := Ω) (ρ • Q s) ∧
        B' (Quotient.mk (MulAction.orbitRel (H₀.map π.ker.subtype) T)
          ((π.ker.subtype.comp q) ρ • t s)) = Place.placeOfPrime P := by
    obtain ⟨P, hp, hQ⟩ := hB s ρ
    refine ⟨P, hQ, ?_⟩
    change B (j.symm (j (Quotient.mk (MulAction.orbitRel H₀ T) (q ρ • t s)))) = _
    exact (congrArg B (j.symm_apply_apply
      (Quotient.mk (MulAction.orbitRel H₀ T) (q ρ • t s)))).trans hp
  have hn := cover_geometricKernel_normalizer π H b
  have htranslate (s : S) (ρ : Gal(Ω/F)) :
      let x := Quotient.mk (MulAction.orbitRel (H₀.map π.ker.subtype) T)
        ((π.ker.subtype.comp q) ρ • t s)
      B' (cuspOrbitTranslate (H₀.map π.ker.subtype) (b : E) hn x) = gL • B' x := by
    obtain ⟨w, hw⟩ := hplace s
    obtain ⟨r, hr⟩ := exists_valuationRingEquiv_of_semilinear gF (v s) (v w) hw
    exact cuspCoverOrbit_place_source_action π.ker (H₀.map π.ker.subtype) I hI
      (π.ker.subtype.comp q) b hn (v s) (v w) r (SemilinearAut.toRingAut gF) gL a hf hg hr hcom
        (Q s) (Q w) (t s) (t w) (ht s) (ht w) B' (hB' s) (hB' w) ρ
  have hs : j (e (π b • z)) = cuspOrbitTranslate (H₀.map π.ker.subtype) (b : E) hn (j (e z)) :=
    coverCuspKernelOrbitEquiv_smul π H hπ b z
  have he : B' (cuspOrbitTranslate (H₀.map π.ker.subtype) (b : E) hn (j (e z))) =
      gL • B' (j (e z)) := by
    refine Quotient.inductionOn z ?_
    intro x
    obtain ⟨s, ρ, rfl⟩ := hrange x
    rw [coverCuspKernelOrbitEquiv_mk, cuspOrbitSubgroupMapEquiv_mk]
    exact htranslate s ρ
  have hx := (congrArg B' hs).trans he
  change B (j.symm (j (e (π b • z)))) = gL • B (j.symm (j (e z))) at hx
  simpa only [j.symm_apply_apply] using hx

end AnabelianGeometry.CuspidalInertia
