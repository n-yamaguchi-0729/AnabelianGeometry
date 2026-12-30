module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.FunctionFields.Constants.RatFuncConstantExtensionOrders
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.SplitCyclicCharacterReference
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedDecompositionCorrespondence
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedInertiaCorrespondence
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.SplitNamedCyclicPrimaryComparison
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.SplitNormalizedCyclicUnit

/-!
# Transport of the normalized original cyclic-cover characters

The common inertia unit gives the geometric comparison of the two literal
coordinate covers. Their common reference cusp removes the remaining
arithmetic discrepancy. The comparison is on the original marked
metabelian groups, with the original cover's fiber action.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace AnabelianGeometry.KummerTheory
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.ProC
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] Classical.propDecidable MvPolynomial.gradedAlgebra Polynomial.algebra
  markedCuspSourceSMulRatFunc

local instance normalizedCyclicCharacterArithmeticChart
    (k : Type) [Field k] (s : Finset (Projectivization k (k × k))) :
    IsOpenImmersion (show (rationalConfigurationOpen s : Scheme) ⟶
      (projectiveLineRatFuncModel k).C from (rationalConfigurationOpen s).ι) :=
  inferInstanceAs (IsOpenImmersion (rationalConfigurationOpen s).ι)

/-- The genuine arithmetic coordinate cover of the original split open. -/
def rationalConfigurationArithmeticCyclicCover
    (k : Type) [Field k] [CharZero k]
    (s : Finset (Projectivization k (k × k))) (n : ℕ+)
    (u : Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen s).ι) n) :
    FiniteEtale (rationalConfigurationOpen s : Scheme) :=
  let M := projectiveLineRatFuncModel k
  let j := (rationalConfigurationOpen s).ι
  M.openKummerCover (M.openBoundaryPlaces j) n
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero)) u j
    (rationalConfigurationOpen_denseRange k s) (M.place_not_mem_openBoundaryPlaces j)

private theorem splitCyclicReferenceDecomposition_transport
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime]
    (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell ≃ₜ*
      rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell)
    (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ t Ω₂ ell (Φ γ) =
      rationalConfigurationRetainedProjection k κ s Ω₁ ell γ)
    (p₁ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s))
    (p₂ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ t))
    (hI : (rationalConfigurationPrimaryInertia k κ s Ω₁ ell p₁).map
        (rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ).toMonoidHom =
      rationalConfigurationPrimaryInertia k κ t Ω₂ ell p₂) :
    let F₁ := arithmeticProPMetabelianMk ell (rationalConfigurationArithmeticProjection k κ s Ω₁)
    let F₂ := arithmeticProPMetabelianMk ell (rationalConfigurationArithmeticProjection k κ t Ω₂)
    let D₁ := (rationalConfigurationChosenDecomposition k κ s Ω₁ p₁).map F₁.toMonoidHom
    let D₂ := (rationalConfigurationChosenDecomposition k κ t Ω₂ p₂).map F₂.toMonoidHom
    ∃ a : rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell,
      D₁.map Φ.toMonoidHom = D₂.map (MulAut.conj a).toMonoidHom := by
  intro F₁ F₂ D₁ D₂
  obtain ⟨d, hd⟩ := rationalConfiguration_marked_metabelian_inertia_conjugacy
    k κ s t hs ht Ω₁ Ω₂ ell Φ hΦ p₁ p₂ hI
  obtain ⟨_, hD⟩ := rationalConfigurationMetabelianDecomposition_map_of_inertia
    k κ s t hs ht Ω₁ Ω₂ ell Φ hΦ p₁ p₂ d hd
  let d₂ := (rationalConfigurationRetainedKernelEquiv k κ t Ω₂ ell d).val
  have hD' : (D₁.map Φ.toMonoidHom).map (MulAut.conj d₂).toMonoidHom = D₂ := hD
  have hInv : (MulAut.conj d₂).symm.toMonoidHom = (MulAut.conj d₂⁻¹).toMonoidHom := by
    apply MonoidHom.ext
    intro x
    change (MulAut.conj d₂).symm x = (MulAut.conj d₂⁻¹) x
    simp only [MulAut.conj_symm_apply, MulAut.conj_apply, inv_inv]
  have h := (Subgroup.map_symm_eq_iff_map_eq
    (D₁.map Φ.toMonoidHom) (e := MulAut.conj d₂)).mpr hD'
  exact ⟨d₂⁻¹, h.symm.trans (congrArg (fun f => D₂.map f) hInv)⟩

/-- The original normalized coordinate covers' arithmetic characters correspond
by the residue of the common inertia unit. Their monodromy formula is on the
literal fibers of the original covers, at the actual original basepoints. -/
theorem splitNormalizedCyclicCharacter_transport
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime] (r : ℕ) (n : ℕ+) (hnp : (n : ℕ) = ell ^ r)
    [HasEnoughRootsOfUnity k (n : ℕ)]
    (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell ≃ₜ*
      rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell)
    (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ t Ω₂ ell (Φ γ) =
      rationalConfigurationRetainedProjection k κ s Ω₁ ell γ)
    (τ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s) ≃
          (projectiveLineRatFuncModel κ).openBoundaryPlaces
            (rationalConfigurationBaseChangeChart k κ t))
    (hτ : ∀ v, (rationalConfigurationPrimaryInertia k κ s Ω₁ ell v).map
        (rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ).toMonoidHom =
      rationalConfigurationPrimaryInertia k κ t Ω₂ ell (τ v))
    (a₁ b₁ c₁ : s) (hca : c₁ ≠ a₁) (hcb : c₁ ≠ b₁)
    (a₂ b₂ c₂ : t)
    (ha : τ (rationalConfigurationBoundaryPlace k κ s a₁) =
      rationalConfigurationBoundaryPlace k κ t a₂)
    (hb : τ (rationalConfigurationBoundaryPlace k κ s b₁) =
      rationalConfigurationBoundaryPlace k κ t b₂)
    (hc : τ (rationalConfigurationBoundaryPlace k κ s c₁) =
      rationalConfigurationBoundaryPlace k κ t c₂)
    (ha₁ : (rationalConfigurationBoundaryPlace k κ s a₁).val =
      RationalFunctionField.placeOfPoint κ 0)
    (hb₁ : (rationalConfigurationBoundaryPlace k κ s b₁).val =
      RationalFunctionField.placeInfty κ)
    (ha₂ : (rationalConfigurationBoundaryPlace k κ t a₂).val =
      RationalFunctionField.placeOfPoint κ 0)
    (hb₂ : (rationalConfigurationBoundaryPlace k κ t b₂).val =
      RationalFunctionField.placeInfty κ)
    (hc₁ : c₁.val.rep.2 ≠ 0) (hc₁' : c₁.val.rep.1 / c₁.val.rep.2 = 1)
    (hc₂ : c₂.val.rep.2 ≠ 0) (hc₂' : c₂.val.rep.1 / c₂.val.rep.2 = 1)
    (u₁ : Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen s).ι) n)
    (u₂ : Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen t).ι) n)
    (hu₁ : (u₁.val : RatFunc k) = RatFunc.X) (hu₂ : (u₂.val : RatFunc k) = RatFunc.X) :
    let X₁ : Scheme := (rationalConfigurationOpen s : Scheme)
    let X₂ : Scheme := (rationalConfigurationOpen t : Scheme)
    let : Algebra X₁.functionField Ω₁ := rationalConfigurationOriginalAmbientAlgebra k κ s Ω₁
    let : Algebra X₂.functionField Ω₂ := rationalConfigurationOriginalAmbientAlgebra k κ t Ω₂
    let : Algebra (RatFunc k) Ω₁ := rationalConfigurationArithmeticAmbientAlgebra k κ s Ω₁
    let : Algebra (RatFunc k) Ω₂ := rationalConfigurationArithmeticAmbientAlgebra k κ t Ω₂
    let : Algebra κ Ω₁ := rationalConfigurationConstantAmbientAlgebra k κ s Ω₁
    let : Algebra κ Ω₂ := rationalConfigurationConstantAmbientAlgebra k κ t Ω₂
    let : IsSepClosure X₁.functionField Ω₁ :=
      (rationalConfigurationOriginalField_suppliers k κ s Ω₁).2.2.2.2.1
    let : IsSepClosure X₂.functionField Ω₂ :=
      (rationalConfigurationOriginalField_suppliers k κ t Ω₂).2.2.2.2.1
    let W₁ := rationalConfigurationArithmeticCyclicCover k s n u₁
    let W₂ := rationalConfigurationArithmeticCyclicCover k t n u₂
    let T₁ := (fiber (rationalConfigurationArithmeticBasePoint k κ s Ω₁)).obj W₁
    let T₂ := (fiber (rationalConfigurationArithmeticBasePoint k κ t Ω₂)).obj W₂
    let A := rootsOfUnity (n : ℕ) κ
    let : TopologicalSpace A := ⊥
    let B₁ := rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell
    let B₂ := rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell
    let F₁ := arithmeticProPMetabelianMk ell (rationalConfigurationArithmeticProjection k κ s Ω₁)
    let F₂ := arithmeticProPMetabelianMk ell (rationalConfigurationArithmeticProjection k κ t Ω₂)
    ∃ (χ₁ : B₁ →ₜ* A) (χ₂ : B₂ →ₜ* A)
      (t₁ : Torsor A T₁) (t₂ : Torsor A T₂)
      (w₁ : Pic0.openKummerUnits κ (RatFunc κ)
        ((projectiveLineRatFuncModel κ).openBoundaryPlaces
          (rationalConfigurationBaseChangeChart k κ s)) n)
      (w₂ : Pic0.openKummerUnits κ (RatFunc κ)
        ((projectiveLineRatFuncModel κ).openBoundaryPlaces
          (rationalConfigurationBaseChangeChart k κ t)) n),
      (w₁.val : RatFunc κ) = RatFunc.X ∧ (w₂.val : RatFunc κ) = RatFunc.X ∧
      (∀ g, χ₁ (F₁ (rationalConfigurationGeometricInclusion k κ s Ω₁ g)) =
        rationalConfigurationNamedKummerCharacter k κ s Ω₁ n w₁ g) ∧
      (∀ g, χ₂ (F₂ (rationalConfigurationGeometricInclusion k κ t Ω₂ g)) =
        rationalConfigurationNamedKummerCharacter k κ t Ω₂ n w₂ g) ∧
      ArithmeticFiberRootCoordinate κ X₁ Ω₁ (n : ℕ) W₁
        (rationalConfigurationArithmeticBasePoint k κ s Ω₁)
        (algebraMap (RatFunc k) Ω₁ (u₁.val : RatFunc k)) (algebraMap κ Ω₁) t₁ ∧
      ArithmeticFiberRootCoordinate κ X₂ Ω₂ (n : ℕ) W₂
        (rationalConfigurationArithmeticBasePoint k κ t Ω₂)
        (algebraMap (RatFunc k) Ω₂ (u₂.val : RatFunc k)) (algebraMap κ Ω₂) t₂ ∧
      (∀ γ y, γ • y = t₁.toMulAction.toSMul.smul (χ₁ (F₁ γ)) y) ∧
      (∀ γ y, γ • y = t₂.toMulAction.toSMul.smul (χ₂ (F₂ γ)) y) ∧
      ∃ (e : Multiplicative ℤ_[ell] ≃ₜ*
        ((primeToRootsSystem κ κ).inverseLimit ⧸
          proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit))
        (v : ℤ_[ell]ˣ),
        (∀ w (b : ℤ_[ell]),
          rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ
            (rationalConfigurationPrimaryBoundaryHom k κ s Ω₁ ell w
              (e (Multiplicative.ofAdd b))) =
          rationalConfigurationPrimaryBoundaryHom k κ t Ω₂ ell (τ w)
            (e (Multiplicative.ofAdd ((v : ℤ_[ell]) * b)))) ∧
        ∀ x, χ₂ (Φ x) = χ₁ x ^ (((v : ℤ_[ell]).toZModPow r).val) := by
  intro X₁ X₂ orig₁ orig₂ arith₁ arith₂ const₁ const₂ sep₁ sep₂ W₁ W₂ T₁ T₂ A top B₁ B₂ F₁ F₂
  let : DiscreteTopology A := ⟨rfl⟩
  let p₁ := rationalConfigurationBoundaryPlace k κ s c₁
  let p₂ := rationalConfigurationBoundaryPlace k κ t c₂
  let E₁ := rationalConfigurationBoundaryPlaceEquiv k κ s
  let E₂ := rationalConfigurationBoundaryPlaceEquiv k κ t
  have hca₂ : c₂ ≠ a₂ := by
    intro h
    apply hca
    apply E₁.injective
    apply τ.injective
    exact hc.trans ((congrArg E₂ h).trans ha.symm)
  have hcb₂ : c₂ ≠ b₂ := by
    intro h
    apply hcb
    apply E₁.injective
    apply τ.injective
    exact hc.trans ((congrArg E₂ h).trans hb.symm)
  let M := projectiveLineRatFuncModel κ
  let j₁ := rationalConfigurationBaseChangeChart k κ s
  let j₂ := rationalConfigurationBaseChangeChart k κ t
  have hza₁ : RationalFunctionField.placeOfPoint κ 0 ∈ M.openBoundaryPlaces j₁ :=
    ha₁ ▸ (rationalConfigurationBoundaryPlace k κ s a₁).property
  have hia₁ : RationalFunctionField.placeInfty κ ∈ M.openBoundaryPlaces j₁ :=
    hb₁ ▸ (rationalConfigurationBoundaryPlace k κ s b₁).property
  have hza₂ : RationalFunctionField.placeOfPoint κ 0 ∈ M.openBoundaryPlaces j₂ :=
    ha₂ ▸ (rationalConfigurationBoundaryPlace k κ t a₂).property
  have hia₂ : RationalFunctionField.placeInfty κ ∈ M.openBoundaryPlaces j₂ :=
    hb₂ ▸ (rationalConfigurationBoundaryPlace k κ t b₂).property
  let w₁ := normalizedCyclicKummerUnit n (M.openBoundaryPlaces j₁) hza₁ hia₁
  let w₂ := normalizedCyclicKummerUnit n (M.openBoundaryPlaces j₂) hza₂ hia₂
  have hw₁ : (w₁.val : RatFunc κ) = algebraMap (RatFunc k) (RatFunc κ) (u₁.val : RatFunc k) :=
    ((congrArg (algebraMap (RatFunc k) (RatFunc κ)) hu₁).trans ratFunc_constantExtension_map_X).symm
  have hw₂ : (w₂.val : RatFunc κ) = algebraMap (RatFunc k) (RatFunc κ) (u₂.val : RatFunc k) :=
    ((congrArg (algebraMap (RatFunc k) (RatFunc κ)) hu₂).trans ratFunc_constantExtension_map_X).symm
  obtain ⟨hdiv₁, href₁⟩ := rationalConfiguration_standardCyclicUnit_conditions
    k κ s a₁ b₁ c₁ ha₁ hb₁ hc₁ hc₁' n u₁ hu₁
  obtain ⟨hdiv₂, href₂⟩ := rationalConfiguration_standardCyclicUnit_conditions
    k κ t a₂ b₂ c₂ ha₂ hb₂ hc₂ hc₂' n u₂ hu₂
  have hgeom₁ (P : Place κ (RatFunc κ)) :
      P.ord (algebraMap (RatFunc k) (RatFunc κ) (u₁.val : RatFunc k)) =
        1 * ((if P = (E₁ a₁).val then 1 else 0) - (if P = (E₁ b₁).val then 1 else 0)) :=
    (hdiv₁ P).trans (one_mul _).symm
  have hgeom₂ (P : Place κ (RatFunc κ)) :
      P.ord (algebraMap (RatFunc k) (RatFunc κ) (u₂.val : RatFunc k)) =
        1 * ((if P = (E₂ a₂).val then 1 else 0) - (if P = (E₂ b₂).val then 1 else 0)) :=
    (hdiv₂ P).trans (one_mul _).symm
  have hroots := restrictRootsOfUnity_eq_self_of_hasEnoughRootsOfUnity k κ n
  obtain ⟨t₁, hcoord₁, χ₁, hact₁, hχ₁, hnorm₁⟩ :=
    rationalConfiguration_namedKummer_metabelianCharacter_at_unit_cusp
      k κ s a₁ b₁ c₁ hca hcb Ω₁ 1 n u₁ hgeom₁ hroots ell r hnp w₁ hw₁ href₁
  obtain ⟨t₂, hcoord₂, χ₂, hact₂, hχ₂, hnorm₂⟩ :=
    rationalConfiguration_namedKummer_metabelianCharacter_at_unit_cusp
      k κ t a₂ b₂ c₂ hca₂ hcb₂ Ω₂ 1 n u₂ hgeom₂ hroots ell r hnp w₂ hw₂ href₂
  obtain ⟨τ', hτ', e, v, hv⟩ :=
    bare_rationalConfiguration_markedPrimaryBoundary_common_unit k κ s t hs ht Ω₁ Ω₂ ell Φ hΦ
  have hτeq : τ' = τ := by
    apply Equiv.ext
    intro w
    apply rationalConfigurationPrimaryInertia_injective k κ t ht Ω₂ ell
    exact (hτ' w).symm.trans (hτ w)
  subst τ'
  have hord (w : M.openBoundaryPlaces j₁) :
      (τ w).val.ord (w₂.val : RatFunc κ) = w.val.ord (w₁.val : RatFunc κ) := by
    have hiff (a : s) (b : t) (h : τ (E₁ a) = E₂ b) :
        (τ w).val = (E₂ b).val ↔ w.val = (E₁ a).val := by
      constructor
      · intro he
        exact congrArg Subtype.val (τ.injective ((Subtype.ext he).trans h.symm))
      · intro he
        exact congrArg Subtype.val ((congrArg τ (Subtype.ext he)).trans h)
    calc
      (τ w).val.ord (w₂.val : RatFunc κ) =
          (if (τ w).val = (E₂ a₂).val then 1 else 0) -
            (if (τ w).val = (E₂ b₂).val then 1 else 0) :=
        (congrArg (fun f => (τ w).val.ord f) hw₂).trans (hdiv₂ (τ w).val)
      _ = (if w.val = (E₁ a₁).val then 1 else 0) - (if w.val = (E₁ b₁).val then 1 else 0) := by
        rw [hiff a₁ a₂ ha, hiff b₁ b₂ hb]
      _ = w.val.ord (w₁.val : RatFunc κ) :=
        (hdiv₁ w.val).symm.trans (congrArg (fun f => w.val.ord f) hw₁.symm)
  have hprim := splitNamedKummer_markedPrimaryCharacter_transport
    k κ s t Ω₁ Ω₂ ell r n hnp w₁ w₂ Φ hΦ τ hord e (v : ℤ_[ell]) hv χ₁ χ₂ hχ₁ hχ₂
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have hcard : Nat.card A = ell ^ r :=
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity κ (n : ℕ)).trans hnp
  let vPow := finitePadicUnitPowerEquiv ell r A hcard v
  have hker := rationalConfigurationRetainedCharacters_eq_on_kernel_of_primary
    k κ s t Ω₁ Ω₂ ell Φ hΦ χ₁ χ₂ vPow hprim
  obtain ⟨d, hD⟩ := splitCyclicReferenceDecomposition_transport
    k κ s t hs ht Ω₁ Ω₂ ell Φ hΦ p₁ p₂ ((hτ p₁).trans (congrArg
      (rationalConfigurationPrimaryInertia k κ t Ω₂ ell) hc))
  have hwhole := bare_rationalConfiguration_markedCyclicCharacter_eq
    k κ s t Ω₁ Ω₂ ell Φ p₁ p₂ d χ₁.toMonoidHom χ₂.toMonoidHom vPow hD hnorm₁ hnorm₂ hker
  exact ⟨χ₁, χ₂, t₁, t₂, w₁, w₂, rfl, rfl, hχ₁, hχ₂,
    hcoord₁, hcoord₂, hact₁, hact₂, e, v, hv, hwhole⟩

end AnabelianGeometry.WeightFiltration
