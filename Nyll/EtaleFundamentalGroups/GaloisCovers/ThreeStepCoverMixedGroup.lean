/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupFundamentalGroup
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiniteQuotientRealization
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PullbackComponent
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCovers

/-!
# Actual finite étale covers determined by geometric three-step quotients

The finite étale Galois correspondence realizes the preimage of a subgroup of
an arithmetic three-step quotient by a connected pointed covering scheme.
For a geometrically abelian cover, its actual mixed fundamental group is the
mixed group of the given subgroup. The arithmetic projection is composed
with the original pointed covering map. A marked three-step isomorphism
therefore constructs corresponding actual covers and identifies their mixed
groups over the original arithmetic base.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AlgebraicGeometry.FiniteEtale

universe u v

/-- An open subgroup has the topological-group structure of its underlying subgroup. -/
local instance coverOpenSubgroupTopologicalGroup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : OpenSubgroup G) : IsTopologicalGroup H :=
  inferInstanceAs (IsTopologicalGroup H.toSubgroup)

/-- An open subgroup of a compact group is compact. -/
local instance coverOpenSubgroupCompact
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (H : OpenSubgroup G) : CompactSpace H :=
  (openSubgroup_isClosed H).isClosedEmbedding_subtypeVal.compactSpace

/-- Arithmetic kernels are compact when the source is compact and the base is Hausdorff. -/
local instance coverArithmeticKernelCompact
    {P : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    (π : P →ₜ* Γ) : CompactSpace π.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]

/-- Restriction of the arithmetic projection through the actual pointed covering morphism. -/
abbrev pointedCoverArithmeticProjection
    (xi : Spec (.of Ω) ⟶ S) (π : π₁ᵉᵗ(xi) →ₜ* Γ)
    (A : FiniteEtale S) (x : Spec (.of Ω) ⟶ A.left) (hx : x ≫ A.hom = xi) :
    π₁ᵉᵗ(x) →ₜ* Γ :=
  π.comp (pointedFundamentalGroupHom A.hom x xi hx)

/-- For a scheme base, the restricted arithmetic map is the actual pointed
fundamental-group map of the composite structural morphism. -/
theorem pointedCoverArithmeticProjection_scheme
    (xi : Spec (.of Ω) ⟶ S) {B : Scheme.{u}} (c : S ⟶ B)
    (A : FiniteEtale S) (x : Spec (.of Ω) ⟶ A.left) (hx : x ≫ A.hom = xi) :
    pointedCoverArithmeticProjection xi (fundamentalGroupHom c xi) A x hx =
      pointedFundamentalGroupHom (A.hom ≫ c) x (xi ≫ c)
        (by rw [← Category.assoc, hx]) :=
  pointedFundamentalGroupHom_comp A.hom c x xi (xi ≫ c) hx rfl

variable [ConnectedSpace S] [IsSepClosed Ω] [T2Space Γ]

/-- A subgroup of the geometric three-step quotient containing its first
geometric commutator determines an actual connected cover and its marked
mixed fundamental group. The cover and the geometric-kernel comparison are
constructed from the original pointed fundamental group. -/
theorem exists_connectedCover_threeStepMixedEquiv
    (xi : Spec (.of Ω) ⟶ S) (π : π₁ᵉᵗ(xi) →ₜ* Γ)
    (H : OpenSubgroup (ArithmeticThreeStepQuotient π.toMonoidHom.ker))
    (hfirst : arithmeticFirstKernel (arithmeticThreeStepProjection π).toMonoidHom.ker ≤
      H.toSubgroup) (sigma : Set ℕ) :
    ∃ (A : FiniteEtale S) (_ : ConnectedSpace A.left)
      (x : Spec (.of Ω) ⟶ A.left) (hx : x ≫ A.hom = xi)
      (e : π₁ᵉᵗ(x) ≃ₜ* threeStepCoverPreimage π H),
      (∀ g, (e g : π₁ᵉᵗ(xi)) = pointedFundamentalGroupHom A.hom x xi hx g) ∧
      ∃ q : ArithmeticQuotient sigma
          (pointedCoverArithmeticProjection xi π A x hx).toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma (threeStepCoverQuotientProjection π H).toMonoidHom.ker,
        (∀ g, q (arithmeticMk sigma
          (pointedCoverArithmeticProjection xi π A x hx).toMonoidHom.ker g) =
          arithmeticMk sigma (threeStepCoverQuotientProjection π H).toMonoidHom.ker
            (threeStepCoverMap π H (e g))) ∧
        ∀ z, arithmeticProjection sigma (threeStepCoverQuotientProjection π H) (q z) =
          arithmeticProjection sigma (pointedCoverArithmeticProjection xi π A x hx) z := by
  obtain ⟨A, hA, x, hx, e, he⟩ :=
    exists_connectedCover_lift_fundamentalGroup_equiv_openSubgroup xi
      (threeStepCoverPreimage π H)
  have he' (g : π₁ᵉᵗ(x)) :
      (e g : π₁ᵉᵗ(xi)) = pointedFundamentalGroupHom A.hom x xi hx g :=
    (he g).trans (pointedFundamentalGroupHom_apply A.hom x xi hx g).symm
  let πA := pointedCoverArithmeticProjection xi π A x hx
  let πH := threeStepCoverOriginalProjection π H
  have heπ (g : π₁ᵉᵗ(x)) : πH (e g) = πA g := by
    change π (e g : π₁ᵉᵗ(xi)) = π (pointedFundamentalGroupHom A.hom x xi hx g)
    exact congrArg π (he' g)
  have hker : πA.toMonoidHom.ker.map e.toMulEquiv.toMonoidHom = πH.toMonoidHom.ker := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      change πH (e g) = 1
      exact (heπ g).trans hg
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change πA (e.symm y) = 1
      rw [← heπ, e.apply_symm_apply]
      exact hy
  let c := arithmeticCongr sigma πA.toMonoidHom.ker πH.toMonoidHom.ker e hker
  let m := threeStepCoverMixedEquiv π H hfirst sigma
  refine ⟨A, hA, x, hx, e, he', c.trans m, ?_, ?_⟩
  · intro g
    change m (c (arithmeticMk sigma πA.toMonoidHom.ker g)) = _
    rw [arithmeticCongr_apply_mk, threeStepCoverMixedEquiv_apply_mk]
  · intro z
    exact (threeStepCoverMixedEquiv_over_base π H hfirst sigma (c z)).trans
      (arithmeticCongr_over_base sigma πA πH e hker heπ z)

/-- A marked geometric three-step isomorphism constructs corresponding actual
finite étale covering schemes whose mixed fundamental groups are isomorphic
over the same arithmetic base. No lift to the original full groups is needed. -/
theorem exists_connectedCovers_mixedEquiv_with_representatives_of_threeStep
    {T : Scheme.{u}} [ConnectedSpace T]
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (xi : Spec (.of Ω) ⟶ S) (yi : Spec (.of Ω') ⟶ T)
    (πS : π₁ᵉᵗ(xi) →ₜ* Γ) (πT : π₁ᵉᵗ(yi) →ₜ* Γ)
    (e : ArithmeticThreeStepQuotient πS.toMonoidHom.ker ≃ₜ*
      ArithmeticThreeStepQuotient πT.toMonoidHom.ker)
    (he : ∀ g, arithmeticThreeStepProjection πT (e g) = arithmeticThreeStepProjection πS g)
    (H : OpenSubgroup (ArithmeticThreeStepQuotient πS.toMonoidHom.ker))
    (hfirst : arithmeticFirstKernel (arithmeticThreeStepProjection πS).toMonoidHom.ker ≤
      H.toSubgroup) (sigma : Set ℕ) :
    ∃ (A : FiniteEtale S) (B : FiniteEtale T)
      (_ : ConnectedSpace A.left) (_ : ConnectedSpace B.left)
      (x : Spec (.of Ω) ⟶ A.left) (y : Spec (.of Ω') ⟶ B.left)
      (hx : x ≫ A.hom = xi) (hy : y ≫ B.hom = yi)
      (eA : π₁ᵉᵗ(x) ≃ₜ* threeStepCoverPreimage πS H)
      (eB : π₁ᵉᵗ(y) ≃ₜ* threeStepCoverPreimage πT
        (transportThreeStepCover πS πT e H)),
      (∀ g, (eA g : π₁ᵉᵗ(xi)) = pointedFundamentalGroupHom A.hom x xi hx g) ∧
      (∀ g, (eB g : π₁ᵉᵗ(yi)) = pointedFundamentalGroupHom B.hom y yi hy g) ∧
      ∃ q : ArithmeticQuotient sigma
          (pointedCoverArithmeticProjection xi πS A x hx).toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma
          (pointedCoverArithmeticProjection yi πT B y hy).toMonoidHom.ker,
        (∀ (z : π₁ᵉᵗ(x)) (w : π₁ᵉᵗ(y)),
          arithmeticThreeStepMk πT.toMonoidHom.ker (eB w).val =
            e (arithmeticThreeStepMk πS.toMonoidHom.ker (eA z).val) →
          q (arithmeticMk sigma (pointedCoverArithmeticProjection xi πS A x hx).toMonoidHom.ker z) =
            arithmeticMk sigma (pointedCoverArithmeticProjection yi πT B y hy).toMonoidHom.ker w) ∧
        ∀ z, arithmeticProjection sigma (pointedCoverArithmeticProjection yi πT B y hy)
          (q z) = arithmeticProjection sigma (pointedCoverArithmeticProjection xi πS A x hx) z := by
  let H₂ := transportThreeStepCover πS πT e H
  have hf₂ := transportThreeStepCover_first πS πT e he H hfirst
  obtain ⟨A, hA, x, hx, eA, heA, qA, hqA, hqAπ⟩ :=
    exists_connectedCover_threeStepMixedEquiv xi πS H hfirst sigma
  obtain ⟨B, hB, y, hy, eB, heB, qB, hqB, hqBπ⟩ :=
    exists_connectedCover_threeStepMixedEquiv yi πT H₂ hf₂ sigma
  let πA := pointedCoverArithmeticProjection xi πS A x hx
  let πB := pointedCoverArithmeticProjection yi πT B y hy
  let πH := threeStepCoverQuotientProjection πS H
  let πH₂ := threeStepCoverQuotientProjection πT H₂
  let c := arithmeticCongr sigma πH.toMonoidHom.ker πH₂.toMonoidHom.ker
    (threeStepCoverQuotientEquiv πS πT e H) (threeStepCoverQuotientKernel_map πS πT e he H)
  have hc (z : ArithmeticQuotient sigma πH.toMonoidHom.ker) :
      arithmeticProjection sigma πH₂ (c z) = arithmeticProjection sigma πH z :=
    arithmeticCongr_over_base sigma πH πH₂ (threeStepCoverQuotientEquiv πS πT e H)
      (threeStepCoverQuotientKernel_map πS πT e he H)
      (threeStepCoverQuotientEquiv_over_base πS πT e he H) z
  refine ⟨A, B, hA, hB, x, y, hx, hy, eA, eB, heA, heB,
    qA.trans (c.trans qB.symm), ?_, ?_⟩
  · intro z w hzw
    apply qB.injective
    change qB (qB.symm (c (qA (arithmeticMk sigma πA.toMonoidHom.ker z)))) =
      qB (arithmeticMk sigma πB.toMonoidHom.ker w)
    rw [qB.apply_symm_apply, hqA, hqB]
    change c (arithmeticMk sigma πH.toMonoidHom.ker (threeStepCoverMap πS H (eA z))) = _
    rw [arithmeticCongr_apply_mk]
    apply congrArg (arithmeticMk sigma πH₂.toMonoidHom.ker)
    apply Subtype.ext
    exact hzw.symm
  intro z
  change arithmeticProjection sigma πB (qB.symm (c (qA z))) = arithmeticProjection sigma πA z
  calc
    arithmeticProjection sigma πB (qB.symm (c (qA z))) =
        arithmeticProjection sigma πH₂ (c (qA z)) :=
      (hqBπ (qB.symm (c (qA z)))).symm.trans
        (congrArg (arithmeticProjection sigma πH₂) (qB.apply_symm_apply (c (qA z))))
    _ = arithmeticProjection sigma πH (qA z) := hc (qA z)
    _ = arithmeticProjection sigma πA z := hqAπ z

/-- A marked geometric three-step isomorphism constructs corresponding actual
finite étale covering schemes whose mixed fundamental groups are isomorphic
over the same arithmetic base. No lift to the original full groups is needed. -/
theorem exists_connectedCovers_mixedEquiv_of_threeStep
    {T : Scheme.{u}} [ConnectedSpace T]
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (xi : Spec (.of Ω) ⟶ S) (yi : Spec (.of Ω') ⟶ T)
    (πS : π₁ᵉᵗ(xi) →ₜ* Γ) (πT : π₁ᵉᵗ(yi) →ₜ* Γ)
    (e : ArithmeticThreeStepQuotient πS.toMonoidHom.ker ≃ₜ*
      ArithmeticThreeStepQuotient πT.toMonoidHom.ker)
    (he : ∀ g, arithmeticThreeStepProjection πT (e g) = arithmeticThreeStepProjection πS g)
    (H : OpenSubgroup (ArithmeticThreeStepQuotient πS.toMonoidHom.ker))
    (hfirst : arithmeticFirstKernel (arithmeticThreeStepProjection πS).toMonoidHom.ker ≤
      H.toSubgroup) (sigma : Set ℕ) :
    ∃ (A : FiniteEtale S) (B : FiniteEtale T)
      (_ : ConnectedSpace A.left) (_ : ConnectedSpace B.left)
      (x : Spec (.of Ω) ⟶ A.left) (y : Spec (.of Ω') ⟶ B.left)
      (hx : x ≫ A.hom = xi) (hy : y ≫ B.hom = yi)
      (eA : π₁ᵉᵗ(x) ≃ₜ* threeStepCoverPreimage πS H)
      (eB : π₁ᵉᵗ(y) ≃ₜ* threeStepCoverPreimage πT
        (transportThreeStepCover πS πT e H)),
      (∀ g, (eA g : π₁ᵉᵗ(xi)) = pointedFundamentalGroupHom A.hom x xi hx g) ∧
      (∀ g, (eB g : π₁ᵉᵗ(yi)) = pointedFundamentalGroupHom B.hom y yi hy g) ∧
      ∃ q : ArithmeticQuotient sigma
          (pointedCoverArithmeticProjection xi πS A x hx).toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma
          (pointedCoverArithmeticProjection yi πT B y hy).toMonoidHom.ker,
        ∀ z, arithmeticProjection sigma (pointedCoverArithmeticProjection yi πT B y hy)
          (q z) = arithmeticProjection sigma (pointedCoverArithmeticProjection xi πS A x hx) z := by
  obtain ⟨A, B, hA, hB, x, y, hx, hy, eA, eB, heA, heB, q, _, hq⟩ :=
    exists_connectedCovers_mixedEquiv_with_representatives_of_threeStep
      xi yi πS πT e he H hfirst sigma
  exact ⟨A, B, hA, hB, x, y, hx, hy, eA, eB, heA, heB, q, hq⟩

omit [T2Space Γ] in
/-- The same three-step input transports the actual deck groups of
pointed Galois covers. Every source deck transformation has a target deck
transformation represented by matching original three-step monodromy. -/
theorem exists_threeStepCover_deckEquiv
    {T : Scheme.{u}} [ConnectedSpace T]
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (xi : Spec (.of Ω) ⟶ S) (yi : Spec (.of Ω') ⟶ T)
    (πS : π₁ᵉᵗ(xi) →ₜ* Γ) (πT : π₁ᵉᵗ(yi) →ₜ* Γ)
    (e : ArithmeticThreeStepQuotient πS.toMonoidHom.ker ≃ₜ*
      ArithmeticThreeStepQuotient πT.toMonoidHom.ker)
    (H : OpenSubgroup (ArithmeticThreeStepQuotient πS.toMonoidHom.ker))
    [H.toSubgroup.Normal]
    (A : FiniteEtale S) (hA : CategoryTheory.PreGaloisCategory.IsGalois A)
    (a : (fiber xi).obj A)
    (B : FiniteEtale T) (hB : CategoryTheory.PreGaloisCategory.IsGalois B)
    (b : (fiber yi).obj B)
    (ha : MulAction.stabilizer π₁ᵉᵗ(xi) a = (threeStepCoverPreimage πS H).toSubgroup)
    (hb : MulAction.stabilizer π₁ᵉᵗ(yi) b =
      (threeStepCoverPreimage πT (transportThreeStepCover πS πT e H)).toSubgroup) :
    ∃ θ : Aut A ≃* Aut B, ∀ σ : Aut A,
      ∃ (g : π₁ᵉᵗ(xi)) (h : π₁ᵉᵗ(yi)),
        (fiber xi).map σ.asIso.hom a = g • a ∧
        (fiber yi).map (θ σ).asIso.hom b = h • b ∧
        arithmeticThreeStepMk πT.toMonoidHom.ker h =
          e (arithmeticThreeStepMk πS.toMonoidHom.ker g) := by
  let qS := (arithmeticThreeStepMk πS.toMonoidHom.ker).toMonoidHom
  let qT := e.symm.toMulEquiv.toMonoidHom.comp
    (arithmeticThreeStepMk πT.toMonoidHom.ker).toMonoidHom
  have hqS : Function.Surjective qS :=
    QuotientGroup.mk'_surjective (arithmeticThirdDerived πS.toMonoidHom.ker)
  have hqT : Function.Surjective qT :=
    e.symm.surjective.comp
      (QuotientGroup.mk'_surjective (arithmeticThirdDerived πT.toMonoidHom.ker))
  have hb' : MulAction.stabilizer π₁ᵉᵗ(yi) b = H.toSubgroup.comap qT := by
    rw [hb]
    rfl
  obtain ⟨θ, hθ⟩ := exists_deckEquiv_of_common_quotient xi yi A hA a B hB b
    H.toSubgroup qS qT hqS hqT ha hb'
  refine ⟨θ, ?_⟩
  intro σ
  obtain ⟨g, h, hg, hh, hgh⟩ := hθ σ
  refine ⟨g, h, hg, hh, ?_⟩
  have hlabels := congrArg e hgh
  change e (arithmeticThreeStepMk πS.toMonoidHom.ker g) =
    e (e.symm (arithmeticThreeStepMk πT.toMonoidHom.ker h)) at hlabels
  rw [e.apply_symm_apply] at hlabels
  exact hlabels.symm

/-- For a normal three-step subgroup, the constructed covering schemes
are Galois. Their actual mixed groups and actual deck groups come from the
same original marked input and the same lifted geometric points. -/
theorem exists_galoisCovers_mixedEquiv_deckEquiv_of_threeStep
    {T : Scheme.{u}} [ConnectedSpace T]
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (xi : Spec (.of Ω) ⟶ S) (yi : Spec (.of Ω') ⟶ T)
    (πS : π₁ᵉᵗ(xi) →ₜ* Γ) (πT : π₁ᵉᵗ(yi) →ₜ* Γ)
    (e : ArithmeticThreeStepQuotient πS.toMonoidHom.ker ≃ₜ*
      ArithmeticThreeStepQuotient πT.toMonoidHom.ker)
    (he : ∀ g, arithmeticThreeStepProjection πT (e g) = arithmeticThreeStepProjection πS g)
    (H : OpenSubgroup (ArithmeticThreeStepQuotient πS.toMonoidHom.ker))
    [H.toSubgroup.Normal]
    (hfirst : arithmeticFirstKernel (arithmeticThreeStepProjection πS).toMonoidHom.ker ≤
      H.toSubgroup) (sigma : Set ℕ) :
    ∃ (A : FiniteEtale S) (B : FiniteEtale T)
      (_ : CategoryTheory.PreGaloisCategory.IsGalois A)
      (_ : CategoryTheory.PreGaloisCategory.IsGalois B)
      (x : Spec (.of Ω) ⟶ A.left) (y : Spec (.of Ω') ⟶ B.left)
      (hx : x ≫ A.hom = xi) (hy : y ≫ B.hom = yi)
      (eA : π₁ᵉᵗ(x) ≃ₜ* threeStepCoverPreimage πS H)
      (eB : π₁ᵉᵗ(y) ≃ₜ* threeStepCoverPreimage πT
        (transportThreeStepCover πS πT e H)),
      (∀ g, (eA g : π₁ᵉᵗ(xi)) = pointedFundamentalGroupHom A.hom x xi hx g) ∧
      (∀ g, (eB g : π₁ᵉᵗ(yi)) = pointedFundamentalGroupHom B.hom y yi hy g) ∧
      (∃ q : ArithmeticQuotient sigma
          (pointedCoverArithmeticProjection xi πS A x hx).toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma
          (pointedCoverArithmeticProjection yi πT B y hy).toMonoidHom.ker,
        (∀ (z : π₁ᵉᵗ(x)) (w : π₁ᵉᵗ(y)),
          arithmeticThreeStepMk πT.toMonoidHom.ker (eB w).val =
            e (arithmeticThreeStepMk πS.toMonoidHom.ker (eA z).val) →
          q (arithmeticMk sigma (pointedCoverArithmeticProjection xi πS A x hx).toMonoidHom.ker z) =
            arithmeticMk sigma (pointedCoverArithmeticProjection yi πT B y hy).toMonoidHom.ker w) ∧
        ∀ z, arithmeticProjection sigma (pointedCoverArithmeticProjection yi πT B y hy)
          (q z) = arithmeticProjection sigma (pointedCoverArithmeticProjection xi πS A x hx) z) ∧
      ∃ θ : Aut A ≃* Aut B, ∀ σ : Aut A,
        ∃ (g : π₁ᵉᵗ(xi)) (h : π₁ᵉᵗ(yi)),
          (fiber xi).map σ.asIso.hom ((fiberObjEquivHom xi A).symm (Over.homMk x hx)) =
            g • ((fiberObjEquivHom xi A).symm (Over.homMk x hx)) ∧
          (fiber yi).map (θ σ).asIso.hom ((fiberObjEquivHom yi B).symm (Over.homMk y hy)) =
            h • ((fiberObjEquivHom yi B).symm (Over.homMk y hy)) ∧
          arithmeticThreeStepMk πT.toMonoidHom.ker h =
            e (arithmeticThreeStepMk πS.toMonoidHom.ker g) := by
  obtain ⟨A, B, hA, hB, x, y, hx, hy, eA, eB, heA, heB, q, hqrep, hq⟩ :=
    exists_connectedCovers_mixedEquiv_with_representatives_of_threeStep
      xi yi πS πT e he H hfirst sigma
  let : ConnectedSpace A.left := hA
  let : ConnectedSpace B.left := hB
  let : CategoryTheory.PreGaloisCategory.IsConnected A :=
    isConnected_of_connectedSpace_left A
  let : CategoryTheory.PreGaloisCategory.IsConnected B :=
    isConnected_of_connectedSpace_left B
  let a := (fiberObjEquivHom xi A).symm (Over.homMk x hx)
  let b := (fiberObjEquivHom yi B).symm (Over.homMk y hy)
  have ha : MulAction.stabilizer π₁ᵉᵗ(xi) a = (threeStepCoverPreimage πS H).toSubgroup :=
    liftedFiberPoint_stabilizer_eq_of_groupEquiv xi A x hx
      (threeStepCoverPreimage πS H).toSubgroup eA
      (fun g => (heA g).trans (pointedFundamentalGroupHom_apply A.hom x xi hx g))
  have hb : MulAction.stabilizer π₁ᵉᵗ(yi) b =
      (threeStepCoverPreimage πT (transportThreeStepCover πS πT e H)).toSubgroup :=
    liftedFiberPoint_stabilizer_eq_of_groupEquiv yi B y hy
      (threeStepCoverPreimage πT (transportThreeStepCover πS πT e H)).toSubgroup eB
      (fun g => (heB g).trans (pointedFundamentalGroupHom_apply B.hom y yi hy g))
  have hnormalA : (MulAction.stabilizer π₁ᵉᵗ(xi) a).Normal := by
    rw [ha]
    infer_instance
  have hnormalB : (MulAction.stabilizer π₁ᵉᵗ(yi) b).Normal := by
    rw [hb]
    infer_instance
  have hGA := isGalois_of_stabilizer_normal (fiber xi) A a hnormalA
  have hGB := isGalois_of_stabilizer_normal (fiber yi) B b hnormalB
  obtain ⟨θ, hθ⟩ := exists_threeStepCover_deckEquiv xi yi πS πT e H
    A hGA a B hGB b ha hb
  exact ⟨A, B, hGA, hGB, x, y, hx, hy, eA, eB, heA, heB, ⟨q, hqrep, hq⟩, θ, hθ⟩

end AlgebraicGeometry.FiniteEtale
