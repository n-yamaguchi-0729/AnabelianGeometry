/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.CoverCuspDeckQuotient
public import Nyll.AnabelianGeometry.CuspidalInertia.CoverCuspDeckAction
public import Nyll.AnabelianGeometry.CuspidalInertia.CuspCoverOrbitNaturality

/-! # The action of a native geometric deck group on the covering cusps -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicCurve
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups
open EtaleFundamentalGroups.Inertia
open IsDedekindDomain
open scoped Pointwise

namespace AnabelianGeometry.CuspidalInertia

/-- An arithmetic isomorphism over the coefficient group identifies the
geometric subgroups of the two matched arithmetic covers. -/
theorem cover_geometricSubgroup_map
    {E F Γ : Type*} [Group E] [Group F] [Group Γ] (q : E →* Γ) (r : F →* Γ)
    (φ : E ≃* F) (ψ : q.ker ≃* r.ker) (hψ : ∀ a : q.ker, (ψ a : F) = φ a)
    (H : Subgroup E) (K : Subgroup F) (hHK : H.map φ.toMonoidHom = K) :
    (H.subgroupOf q.ker).map ψ.toMonoidHom = K.subgroupOf r.ker := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (ψ y : F) ∈ K
    exact hHK.le ⟨y, hy, (hψ y).symm⟩
  · intro hx
    obtain ⟨y, rfl⟩ := ψ.surjective x
    have hx' : φ y ∈ K := (hψ y) ▸ hx
    obtain ⟨z, hz, hz'⟩ := hHK.ge hx'
    have hmem : (y : E) ∈ H := φ.injective hz' ▸ hz
    exact ⟨y, hmem, rfl⟩

/-- A literal finite Galois covering field acts on the normalized cusp
places by the geometric lift action through its native deck quotient. -/
theorem exists_coverCusp_nativeDeck_action
    {κ : Type} [Field κ] {Y : Scheme}
    [IsIntegral Y] [IsNormalIntegral Y] [IsLocallyNoetherian Y]
    [Algebra κ Y.functionField]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] [Algebra Y.functionField Ω]
    [IsSepClosure Y.functionField Ω]
    (W : FiniteEtale Y) (hW : IsGalois W)
    (w : (fiber (Y.genericExtensionMorphism Ω)).obj W)
    {G T : Type*} [Group G] [MulAction G T] (H : Subgroup G)
    (m : π₁ᵉᵗ(Y.genericExtensionMorphism Ω) →* G) (hm : Function.Surjective m)
    (hH : MulAction.stabilizer π₁ᵉᵗ(Y.genericExtensionMorphism Ω) w = H.comap m) :
    let : IsGalois W := hW
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let F := Y.functionField
    let L := W.left.functionField
    let : Algebra F L := finiteEtaleFunctionFieldAlgebra W
    let : _root_.IsGalois F L := isGalois_functionField_of_isGalois_finiteEtale W hW
    let : Algebra κ L := ((algebraMap F L).comp (algebraMap κ F)).toAlgebra
    let : IsScalarTower κ F L := IsScalarTower.of_algebraMap_eq' rfl
    let j := finiteEtaleFiberPointFunctionFieldAlgHom W w
    let : Algebra L Ω := j.toRingHom.toAlgebra
    let : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq'
      (RingHom.ext fun a => (j.commutes a).symm)
    let ρ := m.comp (absoluteGenericGaloisToFundamentalGroup Y Ω)
    ∀ B : MulAction.orbitRel.Quotient H T → Place κ L,
      (∀ (σ : Gal(Ω/F)) (h : ρ σ ∈ Subgroup.normalizer (H : Set G)) x,
        B (cuspOrbitTranslate H (ρ σ) h x) =
          AlgEquiv.restrictNormalHom (F := F) (K₁ := Ω) L σ • B x) →
      ∃ q : G →* Gal(L/F), Function.Surjective q ∧ q.ker = H ∧
        q.comp m = finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom
          (Y.genericExtensionMorphism Ω) W hW w ∧
        ∀ (a : G) (h : a ∈ Subgroup.normalizer (H : Set G)) x,
          B (cuspOrbitTranslate H a h x) = q a • B x := by
  intro con hInt F L fFL gFL fκL hκFL j fLO hFLO ρ B hB
  obtain ⟨q, hq, hk, hcomp⟩ := exists_coverCuspDeckQuotient
    (Y.genericExtensionMorphism Ω) W hW w m hm H hH
  refine ⟨q, hq, hk, hcomp, ?_⟩
  intro a ha x
  obtain ⟨σ, rfl⟩ := (hm.comp (absoluteGenericGaloisToFundamentalGroup_surjective Y Ω)) a
  have he := coverCuspDeckQuotient_absolute W hW w m q hcomp σ
  exact (hB σ ha x).trans (congrArg (fun g : Gal(L/F) => g • B x) he.symm)

/-- The native deck action restricts to the actual covering cusp set.
On a marked representative it is the original action of its geometric lift. -/
theorem exists_nativeCoverDeck_boundaryAction
    {G D T B P : Type*} [Group G] [Group D] [MulAction G T] [MulAction D P]
    (q : G →* D) (hq : Function.Surjective q)
    (b : T → B) (hb : Function.Surjective b) (v : B → P) (hv : Function.Injective v)
    (h : ∀ (a : G) (t : T), v (b (a • t)) = q a • v (b t)) :
    ∃ act : MulAction D B,
      let : MulAction D B := act
      (∀ (a : D) (x : B), v (a • x) = a • v x) ∧
      ∀ (a : G) (t : T), q a • b t = b (a • t) := by
  have hex (a : D) (x : B) : ∃ y : B, v y = a • v x := by
    obtain ⟨g, rfl⟩ := hq a
    obtain ⟨t, rfl⟩ := hb x
    exact ⟨b (g • t), h g t⟩
  choose f hf using hex
  let act : MulAction D B :=
    { smul := f
      one_smul := fun x => hv ((hf 1 x).trans (one_smul D (v x)))
      mul_smul := fun a b x => hv (by
        calc
          v (f (a * b) x) = (a * b) • v x := hf (a * b) x
          _ = a • (b • v x) := mul_smul _ _ _
          _ = a • v (f b x) := congrArg (a • ·) (hf b x).symm
          _ = v (f a (f b x)) := (hf a (f b x)).symm) }
  exact ⟨act, hf, fun a t => hv ((hf (q a) (b t)).trans (h a t).symm)⟩

attribute [local instance] Place.instIsDedekindDomainIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  normalizationInertiaImageAction

/-- The normalization chart itself is equivariant for the native deck
action. The restriction formula identifies the quotient with deck
transformations on the specified embedding of the covering field. -/
theorem exists_nativeCoverDeck_normalizationAction
    {κ F L Ω : Type} [Field κ] [IsAlgClosed κ] [Field F] [Field L] [Field Ω]
    [Algebra κ F] [Algebra κ L] [Algebra F L] [IsScalarTower κ F L]
    [IsCurveOver κ F] [FiniteDimensional F L] [IsGalois F L]
    [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω] [IsSepClosure F Ω]
    {G S T B : Type*} [Group G] [MulAction G T] (H : Subgroup G)
    (ρ : Gal(Ω/F) →* G) (hρ : Function.Surjective ρ)
    (q : G →* Gal(L/F)) (hq : Function.Surjective q) (hk : q.ker = H)
    (hres : ∀ σ, q (ρ σ) = AlgEquiv.restrictNormalHom (F := F) (K₁ := Ω) L σ)
    (t : S → T) (ht : ∀ x : T, ∃ (s : S) (σ : Gal(Ω/F)), x = ρ σ • t s)
    (v : S → Place κ F) [∀ s, Algebra (v s).toValuationSubring Ω]
    [∀ s, IsScalarTower (v s).toValuationSubring F Ω]
    [∀ s, IsScalarTower (v s).toValuationSubring L Ω]
    (Q : ∀ s, Ideal (integralClosure (v s).toValuationSubring Ω))
    (c : MulAction.orbitRel.Quotient H T ≃ B) (f : B → Place κ L)
    (hf : Function.Injective f)
    (hc : ∀ (s : S) (σ : Gal(Ω/F)), ∃ P : HeightOneSpectrum (Place.integralClosureAt L (v s)),
      f (c (Quotient.mk (MulAction.orbitRel H T) (ρ σ • t s))) = Place.placeOfPrime P ∧
      P.asIdeal = absoluteNormalizationPrimeContraction
        (A := (v s).toValuationSubring) (L := L) (Omega := Ω) (σ • Q s)) :
    let b := fun x : T => c (Quotient.mk (MulAction.orbitRel H T) x)
    ∃ act : MulAction Gal(L/F) B,
      let : MulAction Gal(L/F) B := act
      (∀ (a : Gal(L/F)) (x : B), f (a • x) = a • f x) ∧
      ∀ (a : G) (x : T), q a • b x = b (a • x) := by
  intro b
  have hb : Function.Surjective b := c.surjective.comp Quotient.mk_surjective
  refine exists_nativeCoverDeck_boundaryAction q hq b hb f hf (fun a x => ?_)
  obtain ⟨σ, rfl⟩ := hρ a
  have hn : ρ σ ∈ Subgroup.normalizer (H : Set G) := by
    rw [← hk, Subgroup.normalizer_eq_top]
    trivial
  have he := coverCuspOrbit_place_deck_action H ρ t ht v Q (f ∘ c) hc σ hn
    (Quotient.mk (MulAction.orbitRel H T) x)
  exact he.trans (congrArg (fun g : Gal(L/F) => g • f (b x)) (hres σ).symm)

/-- The covering cusp comparison on arithmetic lift representatives
also intertwines the native geometric deck quotients. -/
theorem existsUnique_coverCuspBoundary_nativeDeckEquiv
    {E F Γ T U B C D D' : Type*} [Group E] [Group F] [Group Γ]
    [Group D] [Group D'] [MulAction E T] [MulAction F U] [MulAction D B] [MulAction D' C]
    (q : E →* Γ) (r : F →* Γ) (φ : E ≃* F)
    (ψ : q.ker ≃* r.ker) (hψ : ∀ a : q.ker, (ψ a : F) = φ a)
    (e : T ≃ U) (he : ∀ (a : E) (x : T), e (a • x) = φ a • e x)
    (H : Subgroup E) (K : Subgroup F) (hHK : H.map φ.toMonoidHom = K)
    (d : q.ker →* D) (d' : r.ker →* D') (hd : Function.Surjective d) (hd' : Function.Surjective d')
    (hk : d.ker = H.subgroupOf q.ker) (hk' : d'.ker = K.subgroupOf r.ker) :
    let : MulAction H T := MulAction.compHom T H.subtype
    let : MulAction K U := MulAction.compHom U K.subtype
    let b := q.comp H.subtype
    let c := r.comp K.subtype
    ∀ (u : MulAction.orbitRel.Quotient b.ker T ≃ B)
      (u' : MulAction.orbitRel.Quotient c.ker U ≃ C) (τ : B ≃ C),
    let p := fun x : T => u (Quotient.mk (MulAction.orbitRel b.ker T) x)
    let p' := fun x : U => u' (Quotient.mk (MulAction.orbitRel c.ker U) x)
    (∀ x : T, τ (p x) = p' (e x)) →
    (∀ (a : q.ker) (x : T), d a • p x = p ((a : E) • x)) →
    (∀ (a : r.ker) (x : U), d' a • p' x = p' ((a : F) • x)) →
    ∃! δ : D ≃* D', (∀ a, δ (d a) = d' (ψ a)) ∧
      ∀ (g : D) (x : B), τ (g • x) = δ g • τ x := by
  intro actH actK b c u u' τ p p' hτ hp hp'
  let : MulAction q.ker T := MulAction.compHom T q.ker.subtype
  let : MulAction r.ker U := MulAction.compHom U r.ker.subtype
  have hm : d.ker.map ψ.toMonoidHom = d'.ker := by
    rw [hk, hk']
    exact cover_geometricSubgroup_map q r φ ψ hψ H K hHK
  obtain ⟨δ, hδ, hu⟩ := existsUnique_coverCuspDeckEquiv ψ d d' hd hd' hm
  have he' (a : q.ker) (x : T) : e (a • x) = ψ a • e x :=
    (he a x).trans (congrArg (fun f : F => f • e x) (hψ a).symm)
  have hs : Function.Surjective p := u.surjective.comp Quotient.mk_surjective
  exact ⟨δ, ⟨hδ, cuspCoverBoundaryEquiv_deck ψ e he' d d' hd δ hδ p hs p' τ hτ hp hp'⟩,
    fun δ' h => hu δ' h.1⟩

end AnabelianGeometry.CuspidalInertia
