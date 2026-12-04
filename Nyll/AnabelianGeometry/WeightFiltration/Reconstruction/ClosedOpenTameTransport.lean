/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Pi1.Tame.SuppliedGenericFieldWildKernel
public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryCompactificationSquare
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.LiteralFieldWildImage
public import Nyll.ProCGroups.Abelian.FiniteQuotientDescent

/-! # The closed tame kernel in two open charts of the same compactification -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory SchemeTheory NeronModelInfra
open EtaleFundamentalGroups.Inertia

universe u

namespace EtaleFundamentalGroups.Tame

attribute [local instance] normalizationCommAlgGaloisAction

variable {k Ω : Type u} [Field k] [Field Ω] [IsSepClosed Ω]
  {C U V : Scheme.{u}} [IsIntegral C] [IsIntegral U] [IsIntegral V]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (i : U ⟶ C) (j : V ⟶ C) [IsOpenImmersion i] [IsOpenImmersion j]
  [Algebra C.functionField Ω] [IsSepClosure C.functionField Ω]

local notation "F" => C.functionField

/-- For two charts into the same compactification, the same normalization
primes supply the wild images on both geometric points. -/
private theorem normalizationWildImageAt_map_openIso
    (I : U ≅ V) (p : Spec F ⟶ U) (q : Spec F ⟶ V)
    [IsDominant p] [IsPreimmersion p] [IsDominant q] [IsPreimmersion q]
    (hp : p ≫ i = C.fromSpecStalk (genericPoint C))
    (hq : q ≫ j = C.fromSpecStalk (genericPoint C)) (hI : p ≫ I.hom = q)
    (x : C) (hx : IsClosed ({x} : Set C)) :
    let hpoint : (ξ F Ω ≫ p) ≫ I.hom = ξ F Ω ≫ q := by rw [Category.assoc, hI]
    let a := pointedFundamentalGroupHom I.hom (ξ F Ω ≫ p) (ξ F Ω ≫ q) hpoint
    (normalizationWildImageAt k F Ω c i p x hx).map a.toMonoidHom =
      normalizationWildImageAt k F Ω c j q x hx := by
  intro hpoint a
  have hcomp : a.comp (fieldSourceAbsoluteGaloisHom F Ω p) =
      fieldSourceAbsoluteGaloisHom F Ω q := by
    have hF : a.comp (fundamentalGroupHom p (ξ F Ω)) =
        fundamentalGroupHom q (ξ F Ω) := by
      calc
        _ = pointedFundamentalGroupHom (p ≫ I.hom) (ξ F Ω) (ξ F Ω ≫ q)
            (congrArg (fun t : Spec F ⟶ V => ξ F Ω ≫ t) hI) :=
          pointedFundamentalGroupHom_comp p I.hom (ξ F Ω) _ _ rfl hpoint
        _ = _ := by subst q; rfl
    apply ContinuousMonoidHom.ext
    intro σ
    exact DFunLike.congr_fun hF (suppliedGaloisEquivFundamentalGroup F Ω σ)
  let A := C.presheaf.stalk x
  let : IsDiscreteValuationRing A :=
    SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x hx
  let : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
  let : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
  rw [normalizationWildImageAt_eq_iSup_literalField k Ω c i p hp x hx,
    normalizationWildImageAt_eq_iSup_literalField k Ω c j q hq x hx,
    Subgroup.map_iSup]
  apply iSup_congr
  intro Q
  let : Q.asIdeal.IsMaximal := Q.isMaximal
  let t := (actualNormalizationInertiaInclusion A F Ω Q.asIdeal).hom'
  let N := actualNormalizationWildSubgroup A F Ω Q.asIdeal
  change (N.map ((fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom.comp t)).map
    a.toMonoidHom = N.map ((fieldSourceAbsoluteGaloisHom F Ω q).toMonoidHom.comp t)
  rw [Subgroup.map_map]
  apply congrArg (fun b => N.map b)
  apply MonoidHom.ext
  intro w
  exact DFunLike.congr_fun hcomp (t w)

/-- The two compactification charts induce the same closed wild kernel
under their actual open isomorphism and aligned generic base points. -/
theorem boundaryWildKernel_map_openIso_of_sameCompactification
    (I : U ≅ V) (hIj : I.hom ≫ j = i)
    (p : Spec F ⟶ U) (q : Spec F ⟶ V)
    [IsDominant p] [IsPreimmersion p] [IsDominant q] [IsPreimmersion q]
    (hp : p ≫ i = C.fromSpecStalk (genericPoint C))
    (hq : q ≫ j = C.fromSpecStalk (genericPoint C)) (hI : p ≫ I.hom = q) :
    let hpoint : (ξ F Ω ≫ p) ≫ I.hom = ξ F Ω ≫ q := by rw [Category.assoc, hI]
    let a := pointedFundamentalGroupHom I.hom (ξ F Ω ≫ p) (ξ F Ω ≫ q) hpoint
    (boundaryWildKernel k F Ω c i p).map a.toMonoidHom =
      boundaryWildKernel k F Ω c j q := by
  intro hpoint a
  have hr : Set.range i = Set.range j := by
    rw [← hIj]
    change Set.range (j ∘ I.hom) = Set.range j
    have hsurj : Function.Surjective I.hom := I.hom.homeomorph.surjective
    rw [Set.range_comp, Set.range_eq_univ.mpr hsurj, Set.image_univ]
  let S := boundaryWildGenerators k F Ω c i p
  let T := boundaryWildGenerators k F Ω c j q
  have hS : a '' S = T := by
    ext z
    constructor
    · rintro ⟨v, ⟨x, hx, hb, hv⟩, rfl⟩
      have hW := normalizationWildImageAt_map_openIso (Ω := Ω) c i j I p q hp hq hI x hx
      exact ⟨x, hx, hr ▸ hb, hW ▸ ⟨v, hv, rfl⟩⟩
    · rintro ⟨x, hx, hb, hz⟩
      have hW := normalizationWildImageAt_map_openIso (Ω := Ω) c i j I p q hp hq hI x hx
      obtain ⟨v, hv, rfl⟩ := hW.symm ▸ hz
      exact ⟨v, ⟨x, hx, hr.symm ▸ hb, hv⟩, rfl⟩
  have ha : Function.Surjective a := by
    intro v
    obtain ⟨u, hu⟩ := (pointedFundamentalGroupEquivOfIso I _ _ hpoint).surjective v
    exact ⟨u, (pointedFundamentalGroupEquivOfIso_apply I _ _ hpoint u).symm.trans hu⟩
  have hN := Subgroup.map_normalClosure S a.toMonoidHom ha
  apply SetLike.coe_injective
  change a '' closure (Subgroup.normalClosure S : Set (π₁ᵉᵗ(ξ F Ω ≫ p))) =
    closure (Subgroup.normalClosure T : Set (π₁ᵉᵗ(ξ F Ω ≫ q)))
  have hc := a.continuous.isClosedMap.closure_image_eq_of_continuous a.continuous
    (Subgroup.normalClosure S : Set (π₁ᵉᵗ(ξ F Ω ≫ p)))
  have hmap : a '' (Subgroup.normalClosure S : Set (π₁ᵉᵗ(ξ F Ω ≫ p))) =
      (Subgroup.normalClosure T : Set (π₁ᵉᵗ(ξ F Ω ≫ q))) :=
    congrArg (fun B : Subgroup (π₁ᵉᵗ(ξ F Ω ≫ q)) =>
      (B : Set (π₁ᵉᵗ(ξ F Ω ≫ q))))
      (hN.trans (congrArg Subgroup.normalClosure hS))
  exact hc.symm.trans (congrArg closure hmap)

end EtaleFundamentalGroups.Tame

open ProCGroups ProCGroups.Abelian

namespace EtaleFundamentalGroups.Tame

/-- The tame comparison preserves each original pointed étale representative. -/
theorem exists_tameEquiv_openIso_of_sameCompactification
    {k Ω : Type u} [Field k] [Field Ω] [IsSepClosed Ω]
    {C U V : Scheme.{u}} [IsIntegral C] [IsIntegral U] [IsIntegral V]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (i : U ⟶ C) (j : V ⟶ C) [IsOpenImmersion i] [IsOpenImmersion j]
    [Algebra C.functionField Ω] [IsSepClosure C.functionField Ω]
    [Algebra C.functionField U.functionField] [Algebra C.functionField V.functionField]
    [Algebra U.functionField Ω] [Algebra V.functionField Ω]
    [IsScalarTower C.functionField U.functionField Ω]
    [IsScalarTower C.functionField V.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosure V.functionField Ω]
    (r : ℕ) [Fact r.Prime] [CharP k r]
    (I : U ≅ V) (hIj : I.hom ≫ j = i)
    (p : Spec C.functionField ⟶ U) (q : Spec C.functionField ⟶ V)
    [IsDominant p] [IsPreimmersion p] [IsDominant q] [IsPreimmersion q]
    (hp : p ≫ i = C.fromSpecStalk (genericPoint C))
    (hq : q ≫ j = C.fromSpecStalk (genericPoint C)) (hI : p ≫ I.hom = q)
    (hpU : Spec.map (CommRingCat.ofHom (algebraMap C.functionField U.functionField)) ≫ p =
      U.fromSpecStalk (genericPoint U))
    (hqV : Spec.map (CommRingCat.ofHom (algebraMap C.functionField V.functionField)) ≫ q =
      V.fromSpecStalk (genericPoint V))
    (hpSurj : Function.Surjective (algebraMap C.functionField U.functionField))
    (hqSurj : Function.Surjective (algebraMap C.functionField V.functionField)) :
    let x := ξ C.functionField Ω ≫ p
    let y := ξ C.functionField Ω ≫ q
    let h : x ≫ I.hom = y := by dsimp only [x, y]; rw [Category.assoc, hI]
    ∃ e : π₁ᵗ(c, i, x) ≃ₜ* π₁ᵗ(c, j, y),
      ∀ z, e (tameProjection c i x z) =
        tameProjection c j y (pointedFundamentalGroupHom I.hom x y h z) := by
  intro x y h
  let a := pointedFundamentalGroupHom I.hom x y h
  let s := tameProjection c i x
  let t := tameProjection c j y
  have ha : Function.Bijective a := by
    let E := pointedFundamentalGroupEquivOfIso I x y h
    have hEq : (E : π₁ᵉᵗ(x) → π₁ᵉᵗ(y)) = a :=
      funext (pointedFundamentalGroupEquivOfIso_apply I x y h)
    exact hEq ▸ E.bijective
  have hs : Function.Surjective s := tameProjection_surjective c i x
  have ht : Function.Surjective t := tameProjection_surjective c j y
  have hw := boundaryWildKernel_map_openIso_of_sameCompactification (Ω := Ω)
    c i j I hIj p q hp hq hI
  have hsk := tameProjection_ker_of_supplied_generic_field (Ω := Ω) c i r p hpU hpSurj
  have htk := tameProjection_ker_of_supplied_generic_field (Ω := Ω) c j r q hqV hqSurj
  have hm : s.ker.map a.toMonoidHom = t.ker := by
    change (tameProjection c i (ξ C.functionField Ω ≫ p)).ker.map a.toMonoidHom =
      (tameProjection c j (ξ C.functionField Ω ≫ q)).ker
    rw [hsk, htk]
    exact hw
  have hk : s.ker = (t.comp a).ker := by
    change s.ker = (t.toMonoidHom.comp a.toMonoidHom).ker
    rw [← MonoidHom.comap_ker, ← hm, Subgroup.comap_map_eq_self_of_injective ha.injective]
  obtain ⟨e, he, _⟩ := existsUnique_continuous_factor_of_ker_le s hs (t.comp a) hk.le
  have hE (z : π₁ᵉᵗ(x)) : e (s z) = t (a z) := DFunLike.congr_fun he z
  have hb : Function.Bijective e := by
    constructor
    · apply (MonoidHom.ker_eq_bot_iff (f := e.toMonoidHom)).mp
      apply eq_bot_iff.mpr
      rintro v hv
      obtain ⟨z, rfl⟩ := hs v
      have hz : z ∈ (t.comp a).ker := (hE z).symm.trans hv
      exact Subgroup.mem_bot.mpr (show z ∈ s.ker from hk.symm ▸ hz)
    · intro v
      obtain ⟨z, rfl⟩ := (ht.comp ha.surjective) v
      exact ⟨s z, hE z⟩
  let E := ContinuousMulEquiv.ofBijectiveCompactToT2 e.toMonoidHom e.continuous hb
  exact ⟨E, fun z =>
    (ContinuousMulEquiv.ofBijectiveCompactToT2_apply e.toMonoidHom e.continuous hb (s z)).trans
      (hE z)⟩

end EtaleFundamentalGroups.Tame
