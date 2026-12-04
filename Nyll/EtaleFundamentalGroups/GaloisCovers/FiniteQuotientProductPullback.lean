/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiniteQuotientRealization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.EquivariantFiberCoverIso

/-! # The pointed cover of a finite product quotient -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry EtaleFundamentalGroups

namespace AlgebraicGeometry.FiniteEtale

universe u v

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

private theorem exists_pointed_fibre_coordinates
    {X : Scheme.{u}} [ConnectedSpace X] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X)
    {G : Type v} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    (q : π₁ᵉᵗ(x) →ₜ* G) (hq : Function.Surjective q) :
    ∃ (V : FiniteEtale X) (_ : IsGalois V) (b : (fiber x).obj V)
      (e : (fiber x).obj V ≃ G), e b = 1 ∧
      ∀ g z, e (g • z) = q g * e z := by
  obtain ⟨V, hV, b, e, he⟩ := exists_galoisCover_quotient_mulEquiv x G q hq
  let : IsGalois V := hV
  let F := fiber x
  let k := EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom x V hV b
  let l : F.obj V ≃ G :=
    (evaluationEquivOfIsGalois F V b).symm.trans (MulOpposite.opEquiv.trans e.toEquiv)
  have hl (g : π₁ᵉᵗ(x)) : l (g • b) = q g :=
    DFunLike.congr_fun he g
  have hbase : l b = 1 := by
    have h := hl 1
    rw [one_smul, map_one] at h
    exact h
  refine ⟨V, hV, b, l, hbase, ?_⟩
  intro g z
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq (π₁ᵉᵗ(x)) b z
  rw [← mul_smul, hl, hl, map_mul]

private theorem binary_fibre_first
    {C : Type u} [Category C] [GaloisCategory C] {F : C ⥤ FintypeCat.{v}}
    [FiberFunctor F] (L R : C) (z : F.obj (L ⨯ R)) :
    (fiberBinaryProductEquiv F L R z).1 = F.map prod.fst z := by
  let e := fiberBinaryProductEquiv F L R
  have h := fiberBinaryProductEquiv_symm_fst_apply F (e z).1 (e z).2
  change F.map prod.fst (e.symm ((e z).1, (e z).2)) = (e z).1 at h
  rw [Prod.eta, e.symm_apply_apply] at h
  exact h.symm

private theorem binary_fibre_second
    {C : Type u} [Category C] [GaloisCategory C] {F : C ⥤ FintypeCat.{v}}
    [FiberFunctor F] (L R : C) (z : F.obj (L ⨯ R)) :
    (fiberBinaryProductEquiv F L R z).2 = F.map prod.snd z := by
  let e := fiberBinaryProductEquiv F L R
  have h := fiberBinaryProductEquiv_symm_snd_apply F (e z).1 (e z).2
  change F.map prod.snd (e.symm ((e z).1, (e z).2)) = (e z).2 at h
  rw [Prod.eta, e.symm_apply_apply] at h
  exact h.symm

/-- A finite quotient with two factors, one pulled back from the base,
has a pointed cover isomorphic to the product of these actual covers. -/
theorem exists_galoisCover_of_open_and_proper_quotients
    {X U : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace U]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (i : U ⟶ X) (x : Spec (.of Ω) ⟶ U)
    {A B : Type v} [Group A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [Group B] [Finite B] [TopologicalSpace B] [DiscreteTopology B]
    (q : π₁ᵉᵗ(x) →ₜ* A) (r : π₁ᵉᵗ(x ≫ i) →ₜ* B)
    (hqr : Function.Surjective (q.prod (r.comp (fundamentalGroupHom i x)))) :
    ∃ (Q : FiniteEtale U) (_ : IsGalois Q) (P : FiniteEtale X)
      (V : FiniteEtale U) (_ : IsGalois V) (w : (fiber x).obj V),
      Nat.card (Aut Q) = Nat.card A ∧
      Nonempty (V ≅ Q ⨯ (pullback i).obj P) ∧
      MulAction.stabilizer π₁ᵉᵗ(x) w = (q.prod (r.comp (fundamentalGroupHom i x))).ker := by
  let f := fundamentalGroupHom i x
  let s := q.prod (r.comp f)
  have hq : Function.Surjective q := fun a => by
    obtain ⟨g, hg⟩ := hqr (a, 1)
    exact ⟨g, congrArg Prod.fst hg⟩
  have hr : Function.Surjective r := fun b => by
    obtain ⟨g, hg⟩ := hqr (1, b)
    exact ⟨f g, congrArg Prod.snd hg⟩
  obtain ⟨Q, hQ, xQ, eQ, _, hEQ⟩ := exists_pointed_fibre_coordinates x q hq
  obtain ⟨P, _, _, eP, _, hEP⟩ := exists_pointed_fibre_coordinates (x ≫ i) r hr
  obtain ⟨V, hV, w, eV, heV, hEV⟩ := exists_pointed_fibre_coordinates x s hqr
  let : IsGalois Q := hQ
  let P' := (pullback i).obj P
  let F := fiber x
  let eP' := (pointedPullbackFiberEquiv i x (x ≫ i) rfl P).trans eP
  have hP' (g : π₁ᵉᵗ(x)) (z : F.obj P') : eP' (g • z) = r (f g) * eP' z := by
    let e := pointedPullbackFiberEquiv i x (x ≫ i) rfl P
    change eP (e (g • z)) = r (f g) * eP (e z)
    rw [pointedPullbackFiberEquiv_smul]
    exact hEP (f g) (e z)
  let eBin := fiberBinaryProductEquiv F Q P'
  let eProd := eBin.trans (eQ.prodCongr eP')
  have hProd (g : π₁ᵉᵗ(x)) (z : F.obj (Q ⨯ P')) : eProd (g • z) = s g * eProd z := by
    apply Prod.ext
    · change eQ (eBin (g • z)).1 = q g * eQ (eBin z).1
      rw [binary_fibre_first, binary_fibre_first, ← mulAction_naturality]
      exact hEQ g (F.map prod.fst z)
    · change eP' (eBin (g • z)).2 = r (f g) * eP' (eBin z).2
      rw [binary_fibre_second, binary_fibre_second, ← mulAction_naturality]
      exact hP' g (F.map prod.snd z)
  let e := eV.trans eProd.symm
  have hE (g : π₁ᵉᵗ(x)) (z : F.obj V) : e (g • z) = g • e z := by
    apply eProd.injective
    change eProd (eProd.symm (eV (g • z))) = eProd (g • eProd.symm (eV z))
    rw [hProd, eProd.apply_symm_apply, eProd.apply_symm_apply]
    exact hEV g z
  refine ⟨Q, hQ, P, V, hV, w, ?_, ⟨coverIsoOfEquivariantFiberEquiv F e hE⟩, ?_⟩
  · exact Nat.card_congr ((evaluationEquivOfIsGalois F Q xQ).trans eQ)
  · ext g
    change g • w = w ↔ s g = 1
    constructor
    · intro hg
      have h := (hEV g w).symm.trans (congrArg eV hg)
      rw [heV, mul_one] at h
      exact h
    · intro hg
      apply eV.injective
      rw [hEV g w, hg, one_mul]

end AlgebraicGeometry.FiniteEtale
