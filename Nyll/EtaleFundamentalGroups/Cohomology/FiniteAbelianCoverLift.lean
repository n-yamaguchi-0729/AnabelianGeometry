/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.H1Surjectivity
public import Nyll.EtaleFundamentalGroups.Cohomology.H1CharacterPullback
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiniteQuotientRealization
public import Nyll.EtaleFundamentalGroups.GaloisCategories.PointStabilizerMorphism
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Lifting an original pointed finite abelian cover by its cyclic classes -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory Limits
open EtaleFundamentalGroups.Cohomology

namespace AlgebraicGeometry.FiniteEtale

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

/-- A lift in genuine finite H¹ gives a lift of the actual continuous
character on the original fundamental groups. -/
theorem exists_lift_finiteCharacter_of_H1_surjective
    {S T : Scheme} [ConnectedSpace S] [ConnectedSpace T]
    (b : S ⟶ T) {Ω : Type} [Field Ω] [IsSepClosed Ω] (basePoint : Spec (.of Ω) ⟶ S)
    (A : AddCommGrpCat) [Finite A]
    (hLift : Function.Surjective (constantCohomologyPullback b A 1)) :
    let : TopologicalSpace (Multiplicative A) := ⊥
    ∀ χ : Aut (fiber basePoint) →ₜ* Multiplicative A,
      ∃ χ' : Aut (fiber (basePoint ≫ b)) →ₜ* Multiplicative A,
        χ'.comp (fundamentalGroupHom b basePoint) = χ := by
  intro d χ
  obtain ⟨a, ha⟩ := h1Character_surjective A basePoint χ
  obtain ⟨a', ha'⟩ := hLift a
  refine ⟨h1Character A (basePoint ≫ b) a', ?_⟩
  rw [h1Character_schemePullback, ha']
  exact ha

/-- If the labels of a pointed cover are exactly the product of the
labels of pointed factors, their actual projections exhibit the cover as
that finite categorical product. -/
private theorem exists_pointedProductIso_of_deckCoordinates
    {T : Scheme} [ConnectedSpace T]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (basePoint : Spec (.of Ω) ⟶ T)
    {ι : Type} [Finite ι] (B : ι → Type) [∀ i, Group (B i)]
    (W : FiniteEtale T) (hW : IsGalois W) (w : (fiber basePoint).obj W)
    (eW : (Aut W)ᵐᵒᵖ ≃* ((i : ι) → B i))
    (V : ι → FiniteEtale T) (hV : ∀ i, IsGalois (V i)) (v : ∀ i, (fiber basePoint).obj (V i))
    (eV : ∀ i, (Aut (V i))ᵐᵒᵖ ≃* B i)
    (h : ∀ (g : Aut (fiber basePoint)) (i : ι),
      eV i (EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom
        basePoint (V i) (hV i) (v i) g) =
        eW (EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom basePoint W hW w g) i) :
    ∃ j : W ≅ ∏ᶜ V, ∀ i, (fiber basePoint).map (j.hom ≫ Pi.π V i) w = v i := by
  let : IsGalois W := hW
  let (i : ι) : IsGalois (V i) := hV i
  let F := fiber basePoint
  let qW := EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom basePoint W hW w
  let qV (i : ι) := EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom
    basePoint (V i) (hV i) (v i)
  have hStab (i : ι) : MulAction.stabilizer (Aut F) w ≤ MulAction.stabilizer (Aut F) (v i) := by
    have hw := EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom_ker basePoint W hW w
    have hv := EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom_ker
      basePoint (V i) (hV i) (v i)
    rw [← hw, ← hv]
    intro g hg
    change qW g = 1 at hg
    change qV i g = 1
    apply (eV i).injective
    calc
      eV i (qV i g) = eW (qW g) i := h g i
      _ = eW 1 i := congrArg (fun t ↦ eW t i) hg
      _ = 1 := congrArg (fun f : (j : ι) → B j ↦ f i) (map_one eW)
      _ = eV i 1 := (map_one (eV i)).symm
  choose p hp using fun i ↦ exists_hom_of_pointStabilizer_le F W (V i) w (v i) (hStab i)
  let E : F.obj W ≃ ((i : ι) → B i) :=
    (evaluationEquivOfIsGalois F W w).symm.trans (MulOpposite.opEquiv.trans eW.toEquiv)
  let E' (i : ι) : F.obj (V i) ≃ B i :=
    (evaluationEquivOfIsGalois F (V i) (v i)).symm.trans (MulOpposite.opEquiv.trans (eV i).toEquiv)
  have hE (g : Aut F) : E (g • w) = eW (qW g) := rfl
  have hE' (g : Aut F) (i : ι) : E' i (g • v i) = eV i (qV i g) := rfl
  have hLabels (x : F.obj W) (i : ι) : E' i (F.map (p i) x) = E x i := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (Aut F) w x
    have hf : F.map (p i) (g • w) = g • v i :=
      (mulAction_naturality F g (p i) w).symm.trans (congrArg (fun z ↦ g • z) (hp i))
    calc
      E' i (F.map (p i) (g • w)) = E' i (g • v i) := congrArg (E' i) hf
      _ = eV i (qV i g) := hE' g i
      _ = eW (qW g) i := h g i
      _ = E (g • w) i := congrArg (fun z : (j : ι) → B j ↦ z i) (hE g).symm
  let f : W ⟶ ∏ᶜ V := Pi.lift p
  have hProjection (x : F.obj W) (i : ι) : F.map (Pi.π V i) (F.map f x) = F.map (p i) x := by
    simp only [f, ← FintypeCat.comp_apply, ← Functor.map_comp, Pi.lift_comp_π]
  have hbij : Function.Bijective (F.map f) := by
    constructor
    · intro x y hxy
      apply E.injective
      funext i
      rw [← hLabels x i, ← hLabels y i, ← hProjection x i, ← hProjection y i, hxy]
    · intro z
      let x := E.symm (fun i ↦ E' i (F.map (Pi.π V i) z))
      refine ⟨x, ?_⟩
      apply Concrete.isLimit_ext (Discrete.functor V ⋙ F)
        (isLimitOfPreserves F (limit.isLimit (Discrete.functor V)))
      rintro ⟨i⟩
      change F.map (Pi.π V i) (F.map f x) = F.map (Pi.π V i) z
      apply (E' i).injective
      rw [hProjection, hLabels, E.apply_symm_apply]
  have : IsIso (F.map f) := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have : IsIso f := isIso_of_reflects_iso f F
  refine ⟨asIso f, fun i ↦ ?_⟩
  change F.map (Pi.lift p ≫ Pi.π V i) w = v i
  rw [Pi.lift_comp_π]
  exact hp i

/-- Given lifts of the actual H¹ classes with all cyclic coefficient orders
that divide the abelian deck-group order, an original pointed Galois cover
lifts to a single actual Galois cover, including its deck labels and point. -/
theorem exists_pointedAbelianCover_lift_of_cyclicH1
    {S T : Scheme} [ConnectedSpace S] [ConnectedSpace T]
    (b : S ⟶ T) {Ω : Type} [Field Ω] [IsSepClosed Ω] (basePoint : Spec (.of Ω) ⟶ S)
    (W : FiniteEtale S) (hW : IsGalois W) (w : (fiber basePoint).obj W)
    (G : Type) [CommGroup G] [Finite G] (e : (Aut W)ᵐᵒᵖ ≃* G)
    (hLift : ∀ (n : ℕ+), (n : ℕ) ∣ Nat.card G →
      Function.Surjective (constantCohomologyPullback b (AddCommGrpCat.of (ZMod (n : ℕ))) 1)) :
    ∃ (V : FiniteEtale T) (hV : IsGalois V) (v : (fiber (basePoint ≫ b)).obj V)
      (d : (Aut V)ᵐᵒᵖ ≃* (Aut W)ᵐᵒᵖ),
      (d.toMonoidHom.comp ((EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom
          (basePoint ≫ b) V hV v).comp (fundamentalGroupHom b basePoint).toMonoidHom) =
          EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom basePoint W hW w) ∧
      (∃ j : W ≅ (pullback b).obj V,
        pointedPullbackFiberEquiv b basePoint (basePoint ≫ b) rfl V
          ((fiber basePoint).map j.hom w) = v) ∧
      ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℕ),
        (∀ i, 1 < m i ∧ m i ∣ Nat.card G) ∧
        ∃ (Vᵢ : ι → FiniteEtale T) (vᵢ : ∀ i, (fiber (basePoint ≫ b)).obj (Vᵢ i)),
          (∀ i, IsGalois (Vᵢ i) ∧ Nat.card (Aut (Vᵢ i)) = m i) ∧
          ∃ E : V ≅ ∏ᶜ Vᵢ, ∀ i,
            (fiber (basePoint ≫ b)).map (E.hom ≫ Pi.π Vᵢ i) v = vᵢ i := by
  let : IsGalois W := hW
  let : TopologicalSpace (Aut W)ᵐᵒᵖ := ⊥
  let : DiscreteTopology (Aut W)ᵐᵒᵖ := ⟨rfl⟩
  obtain ⟨ι, hι, m, hm, ⟨a⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  let n (i : ι) : ℕ+ := ⟨m i, (zero_lt_one.trans (hm i))⟩
  let (i : ι) : NeZero (m i) := ⟨(n i).ne_zero⟩
  let A (i : ι) := Multiplicative (ZMod (m i))
  let (i : ι) : TopologicalSpace (A i) := ⊥
  let (i : ι) : DiscreteTopology (A i) := ⟨rfl⟩
  let d := e.trans a
  let q := EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientHom basePoint W hW w
  let basePoint' := basePoint ≫ b
  let F := fundamentalGroupHom b basePoint
  let p (i : ι) : G →* A i := (Pi.evalMonoidHom A i).comp a.toMonoidHom
  have hdiv (i : ι) : (n i : ℕ) ∣ Nat.card G := by
    have hd := Subgroup.card_dvd_of_surjective (f := p i)
      ((Function.surjective_eval i).comp a.surjective)
    change Nat.card (ZMod (m i)) ∣ Nat.card G at hd
    rw [Nat.card_zmod] at hd
    exact hd
  let χ (i : ι) : Aut (fiber basePoint) →ₜ* A i :=
    ⟨(p i).comp (e.toMonoidHom.comp q.toMonoidHom),
      (continuous_of_discreteTopology (f := fun x : (Aut W)ᵐᵒᵖ ↦ p i (e x))).comp
        q.continuous_toFun⟩
  have hχ (i : ι) : ∃ τ : Aut (fiber basePoint') →ₜ* A i, τ.comp F = χ i :=
    exists_lift_finiteCharacter_of_H1_surjective b basePoint (AddCommGrpCat.of (ZMod (m i)))
      (hLift (n i) (hdiv i)) (χ i)
  choose τ hτ using hχ
  let ψ : Aut (fiber basePoint') →ₜ* ((i : ι) → A i) :=
    ⟨{ toFun := fun g i ↦ τ i g
       map_one' := funext (fun i ↦ map_one (τ i))
       map_mul' := fun a b ↦ funext (fun i ↦ map_mul (τ i) a b) },
      continuous_pi (fun i ↦ (τ i).continuous_toFun)⟩
  have hψ (g : Aut (fiber basePoint)) : ψ (F g) = d (q g) := by
    funext i
    exact DFunLike.congr_fun (hτ i) g
  have q_surj : Function.Surjective q :=
    EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom_surjective basePoint W hW w
  have hψ_surj : Function.Surjective ψ := by
    intro a
    obtain ⟨g, hg⟩ := (d.surjective.comp q_surj) a
    exact ⟨F g, (hψ g).trans hg⟩
  obtain ⟨V, hV, v, eV, heV⟩ := exists_galoisCover_quotient_mulEquiv basePoint' _ ψ hψ_surj
  let e' := eV.trans d.symm
  have he' : e'.toMonoidHom.comp ((EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom
      basePoint' V hV v).comp F.toMonoidHom) =
      EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom basePoint W hW w := by
    apply MonoidHom.ext
    intro g
    apply d.injective
    change d (d.symm (eV (EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom
      basePoint' V hV v (F g)))) = d (q g)
    rw [d.apply_symm_apply]
    exact (DFunLike.congr_fun heV (F g)).trans (hψ g)
  have hτ_surj (i : ι) : Function.Surjective (τ i) :=
    (Function.surjective_eval i).comp hψ_surj
  have hReal (i : ι) := exists_galoisCover_quotient_mulEquiv basePoint' (A i) (τ i) (hτ_surj i)
  choose Vᵢ hVᵢ vᵢ eVᵢ hLabelᵢ using hReal
  have hprod : ∀ (g : Aut (fiber basePoint')) i,
      eVᵢ i (EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom basePoint'
        (Vᵢ i) (hVᵢ i) (vᵢ i) g) =
      eV (EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom
        basePoint' V hV v g) i := by
    intro g i
    exact (DFunLike.congr_fun (hLabelᵢ i) g).trans
      (congrArg (fun f : (j : ι) → A j ↦ f i) (DFunLike.congr_fun heV g)).symm
  have hCapt (i : ι) : Nat.card (Aut (Vᵢ i)) = m i :=
    (Nat.card_congr (MulOpposite.opEquiv.trans (eVᵢ i).toEquiv)).trans (Nat.card_zmod (m i))
  refine ⟨V, hV, v, e', he',
    exists_pointedPullbackCoverIso_of_quotientLabels b basePoint W hW w V hV v e' he',
    ι, hι, m, fun i ↦ ⟨hm i, hdiv i⟩, Vᵢ, vᵢ, fun i ↦ ⟨hVᵢ i, hCapt i⟩, ?_⟩
  exact exists_pointedProductIso_of_deckCoordinates basePoint' A V hV v eV Vᵢ hVᵢ vᵢ eVᵢ hprod

end AlgebraicGeometry.FiniteEtale
