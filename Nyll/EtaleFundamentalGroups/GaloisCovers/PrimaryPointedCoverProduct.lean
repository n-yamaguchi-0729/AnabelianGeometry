/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiniteQuotientRealization
public import Nyll.EtaleFundamentalGroups.GaloisCategories.PointStabilizerMorphism
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.Sylow

/-! # Primary decomposition of the original pointed finite abelian cover -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory Limits

namespace AlgebraicGeometry.FiniteEtale

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

/-- The simultaneous deck labels identify the original cover with the geometric
product of its two actual connected pointed quotient covers. -/
theorem exists_pointedBinaryProdIso_of_deckCoordinates
    {T : Scheme} [ConnectedSpace T]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (basePoint : Spec (.of Ω) ⟶ T)
    (A B : Type) [Group A] [Group B]
    (W L R : FiniteEtale T) (hW : IsGalois W) (hL : IsGalois L) (hR : IsGalois R)
    (w : (fiber basePoint).obj W) (l : (fiber basePoint).obj L) (r : (fiber basePoint).obj R)
    (eW : (Aut W)ᵐᵒᵖ ≃* A × B) (eL : (Aut L)ᵐᵒᵖ ≃* A) (eR : (Aut R)ᵐᵒᵖ ≃* B)
    (hL' : ∀ g, eL (EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom
      basePoint L hL l g) = (eW (EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom
        basePoint W hW w g)).1)
    (hR' : ∀ g, eR (EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom
      basePoint R hR r g) = (eW (EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom
        basePoint W hW w g)).2) :
    ∃ j : W ≅ L ⨯ R,
      (fiber basePoint).map (j.hom ≫ prod.fst) w = l ∧
      (fiber basePoint).map (j.hom ≫ prod.snd) w = r := by
  let : IsGalois W := hW
  let : IsGalois L := hL
  let : IsGalois R := hR
  let F := fiber basePoint
  let qW := EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom basePoint W hW w
  let qL := EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom basePoint L hL l
  let qR := EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom basePoint R hR r
  have hStab {V : FiniteEtale T} (hV : IsGalois V) (v : F.obj V)
      {D : Type} [Group D] (eV : (Aut V)ᵐᵒᵖ ≃* D) (p : A × B →* D)
      (hv : ∀ g, eV (EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom
        basePoint V hV v g) = p (eW (qW g))) :
      MulAction.stabilizer (Aut F) w ≤ MulAction.stabilizer (Aut F) v := by
    rw [← EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom_ker basePoint W hW w,
      ← EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom_ker basePoint V hV v]
    intro g hg
    change qW g = 1 at hg
    change EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom basePoint V hV v g = 1
    apply eV.injective
    rw [hv g, hg]
    simp only [map_one]
  obtain ⟨f, hf⟩ := exists_hom_of_pointStabilizer_le F W L w l
    (hStab hL l eL (MonoidHom.fst A B) hL')
  obtain ⟨k, hk⟩ := exists_hom_of_pointStabilizer_le F W R w r
    (hStab hR r eR (MonoidHom.snd A B) hR')
  let labels {V : FiniteEtale T} [IsGalois V] (v : F.obj V)
      {D : Type} [Group D] (eV : (Aut V)ᵐᵒᵖ ≃* D) : F.obj V ≃ D :=
    (evaluationEquivOfIsGalois F V v).symm.trans (MulOpposite.opEquiv.trans eV.toEquiv)
  have hLabels (x : F.obj W) :
      (labels l eL (F.map f x), labels r eR (F.map k x)) = labels w eW x := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (Aut F) w x
    have hlf : F.map f (g • w) = g • l :=
      (mulAction_naturality F g f w).symm.trans (congrArg (fun z ↦ g • z) hf)
    have hrk : F.map k (g • w) = g • r :=
      (mulAction_naturality F g k w).symm.trans (congrArg (fun z ↦ g • z) hk)
    rw [hlf, hrk]
    change (eL (qL g), eR (qR g)) = eW (qW g)
    exact Prod.ext (hL' g) (hR' g)
  let Q := fiberBinaryProductEquiv F L R
  have hQ₁ (x : F.obj (L ⨯ R)) : (Q x).1 = F.map (prod.fst : L ⨯ R ⟶ L) x := by
    have h := fiberBinaryProductEquiv_symm_fst_apply F (Q x).1 (Q x).2
    change F.map prod.fst (Q.symm ((Q x).1, (Q x).2)) = (Q x).1 at h
    rw [Prod.eta, Q.symm_apply_apply] at h
    exact h.symm
  have hQ₂ (x : F.obj (L ⨯ R)) : (Q x).2 = F.map (prod.snd : L ⨯ R ⟶ R) x := by
    have h := fiberBinaryProductEquiv_symm_snd_apply F (Q x).1 (Q x).2
    change F.map prod.snd (Q.symm ((Q x).1, (Q x).2)) = (Q x).2 at h
    rw [Prod.eta, Q.symm_apply_apply] at h
    exact h.symm
  let E := Q.trans ((labels l eL).prodCongr (labels r eR))
  let j : W ⟶ L ⨯ R := prod.lift f k
  have hFst : j ≫ prod.fst = f := prod.lift_fst f k
  have hSnd : j ≫ prod.snd = k := prod.lift_snd f k
  have hj₁ (x : F.obj W) : (Q (F.map j x)).1 = F.map f x := by
    rw [hQ₁, ← FintypeCat.comp_apply, ← Functor.map_comp, hFst]
  have hj₂ (x : F.obj W) : (Q (F.map j x)).2 = F.map k x := by
    rw [hQ₂, ← FintypeCat.comp_apply, ← Functor.map_comp, hSnd]
  have hj (x : F.obj W) : E (F.map j x) = labels w eW x := by
    change (labels l eL ((Q (F.map j x)).1), labels r eR ((Q (F.map j x)).2)) = _
    rw [hj₁, hj₂]
    exact hLabels x
  have hbij : Function.Bijective (F.map j) := by
    apply (Function.Bijective.of_comp_iff' E.bijective (F.map j)).mp
    have he : E ∘ F.map j = labels w eW := funext hj
    rw [he]
    exact (labels w eW).bijective
  have : IsIso (F.map j) := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have : IsIso j := isIso_of_reflects_iso j F
  refine ⟨asIso j, ?_, ?_⟩
  · change F.map (j ≫ prod.fst) w = l
    rw [hFst]
    exact hf
  · change F.map (j ≫ prod.snd) w = r
    rw [hSnd]
    exact hk

/-- The prime-to-`p` and `p` factors of the original abelian cover are
realized by actual pointed Galois covers. Their categorical product is the
original cover and both factor labels are abelian. -/
theorem exists_pointedPrimeToPrimaryCoverProduct
    {T : Scheme} [ConnectedSpace T]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (basePoint : Spec (.of Ω) ⟶ T)
    (p : ℕ) [Fact p.Prime] (W : FiniteEtale T) (hW : IsGalois W)
    (w : (fiber basePoint).obj W)
    (G : Type) [CommGroup G] [Finite G] (e : (Aut W)ᵐᵒᵖ ≃* G) :
    ∃ (L R : FiniteEtale T) (_ : IsGalois L) (_ : IsGalois R)
      (l : (fiber basePoint).obj L) (r : (fiber basePoint).obj R)
      (H : Subgroup G) (P : Sylow p G)
      (_ : (Aut L)ᵐᵒᵖ ≃* H) (_ : (Aut R)ᵐᵒᵖ ≃* P),
      Nat.Coprime p (Nat.card (Aut L)) ∧ IsPGroup p (Aut R) ∧
      ∃ j : W ≅ L ⨯ R,
        (fiber basePoint).map (j.hom ≫ prod.fst) w = l ∧
        (fiber basePoint).map (j.hom ≫ prod.snd) w = r := by
  let P : Sylow p G := Classical.choice (inferInstance : Nonempty (Sylow p G))
  obtain ⟨H, hH⟩ := Subgroup.exists_left_complement'_of_coprime P.card_coprime_index
  let m : H × P ≃* G :=
    { Equiv.ofBijective (fun x : H × P ↦ (x.1 : G) * (x.2 : G)) hH with
      map_mul' x y := by
        change ((x.1 : G) * (y.1 : G)) * ((x.2 : G) * (y.2 : G)) =
          ((x.1 : G) * (x.2 : G)) * ((y.1 : G) * (y.2 : G))
        exact mul_mul_mul_comm _ _ _ _ }
  let d := e.trans m.symm
  let : TopologicalSpace (Aut W)ᵐᵒᵖ := ⊥
  let : DiscreteTopology (Aut W)ᵐᵒᵖ := ⟨rfl⟩
  let : TopologicalSpace H := ⊥
  let : DiscreteTopology H := ⟨rfl⟩
  let : TopologicalSpace P := ⊥
  let : DiscreteTopology P := ⟨rfl⟩
  let q := EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientHom basePoint W hW w
  let πL : Aut (fiber basePoint) →ₜ* H :=
    ⟨(MonoidHom.fst H P).comp (d.toMonoidHom.comp q.toMonoidHom),
      (continuous_of_discreteTopology (f := fun x : (Aut W)ᵐᵒᵖ ↦ (d x).1)).comp q.continuous_toFun⟩
  let πR : Aut (fiber basePoint) →ₜ* P :=
    ⟨(MonoidHom.snd H P).comp (d.toMonoidHom.comp q.toMonoidHom),
      (continuous_of_discreteTopology (f := fun x : (Aut W)ᵐᵒᵖ ↦ (d x).2)).comp q.continuous_toFun⟩
  have hq : Function.Surjective q :=
    EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom_surjective basePoint W hW w
  obtain ⟨L, hL, l, eL, hLabelL⟩ := exists_galoisCover_quotient_mulEquiv basePoint H πL
    (Prod.fst_surjective.comp (d.surjective.comp hq))
  obtain ⟨R, hR, r, eR, hLabelR⟩ := exists_galoisCover_quotient_mulEquiv basePoint P πR
    (Prod.snd_surjective.comp (d.surjective.comp hq))
  have hcardL : Nat.card (Aut L) = Nat.card H :=
    Nat.card_congr (MulOpposite.opEquiv.trans eL.toEquiv)
  have hcardR : Nat.card (Aut R) = Nat.card P :=
    Nat.card_congr (MulOpposite.opEquiv.trans eR.toEquiv)
  have hcop : Nat.Coprime p (Nat.card (Aut L)) := by
    rw [hcardL, ← hH.index_eq_card, Nat.Prime.coprime_iff_not_dvd Fact.out]
    exact P.not_dvd_index
  obtain ⟨n, hn⟩ := P.isPGroup.exists_card_eq
  have hprimary : IsPGroup p (Aut R) := IsPGroup.of_card (hcardR.trans hn)
  exact ⟨L, R, hL, hR, l, r, H, P, eL, eR, hcop, hprimary,
    exists_pointedBinaryProdIso_of_deckCoordinates basePoint H P W L R hW hL hR w l r d eL eR
      (fun g ↦ DFunLike.congr_fun hLabelL g) (fun g ↦ DFunLike.congr_fun hLabelR g)⟩

end AlgebraicGeometry.FiniteEtale
