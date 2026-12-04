/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueBoundaryMarkEquiv
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitBoundaryBaseChange
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback

/-! # Matching the literal specializations of the boundary sections -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

/-- The actual residue section, in the order of the pullback used for the
residue reconstruction. -/
def chosenPlaceResidueSection
    {A S C : Scheme} (s : S ⟶ A) (c : C ⟶ A) (m : A ⟶ C) (hm : m ≫ c = 𝟙 _) :
    S ⟶ pullback s c := baseChangeBoundarySection c s m hm ≫ (pullbackSymmetry s c).inv

/-- Both projections and the range of each actual residue section. -/
theorem chosenPlaceResidueSection_projections
    {A S C : Scheme} (s : S ⟶ A) (c : C ⟶ A) (m : A ⟶ C) (hm : m ≫ c = 𝟙 _) :
    let n := chosenPlaceResidueSection s c m hm
    n ≫ pullback.fst s c = 𝟙 S ∧ n ≫ pullback.snd s c = s ≫ m ∧
      Set.range n = (pullback.snd s c) ⁻¹' Set.range m := by
  intro n
  let e := pullbackSymmetry s c
  have hfst : n ≫ pullback.fst s c = 𝟙 S := by
    change (baseChangeBoundarySection c s m hm ≫ e.inv) ≫ pullback.fst s c = _
    rw [Category.assoc, pullbackSymmetry_inv_comp_fst]
    exact baseChangeBoundarySection_snd c s m hm
  have hsnd : n ≫ pullback.snd s c = s ≫ m := by
    change (baseChangeBoundarySection c s m hm ≫ e.inv) ≫ pullback.snd s c = _
    rw [Category.assoc, pullbackSymmetry_inv_comp_snd]
    exact baseChangeBoundarySection_fst c s m hm
  refine ⟨hfst, hsnd, ?_⟩
  change Set.range (e.inv ∘ baseChangeBoundarySection c s m hm) = _
  rw [Set.range_comp, baseChangeBoundarySection_range]
  have hE : e.inv ≫ pullback.snd s c = pullback.fst c s := pullbackSymmetry_inv_comp_snd s c
  rw [← hE]
  change e.inv '' (e.inv ⁻¹' ((pullback.snd s c) ⁻¹' Set.range m)) = _
  exact Set.image_preimage_eq _ e.inv.homeomorph.surjective

/-- The two actual residue maps match the residue sections coming from the
original boundary. This permutation indexes the original equation family. -/
theorem exists_chosenPlaceResidueSection_matching
    {A C D X Y : Scheme} {k : Type} [Field k] (s : Spec (.of k) ⟶ A)
    (c : C ⟶ A) (d : D ⟶ A) (j : X ⟶ C) (i : Y ⟶ D)
    {M N : Type} (m : M → (A ⟶ C)) (n : N → (A ⟶ D))
    (hm : ∀ t, m t ≫ c = 𝟙 _) (hn : ∀ t, n t ≫ d = 𝟙 _)
    (hiM : ∀ z : A, Function.Injective (fun t => m t z))
    (hiN : ∀ z : A, Function.Injective (fun t => n t z))
    (hM : (Set.range j)ᶜ = ⋃ t, Set.range (m t))
    (hN : (Set.range i)ᶜ = ⋃ t, Set.range (n t))
    (T : pullback s c ≅ pullback s d)
    (H : pullback s (j ≫ c) ≅ pullback s (i ≫ d))
    (hT : T.hom ≫ pullback.fst s d = pullback.fst s c)
    (hOpen : H.hom ≫ coefficientModelMap s d i = coefficientModelMap s c j ≫ T.hom) :
    ∃ ν : M ≃ N, ∀ t, chosenPlaceResidueSection s c (m t) (hm t) ≫ T.hom =
      chosenPlaceResidueSection s d (n (ν t)) (hn (ν t)) := by
  let mₛ t := chosenPlaceResidueSection s c (m t) (hm t)
  let nₛ t := chosenPlaceResidueSection s d (n t) (hn t)
  have heM (t : M) := chosenPlaceResidueSection_projections s c (m t) (hm t)
  have heN (t : N) := chosenPlaceResidueSection_projections s d (n t) (hn t)
  have hInject {Z : Scheme} (e : Z ⟶ A) {L : Type}
      (r : L → (A ⟶ Z)) (rₛ : L → (Spec (.of k) ⟶ pullback s e))
      (hr : ∀ z : A, Function.Injective (fun t => r t z))
      (hp : ∀ t, rₛ t ≫ pullback.snd s e = s ≫ r t) :
      Function.Injective (fun t => rₛ t (IsLocalRing.closedPoint k)) := by
    intro t t' h
    apply hr (s (IsLocalRing.closedPoint k))
    have hEval (u : L) : pullback.snd s e (rₛ u (IsLocalRing.closedPoint k)) =
        r u (s (IsLocalRing.closedPoint k)) :=
      congrArg (fun f : Spec (.of k) ⟶ Z => f (IsLocalRing.closedPoint k)) (hp u)
    exact (hEval t).symm.trans ((congrArg (pullback.snd s e) h).trans (hEval t'))
  have hBoundary {Z U : Scheme} (e : Z ⟶ A) (u : U ⟶ Z) {L : Type}
      (r : L → (A ⟶ Z)) (rₛ : L → (Spec (.of k) ⟶ pullback s e))
      (hr : (Set.range u)ᶜ = ⋃ t, Set.range (r t))
      (hp : ∀ t, Set.range (rₛ t) = (pullback.snd s e) ⁻¹' Set.range (r t)) :
      (Set.range (coefficientModelMap s e u))ᶜ = ⋃ t, Set.range (rₛ t) := by
    have hCart := coefficientBaseChange_isPullback s e u
    have hRange : Set.range (coefficientModelMap s e u) = (pullback.snd s e) ⁻¹' Set.range u := by
      have hMap : hCart.isoPullback.hom ≫ pullback.fst (pullback.snd s e) u =
          coefficientModelMap s e u := hCart.isoPullback_hom_fst
      rw [← hMap]
      change Set.range (pullback.fst (pullback.snd s e) u ∘ hCart.isoPullback.hom) = _
      rw [Set.range_comp, Set.range_eq_univ.mpr hCart.isoPullback.hom.surjective, Set.image_univ,
        Scheme.Pullback.range_fst]
    rw [hRange, ← Set.preimage_compl, hr, Set.preimage_iUnion]
    exact congrArg (fun P : L → Set (↥(pullback s e : Scheme)) => ⋃ t, P t)
      (funext fun t => (hp t).symm)
  exact exists_markEquiv_of_splitBoundaryIso (pullback.fst s c) (pullback.fst s d)
    (coefficientModelMap s c j) (coefficientModelMap s d i) T H hT hOpen mₛ nₛ
    (fun t => (heM t).1) (fun t => (heN t).1)
    (hInject c m mₛ hiM fun t => (heM t).2.1) (hInject d n nₛ hiN fun t => (heN t).2.1)
    (hBoundary c j m mₛ hM fun t => (heM t).2.2) (hBoundary d i n nₛ hN fun t => (heN t).2.2)

end AnabelianGeometry.WeightFiltration
