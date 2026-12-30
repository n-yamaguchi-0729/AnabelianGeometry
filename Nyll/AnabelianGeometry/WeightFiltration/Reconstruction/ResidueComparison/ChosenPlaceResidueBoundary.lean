/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitMarkedProperFibre
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalResidueCurveGeometry

/-! # The original residue boundary at the chosen place -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

/-- The number of geometric marks on the actual residue open is the number
of sections in the chosen integral model. -/
theorem natCard_geometricBoundary_of_originalMarkedFibre
    {B C : Scheme} (c : C ⟶ B) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyConnected c] (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)]
    {J : Type} (m : J → (B ⟶ C)) (hm : ∀ i, m i ≫ c = 𝟙 _)
    (hInj : ∀ x : B, Function.Injective (fun i => m i x))
    (hI : (I.support : Set C) = ⋃ i, Set.range (m i))
    {k : Type} [Field k] (s : Spec (.of k) ⟶ B)
    (K : Type) [Field K] [Algebra k K] [IsAlgClosed K] :
    Nat.card (AnabelianGeometry.FiniteField.GeometricBoundaryPoint k K
      (pullback.fst s c) (coefficientModelMap s c I.supportComplement.ι)) = Nat.card J := by
  let Cₛ := pullback s c
  let cₛ := pullback.fst s c
  let a := pullback.snd s c
  let U := I.supportComplement
  let j := coefficientModelMap s c U.ι
  obtain ⟨hProp, hDim, hGeom, _, hImm, _, _, _⟩ := originalMarkedProperFibre_geometry c I m hm hI s
  let : IsProper cₛ := hProp
  let : SmoothOfRelativeDimension 1 cₛ := hDim
  let : GeometricallyIntegral cₛ := hGeom
  let : IsOpenImmersion j := hImm
  let e := pullbackSymmetry s c
  let n (i : J) := baseChangeBoundarySection c s (m i) (hm i) ≫ e.inv
  have hn (i : J) : n i ≫ cₛ = 𝟙 _ := by
    change (baseChangeBoundarySection c s (m i) (hm i) ≫ e.inv) ≫ pullback.fst s c = _
    rw [Category.assoc, pullbackSymmetry_inv_comp_fst]
    exact baseChangeBoundarySection_snd c s (m i) (hm i)
  have ha (i : J) : n i ≫ a = s ≫ m i := by
    change (baseChangeBoundarySection c s (m i) (hm i) ≫ e.inv) ≫ pullback.snd s c = _
    rw [Category.assoc, pullbackSymmetry_inv_comp_snd]
    exact baseChangeBoundarySection_fst c s (m i) (hm i)
  have hnRange (i : J) : Set.range (n i) = a ⁻¹' Set.range (m i) := by
    ext x
    have hcomp : (n i) ≫ e.hom = baseChangeBoundarySection c s (m i) (hm i) := by
      rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    have hpr : e.hom ≫ pullback.fst c s = a := pullbackSymmetry_hom_comp_fst _ _
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨s z, (congrArg (fun v : Spec (.of k) ⟶ C => v z) (ha i)).symm⟩
    · intro hx
      have hx' : e.hom x ∈ Set.range (baseChangeBoundarySection c s (m i) (hm i)) := by
        rw [baseChangeBoundarySection_range]
        change (e.hom ≫ pullback.fst c s) x ∈ Set.range (m i)
        rw [hpr]
        exact hx
      obtain ⟨z, hz⟩ := hx'
      exact ⟨z, e.hom.homeomorph.injective
        ((congrArg (fun u : Spec (.of k) ⟶ pullback c s => u z) hcomp).trans hz)⟩
  have hDisj₀ (i i' : J) (hne : i ≠ i') :
      Disjoint (Set.range (m i)) (Set.range (m i')) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    have hz : z' = z := by
      have h₁ := congrArg (fun f : B ⟶ B => f z') (hm i')
      have h₂ := congrArg (fun f : B ⟶ B => f z) (hm i)
      change c (m i' z') = z' at h₁
      change c (m i z) = z at h₂
      exact h₁.symm.trans ((congrArg c hz').trans h₂)
    subst z'
    exact hne (hInj z hz'.symm)
  have hDisj (i i' : J) (hne : i ≠ i') :
      Disjoint (Set.range (n i)) (Set.range (n i')) := by
    rw [hnRange, hnRange]
    exact (hDisj₀ i i' hne).preimage _
  have hCart := coefficientBaseChange_isPullback s c U.ι
  have hj : Set.range j = a ⁻¹' Set.range U.ι := by
    simpa only [Set.preimage_univ, Set.image_univ] using
      (Scheme.image_preimage_eq_of_isPullback hCart.flip Set.univ)
  have hSplit : (Set.range j)ᶜ = ⋃ i, Set.range (n i) := by
    rw [hj, ← Set.preimage_compl, Scheme.Opens.range_ι]
    change a ⁻¹' ((I.support : Set C)ᶜᶜ) = _
    rw [compl_compl, hI, Set.preimage_iUnion]
    exact congrArg (fun Q : J → Set Cₛ => ⋃ i, Q i) (funext fun i => (hnRange i).symm)
  exact AnabelianGeometry.FiniteField.natCard_geometricBoundaryPoint_of_splitSections
    k K cₛ j n hn hDisj hSplit

/-- Three marked sections still give the original lower bound on the closed fibre. -/
theorem three_le_geometricBoundary_of_originalMarkedFibre
    {B C : Scheme} (c : C ⟶ B) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyConnected c] (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)]
    {J : Type} (m : J → (B ⟶ C)) (hm : ∀ i, m i ≫ c = 𝟙 _)
    (hInj : ∀ x : B, Function.Injective (fun i => m i x))
    (hI : (I.support : Set C) = ⋃ i, Set.range (m i))
    {k : Type} [Field k] (s : Spec (.of k) ⟶ B)
    (K : Type) [Field K] [Algebra k K] [IsAlgClosed K] (h : 3 ≤ Nat.card J) :
    3 ≤ Nat.card (AnabelianGeometry.FiniteField.GeometricBoundaryPoint k K
      (pullback.fst s c) (coefficientModelMap s c I.supportComplement.ι)) := by
  rw [natCard_geometricBoundary_of_originalMarkedFibre c I m hm hInj hI s K]
  exact h

end AnabelianGeometry.WeightFiltration
