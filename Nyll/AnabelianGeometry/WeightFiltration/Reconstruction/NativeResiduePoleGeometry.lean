/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ChosenPlaceMarkedResidueSections
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.RelativeNativeMarkedPolePower
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedMarkedCurveGeometry
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.IntegralMarkedPoleBasis

/-! # The literal pole complements of the native residue charts -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors

namespace AnabelianGeometry.WeightFiltration

private theorem in_markedPoleComplement_of_disjoint
    {B X : Scheme} (c : X ⟶ B) [IsSeparated c]
    (m t : B ⟶ X) (hm : m ≫ c = 𝟙 _)
    (h : Disjoint (Set.range t) (Set.range m)) (d : ℕ) (hd : d ≠ 0) :
    ⊤ ≤ t ⁻¹ᵁ (m.ker ^ d).supportComplement := by
  have : IsClosedImmersion (m ≫ c) := by rw [hm]; infer_instance
  let : IsClosedImmersion m := IsClosedImmersion.of_comp m c
  intro z _
  change t z ∉ ((m.ker ^ d).support : Set X)
  rw [Scheme.IdealSheafData.support_pow _ d hd, Scheme.Hom.support_ker,
    m.isClosedEmbedding.isClosed_range.closure_eq]
  exact fun hz => Set.disjoint_left.mp h (Set.mem_range_self z) hz

/-- The chosen native residue fibre pulls back the original pole complement.
All other marked sections lie in both actual complements. -/
theorem nativeResiduePoleComplement_of_markedSections
    {A Q : Type} [CommRing A] [Field Q]
    {X : Scheme} (c : X ⟶ Spec (.of A)) [IsSeparated c]
    (s : Spec (.of Q) ⟶ Spec (.of A))
    {M : Type} (m : M → (Spec (.of A) ⟶ X)) (hm : ∀ i, m i ≫ c = 𝟙 _)
    (hInj : ∀ z : Spec (.of A), Function.Injective (fun i => m i z))
    (pole : M) (n : ℕ) (hn : n ≠ 0) :
    let j := pullback.snd s c
    let mQ i := chosenPlaceResidueSection s c (m i) (hm i)
    let O := ((m pole).ker ^ n).supportComplement
    let Q₀ := ((mQ pole).ker ^ n).supportComplement
    Q₀ = j ⁻¹ᵁ O ∧
      (∀ i : {t // t ≠ pole}, ⊤ ≤ (m i.val) ⁻¹ᵁ O) ∧
      (∀ i : {t // t ≠ pole}, ⊤ ≤ (mQ i.val) ⁻¹ᵁ Q₀) := by
  intro j mQ O Q₀
  let V := pullback s c
  let d := pullback.fst s c
  have hCart : IsPullback j d c s := (IsPullback.of_hasPullback s c).flip
  have hpoint i : mQ i ≫ j = s ≫ m i :=
    (chosenPlaceResidueSection_projections s c (m i) (hm i)).2.1
  have hd i : mQ i ≫ d = 𝟙 _ :=
    (chosenPlaceResidueSection_projections s c (m i) (hm i)).1
  have hIdeal := markedPolePower_comap_of_cartesianSection c d s j hCart
    (m pole) (mQ pole) (hm pole) (hd pole) (hpoint pole) n
  have hOpen : Q₀ = j ⁻¹ᵁ O := by
    apply SetLike.coe_injective
    change (((mQ pole).ker ^ n).support : Set V)ᶜ =
      j ⁻¹' (((m pole).ker ^ n).support : Set X)ᶜ
    rw [← hIdeal, Scheme.IdealSheafData.support_comap, Set.preimage_compl]
    rfl
  have hRange := originalMarkedSections_disjoint_ranges c m hm hInj
  refine ⟨hOpen, fun i => in_markedPoleComplement_of_disjoint c
      (m pole) (m i.val) (hm pole) (hRange i.val pole i.property) n hn, ?_⟩
  intro i z _
  change mQ i.val z ∈ Q₀
  rw [hOpen]
  change j (mQ i.val z) ∈ O
  have hz : j (mQ i.val z) = m i.val (s z) :=
    congrArg (fun u : Spec (.of Q) ⟶ X => u z) (hpoint i.val)
  rw [hz]
  exact (in_markedPoleComplement_of_disjoint c (m pole) (m i.val) (hm pole)
    (hRange i.val pole i.property) n hn) (Set.mem_univ (s z))

end AnabelianGeometry.WeightFiltration
