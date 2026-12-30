/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryCount
public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryPlaceCardinality
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverInteriorSections
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! # The geometric boundary detects the proper case -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve NeronModelInfra CategoryTheory Limits

namespace AnabelianGeometry.FiniteField

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
  {C U : Scheme} [IsIntegral U] (c : C ⟶ Spec (.of k)) [GeometricallyIntegral c]
  [SmoothOfRelativeDimension 1 c] [IsProper c] (j : U ⟶ C) [IsOpenImmersion j]

omit [IsProper c] in
/-- The original open has nonempty complement precisely when there is an
actual boundary point over the algebraically closed coefficient field. -/
theorem geometricBoundaryPoint_nonempty_iff_range_compl :
    Nonempty (GeometricBoundaryPoint k κ c j) ↔ ((Set.range j)ᶜ).Nonempty := by
  constructor
  · rintro ⟨P⟩
    exact ⟨P.val.val (IsLocalRing.closedPoint κ), P.property⟩
  · rintro ⟨x, hx⟩
    let b := Spec.algebraMap k κ
    let Y := (pullback b c : Scheme)
    let pr := pullback.snd b c
    let d := pullback.fst b c
    let Z := (pullback b (j ≫ c) : Scheme)
    let i := EtaleFundamentalGroups.coefficientModelMap b c j
    have : IsIntegral Y :=
      GeometricallyIntegral.geometrically_isIntegral (f := c) b pr d
        (IsPullback.of_hasPullback b c).flip
    have : Surjective (j ≫ c) :=
      ⟨fun t => ⟨Nonempty.some inferInstance, Subsingleton.elim _ t⟩⟩
    have : GeometricallyIntegral (j ≫ c) := GeometricallyIntegral.comp_of_isOpenImmersion j c
    have : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral (f := j ≫ c)
      b (pullback.snd b (j ≫ c)) (pullback.fst b (j ≫ c)) (IsPullback.of_hasPullback b _).flip
    have : IsOpenImmersion i := MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @IsOpenImmersion) (EtaleFundamentalGroups.coefficientBaseChange_isPullback b c j).flip
      (inferInstance : IsOpenImmersion j)
    obtain ⟨y, hy⟩ := pr.surjective x
    have hRange : y ∉ Set.range i := by
      rintro ⟨z, hz⟩
      have hproj : i ≫ pr = pullback.snd b (j ≫ c) ≫ j := pullback.lift_snd _ _ _
      apply hx
      refine ⟨pullback.snd b (j ≫ c) z, ?_⟩
      have h := congrArg (fun f : Z ⟶ C => f z) hproj
      change pr (i z) = j (pullback.snd b (j ≫ c) z) at h
      exact h.symm.trans ((congrArg pr hz).trans hy)
    have hη : y ≠ genericPoint Y := fun h =>
      hRange ⟨genericPoint Z, (genericPoint_eq_of_isOpenImmersion i).trans h.symm⟩
    let y' : closedPoints Y := ⟨y, isClosed_singleton_of_ne_genericPoint d y hη⟩
    let P := (pointEquivClosedPoint d).symm y'
    have hyP : P.val (IsLocalRing.closedPoint κ) = y :=
      congrArg Subtype.val ((pointEquivClosedPoint d).apply_symm_apply y')
    let Q : SchemeHomOver b c := ⟨P.val ≫ pr, by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, P.property, Category.id_comp]⟩
    have hQ : Q.val (IsLocalRing.closedPoint κ) = x := (congrArg pr hyP).trans hy
    exact ⟨⟨Q, hQ.symm ▸ hx⟩⟩

omit [IsIntegral U] in
/-- An open immersion with empty complement is an isomorphism. -/
private theorem isIso_of_not_nonempty_openComplement
    (h : ¬ ((Set.range j)ᶜ).Nonempty) : IsIso j := by
  apply (isIso_iff_isOpenImmersion_and_surjective j).mpr
  refine ⟨inferInstance, ⟨fun x => ?_⟩⟩
  by_contra hn
  exact h ⟨x, hn⟩

variable {C₂ U₂ : Scheme} [IsIntegral U₂]
  (c₂ : C₂ ⟶ Spec (.of k)) [GeometricallyIntegral c₂]
  [SmoothOfRelativeDimension 1 c₂] [IsProper c₂] (j₂ : U₂ ⟶ C₂) [IsOpenImmersion j₂]

/-- Equality of the numbers of geometric cusps makes the original open
immersions simultaneously proper or simultaneously of nonempty boundary. -/
theorem originalOpenGeometry_of_boundaryCard_eq
    (h : Nat.card (GeometricBoundaryPoint k κ c j) =
      Nat.card (GeometricBoundaryPoint k κ c₂ j₂)) :
    (((Set.range j)ᶜ).Nonempty ∧ ((Set.range j₂)ᶜ).Nonempty) ∨
      (IsIso j ∧ IsIso j₂) := by
  classical
  have : Finite (GeometricBoundaryPoint k κ c j) := finite_geometricBoundaryPoint k κ c j
  have : Finite (GeometricBoundaryPoint k κ c₂ j₂) := finite_geometricBoundaryPoint k κ c₂ j₂
  have hb : Nonempty (GeometricBoundaryPoint k κ c j) ↔
      Nonempty (GeometricBoundaryPoint k κ c₂ j₂) := by
    constructor
    · intro hn
      have hp : 0 < Nat.card (GeometricBoundaryPoint k κ c j) :=
        Nat.card_pos_iff.mpr ⟨hn, inferInstance⟩
      exact (Nat.card_pos_iff.mp (h ▸ hp)).1
    · intro hn
      have hp : 0 < Nat.card (GeometricBoundaryPoint k κ c₂ j₂) :=
        Nat.card_pos_iff.mpr ⟨hn, inferInstance⟩
      exact (Nat.card_pos_iff.mp (h.symm ▸ hp)).1
  have hc := (geometricBoundaryPoint_nonempty_iff_range_compl k κ c j).symm.trans
    (hb.trans (geometricBoundaryPoint_nonempty_iff_range_compl k κ c₂ j₂))
  by_cases hx : ((Set.range j)ᶜ).Nonempty
  · exact Or.inl ⟨hx, hc.mp hx⟩
  · exact Or.inr ⟨isIso_of_not_nonempty_openComplement j hx,
      isIso_of_not_nonempty_openComplement j₂ (fun h₂ => hx (hc.mpr h₂))⟩

end AnabelianGeometry.FiniteField

namespace AlgebraicGeometry.FiniteEtale

open AnabelianGeometry.FiniteField

/-- A nonempty boundary remains nonempty on an original finite constant cover. -/
theorem constantBaseChangeOpen_compl_nonempty
    (k E : Type) [Field k] [Field E] [Algebra k E]
    [IsFiniteEtale (Spec.algebraMap k E)]
    {C U : Scheme} (c : C ⟶ Spec (.of k)) (j : U ⟶ C) [IsOpenImmersion j]
    (h : ((Set.range j)ᶜ).Nonempty) :
    ((Set.range (constantBaseChangeOpen k E c j))ᶜ).Nonempty := by
  rw [range_constantBaseChangeOpen]
  obtain ⟨x, hx⟩ := h
  let b := ((pullback c).obj (originalConstantFieldCover k E)).hom
  have : Surjective b := inferInstanceAs (Surjective (Limits.pullback.snd (Spec.algebraMap k E) c))
  obtain ⟨y, hy⟩ := b.surjective x
  exact ⟨y, fun h => hx (hy ▸ h)⟩

end AlgebraicGeometry.FiniteEtale
