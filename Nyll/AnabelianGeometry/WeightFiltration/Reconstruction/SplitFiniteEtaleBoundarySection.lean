/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NumberFieldBoundarySections
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.StrictHenselianBoundaryNormalization
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-! # Sections at every geometric point of the original finite étale divisor -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NeronModelInfra

namespace AnabelianGeometry.WeightFiltration

universe u

/-- Every geometric point on the original finite étale boundary comes from
a section over the strictly Henselian base. -/
theorem exists_section_of_geometric_boundaryPoint
    {R K : Type u} [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] [Field K] [IsAlgClosed K]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of R)) [IsProper c]
    (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)]
    (b : Spec (.of K) ⟶ Spec (.of R))
    (x : SchemeHomOver (𝟙 (Spec (.of K))) (pullback.snd c b))
    (hx : (x.1 ≫ pullback.fst c b) (⊥ : PrimeSpectrum K) ∈ I.support) :
    ∃ s : SchemeHomOver (𝟙 (Spec (.of R))) c,
      x.1 ≫ pullback.fst c b = b ≫ s.1 := by
  let x₀ : Spec (.of K) := (⊥ : PrimeSpectrum K)
  obtain ⟨y, hy⟩ := show (x.1 ≫ pullback.fst c b) x₀ ∈ Set.range I.subschemeι from
    I.range_subschemeι.symm ▸ hx
  obtain ⟨v, _, hv, ⟨r, hr⟩⟩ :=
    EtaleFundamentalGroups.Kummer.exists_openSection_of_finiteEtale_strictHenselian
      (I.subschemeι ≫ c) y
  let s : SchemeHomOver (𝟙 (Spec (.of R))) c :=
    ⟨v ≫ I.subschemeι, (Category.assoc _ _ _).trans hv⟩
  let sK : SchemeHomOver (𝟙 (Spec (.of K))) (pullback.snd c b) :=
    ⟨pullback.lift (b ≫ s.1) (𝟙 _)
      (by rw [Category.assoc, s.2, Category.comp_id, Category.id_comp]),
      pullback.lift_snd _ _ _⟩
  have hS : sK.1 ≫ pullback.fst c b = b ≫ s.1 := pullback.lift_fst _ _ _
  have hmem : x.1 x₀ ∈ Set.range sK.1 := by
    rw [range_section_of_baseChange (IsPullback.of_hasPullback c b) s.2 sK.2 hS]
    exact ⟨r, (Scheme.Hom.comp_apply _ _ _).trans
      ((congrArg I.subschemeι hr).trans hy)⟩
  obtain ⟨z, hz⟩ := hmem
  let : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have hpts : sK.1 x₀ = x.1 x₀ := (congrArg sK.1 (Subsingleton.elim x₀ z)).trans hz
  have hSec : sK = x := by
    apply (pointEquivClosedPoint (pullback.snd c b)).injective
    apply Subtype.ext
    change sK.1 (IsLocalRing.closedPoint K) = x.1 (IsLocalRing.closedPoint K)
    rw [Subsingleton.elim (IsLocalRing.closedPoint K) x₀]
    exact hpts
  exact ⟨s, hSec ▸ hS⟩

end AnabelianGeometry.WeightFiltration
