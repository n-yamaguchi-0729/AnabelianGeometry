/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.RelativeSectionCartierFibre
public import Nyll.AlgebraicCurves.Geometry.Schemes.BaseChange.HomPullbackKerPowInvModuleIso
public import Nyll.AlgebraicCurves.Models.Ramification.MarkedOpenBoundaryPlaces
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.ModelOverlap
public import Nyll.EtaleFundamentalGroups.GaloisCovers.RelativeMarkedFibreCurveModel
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-! # The boundary labels and Cartier ideals of a relative marked fibre -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NeronModelInfra AlgebraicCurve
open AlgebraicCurves.Geometry.Schemes.Proofs
open Scheme_Hom_nonempty_pullback_ker_pow_invModule_iso_of_isIso.AlgebraicGeometry.BCKerGlue

namespace EtaleFundamentalGroups

universe u

/-- The original field and curve projections uniquely determine the
Cartesian marked-open square, even when the proper fibre was constructed
using the other pullback order. -/
theorem relativeFibreOpen_isPullback_of_projections
    {C U B T : Scheme.{u}} (f : C ⟶ B) (j : U ⟶ C) (s : T ⟶ B)
    (q : pullback s (j ≫ f) ⟶ pullback f s)
    (h₁ : q ≫ pullback.fst f s = pullback.snd s (j ≫ f) ≫ j)
    (h₂ : q ≫ pullback.snd f s = pullback.fst s (j ≫ f)) :
    IsPullback q (pullback.snd s (j ≫ f)) (pullback.fst f s) j := by
  let l := coefficientModelMap s f j
  let e := pullbackSymmetry s f
  have hq : l ≫ e.hom = q := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, h₁]
      exact pullback.lift_snd _ _ _
    · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, h₂]
      exact pullback.lift_fst _ _ _
  exact (coefficientBaseChange_isPullback s f j).of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.id_comp] using hq)
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.comp_id, e, pullbackSymmetry_hom_comp_fst])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])

/-- Pointwise, the actual marked-open fibre is the inverse image of the original
open. This statement retains the original proper projection. -/
theorem relativeFibreOpen_range_of_projections
    {C U B T : Scheme.{u}} (f : C ⟶ B) (j : U ⟶ C) (s : T ⟶ B)
    (q : pullback s (j ≫ f) ⟶ pullback f s)
    (h₁ : q ≫ pullback.fst f s = pullback.snd s (j ≫ f) ≫ j)
    (h₂ : q ≫ pullback.snd f s = pullback.fst s (j ≫ f)) :
    Set.range q = (pullback.fst f s) ⁻¹' Set.range j := by
  let h := relativeFibreOpen_isPullback_of_projections f j s q h₁ h₂
  rw [← Scheme.Pullback.range_fst (pullback.fst f s) j, ← h.isoPullback_hom_fst]
  apply Set.Subset.antisymm
  · rintro x ⟨v, rfl⟩
    exact ⟨h.isoPullback.hom v, rfl⟩
  · rintro x ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := h.isoPullback.hom.homeomorph.surjective v
    exact ⟨u, congrArg (pullback.fst (pullback.fst f s) j) hu⟩

end EtaleFundamentalGroups

namespace EtaleFundamentalGroups

open AlgebraicGeometry.RelEffCartierDiv

universe u

/-- Disjoint relative sections enumerating the original complement enumerate
the actual geometric complement, with their original labels. -/
theorem relativeFibreOpen_complement_eq_markedPoints
    {C U B : Scheme.{u}} (f : C ⟶ B) (j : U ⟶ C)
    {I : Type*} (m : I → (B ⟶ C)) (hm : ∀ i, m i ≫ f = 𝟙 B)
    (hDistinct : ∀ i k, i ≠ k → Disjoint (Set.range (m i)) (Set.range (m k)))
    (hRange : (Set.range j)ᶜ = ⋃ i, Set.range (m i))
    {K : Type u} [Field K] (s : Spec (.of K) ⟶ B)
    (q : pullback s (j ≫ f) ⟶ pullback f s)
    (h₁ : q ≫ pullback.fst f s = pullback.snd s (j ≫ f) ≫ j)
    (h₂ : q ≫ pullback.snd f s = pullback.fst s (j ≫ f)) :
    let p (i : I) := markedSectionOnFibre f (m i) (hm i) s
    let x (i : I) := p i (IsLocalRing.closedPoint K)
    Function.Injective x ∧ Set.range x = (Set.range q)ᶜ := by
  intro p x
  let π := pullback.fst f s
  have hp (i : I) : IsPullback (p i) s π (m i) := markedSectionOnFibre_isPullback f (m i) (hm i) s
  have hpi (i : I) : π (x i) = m i (s (IsLocalRing.closedPoint K)) :=
    congrArg (fun g : Spec (.of K) ⟶ C => g (IsLocalRing.closedPoint K)) (hp i).w
  constructor
  · intro i k h
    by_contra hne
    have hSame : π (x i) = π (x k) := congrArg π h
    exact (Set.disjoint_left.mp (hDistinct i k hne))
      (show π (x i) ∈ Set.range (m i) from ⟨_, (hpi i).symm⟩)
      (show π (x i) ∈ Set.range (m k) from ⟨_, (hpi k).symm.trans hSame.symm⟩)
  · have hFib (i : I) : Set.range (p i) = π ⁻¹' Set.range (m i) := by
      rw [← Scheme.Pullback.range_fst π (m i), ← (hp i).isoPullback_hom_fst]
      apply Set.Subset.antisymm
      · rintro z ⟨v, rfl⟩
        exact ⟨(hp i).isoPullback.hom v, rfl⟩
      · rintro z ⟨v, rfl⟩
        obtain ⟨u, hu⟩ := (hp i).isoPullback.hom.homeomorph.surjective v
        exact ⟨u, congrArg (pullback.fst π (m i)) hu⟩
    have hq : Set.range q = π ⁻¹' Set.range j :=
      relativeFibreOpen_range_of_projections f j s q h₁ h₂
    ext y
    change y ∈ Set.range x ↔ y ∉ Set.range q
    rw [hq]
    change y ∈ Set.range x ↔ π y ∈ (Set.range j)ᶜ
    rw [hRange, Set.mem_iUnion]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, ⟨_, (hpi i).symm⟩⟩
    · rintro ⟨i, hi⟩
      have hy : y ∈ Set.range (p i) := (hFib i).symm ▸ hi
      obtain ⟨z, rfl⟩ := hy
      exact ⟨i, congrArg (p i) (Subsingleton.elim _ _)⟩

end EtaleFundamentalGroups

namespace EtaleFundamentalGroups

open AlgebraicGeometry.RelEffCartierDiv

universe u v

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The original relative sections determine the closed points, places, and
full Cartier ideals on the given proper fibre model, with a common label. -/
theorem exists_relativeMarkedFibreBoundaryLabels
    {C U B : Scheme.{u}} (f : C ⟶ B) [IsSeparated f] (j : U ⟶ C)
    {I : Type*} (m : I → (B ⟶ C)) (hm : ∀ i, m i ≫ f = 𝟙 B)
    (hDistinct : ∀ i k, i ≠ k → Disjoint (Set.range (m i)) (Set.range (m k)))
    (hRange : (Set.range j)ᶜ = ⋃ i, Set.range (m i))
    {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    (s : Spec (.of K) ⟶ B) (M : CurveModel K F)
    (e : M.C ≅ pullback f s) (he : e.hom ≫ pullback.snd f s = M.toBase)
    (j₀ : pullback s (j ≫ f) ⟶ M.C)
    (h₁ : j₀ ≫ e.hom ≫ pullback.fst f s = pullback.snd s (j ≫ f) ≫ j)
    (h₂ : j₀ ≫ M.toBase = pullback.fst s (j ≫ f)) :
    let z := e.hom ≫ pullback.fst f s ≫ inv (pullback.fst f (𝟙 B))
    ∃ (p : I → SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
      (y : I → closedPoints M.C) (v : I ≃ M.openBoundaryPlaces j₀),
        (∀ i, IsClosedImmersion (p i).val) ∧
        Function.Injective (fun i ↦ (p i).val (IsLocalRing.closedPoint K)) ∧
        (∀ i, (y i).val = (p i).val (IsLocalRing.closedPoint K)) ∧
        (∀ i, (v i).val = M.placeOfPoint (y i)) ∧
        ∀ i, (RelEffCartierDiv.ofPoint f (m i) (hm i)).I.comap z = (p i).val.ker := by
  intro z
  let p₀ (i : I) := markedSectionOnFibre f (m i) (hm i) s
  let p (i : I) : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase :=
    ⟨p₀ i ≫ e.inv, by
      rw [Category.assoc, ← he, Iso.inv_hom_id_assoc]
      exact pullback.lift_snd _ _ _⟩
  let y₀ (i : I) := (p i).val (IsLocalRing.closedPoint K)
  let q := j₀ ≫ e.hom
  have h₂' : q ≫ pullback.snd f s = pullback.fst s (j ≫ f) := by
    dsimp only [q]
    rw [Category.assoc, he]
    exact h₂
  obtain ⟨hinj, hR⟩ :=
    relativeFibreOpen_complement_eq_markedPoints f j m hm hDistinct hRange s q
      ((Category.assoc _ _ _).trans h₁) h₂'
  have hBack (i : I) : (p i).val ≫ e.hom = p₀ i :=
    (Category.assoc _ _ _).trans ((congrArg (p₀ i ≫ ·) e.inv_hom_id).trans
      (Category.comp_id _))
  have heval (i : I) : e.hom (y₀ i) = p₀ i (IsLocalRing.closedPoint K) :=
    congrArg (fun a : Spec (.of K) ⟶ pullback f s => a (IsLocalRing.closedPoint K)) (hBack i)
  have hClosed (i : I) : IsClosedImmersion (p i).val := by
    have : IsClosedImmersion ((p i).val ≫ M.toBase) := by rw [(p i).property]; infer_instance
    exact IsClosedImmersion.of_comp (p i).val M.toBase
  let y (i : I) : closedPoints M.C := ⟨y₀ i, mem_closedPoints_iff.mpr (by
    let : IsClosedImmersion (p i).val := hClosed i
    have hsing : Set.range (p i).val = {y₀ i} := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        exact Set.mem_singleton_iff.mpr (congrArg (p i).val (Subsingleton.elim _ _))
      · rintro hx
        exact ⟨IsLocalRing.closedPoint K, (Set.mem_singleton_iff.mp hx).symm⟩
    rw [← hsing]
    exact (p i).val.isClosedEmbedding.isClosed_range)⟩
  have hY : Function.Injective y₀ := by
    intro i k h
    apply hinj
    exact (heval i).symm.trans ((congrArg e.hom h).trans (heval k))
  have hYRange : Set.range y₀ = (Set.range j₀)ᶜ := by
    ext t
    constructor
    · rintro ⟨i, rfl⟩ ⟨x, hx⟩
      have hi : p₀ i (IsLocalRing.closedPoint K) ∉ Set.range q := by
        change p₀ i (IsLocalRing.closedPoint K) ∈ (Set.range q)ᶜ
        rw [← hR]
        exact ⟨i, rfl⟩
      exact hi ⟨x, (congrArg e.hom hx).trans (heval i)⟩
    · intro hn
      have ht : e.hom t ∈ (Set.range q)ᶜ := by
        rintro ⟨x, hx⟩
        exact hn ⟨x, e.hom.injective hx⟩
      rw [← hR] at ht
      obtain ⟨i, hi⟩ := ht
      exact ⟨i, e.hom.injective ((heval i).trans hi)⟩
  obtain ⟨v, hv⟩ := M.exists_openBoundaryPlaces_equiv_of_closedPointFamily j₀ y hY hYRange
  refine ⟨p, y, v, hClosed, hY, fun _ ↦ rfl, hv, fun i ↦ ?_⟩
  rw [Scheme.IdealSheafData.comap_comp, ofPoint_ideal_comap_toFibre]
  exact ker_comap_eq_ker e.hom (p₀ i) (p i).val (hBack i)

end EtaleFundamentalGroups

namespace EtaleFundamentalGroups

universe u

/-- The proper fibre projection stays Cartesian when the common total
space is written as its product along the identity. -/
theorem relativeFibre_toIdentityProduct_isPullback
    {C B S Z : Scheme.{u}} (f : C ⟶ B) (s : S ⟶ B)
    (e : Z ≅ pullback f s) (q : Z ⟶ S) (hq : e.hom ≫ pullback.snd f s = q) :
    IsPullback (e.hom ≫ pullback.fst f s ≫ inv (pullback.fst f (𝟙 B)))
      q (pullback.snd f (𝟙 B)) s := by
  let π₀ := pullback.fst f (𝟙 B)
  have hf : inv π₀ ≫ pullback.snd f (𝟙 B) = f := by
    rw [IsIso.inv_comp_eq]
    simpa only [Category.comp_id] using (pullback.condition (f := f) (g := 𝟙 B)).symm
  exact (IsPullback.of_hasPullback f s).of_iso
    e.symm (asIso π₀).symm (Iso.refl _) (Iso.refl _)
    (by simp only [Iso.symm_hom, Iso.inv_hom_id_assoc]; rfl)
    (by rw [← hq, Iso.symm_hom, Iso.inv_hom_id_assoc, Iso.refl_hom, Category.comp_id])
    (by change f ≫ 𝟙 B = inv π₀ ≫ pullback.snd f (𝟙 B); rw [Category.comp_id, hf])
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])

/-- The open complement avoids the actual graph Cartier support of each
enumerated mark in the identity product. -/
theorem markedOpen_avoids_relativeCartierSupport
    {C U B : Scheme.{u}} (f : C ⟶ B) [IsSeparated f] (j : U ⟶ C)
    (m : B ⟶ C) (hm : m ≫ f = 𝟙 B) (hAvoid : ∀ x : U, j x ∉ Set.range m) :
    ∀ x : U, (j ≫ inv (pullback.fst f (𝟙 B))) x ∉ (RelEffCartierDiv.ofPoint f m hm).I.support := by
  intro x hx
  let γ := graphOver f m hm
  let π₀ := pullback.fst f (𝟙 B)
  have hclosed := γ.isClosedEmbedding.isClosed_range
  have hr : (j ≫ inv π₀) x ∈ Set.range γ := by
    rw [RelEffCartierDiv.ofPoint_I] at hx
    change (j ≫ inv π₀) x ∈ (γ.ker.support : Set (pullback f (𝟙 B) : Scheme)) at hx
    rw [Scheme.Hom.support_ker, hclosed.closure_eq] at hx
    exact hx
  obtain ⟨b, hb⟩ := hr
  apply hAvoid x
  refine ⟨b, ?_⟩
  have hγ : γ ≫ π₀ = m := graphOver_fst f m hm
  have hj : (j ≫ inv π₀) ≫ π₀ = j := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact (congrArg (fun a : B ⟶ C => a b) hγ).symm.trans
    ((congrArg π₀ hb).trans (congrArg (fun a : U ⟶ C => a x) hj))

end EtaleFundamentalGroups
