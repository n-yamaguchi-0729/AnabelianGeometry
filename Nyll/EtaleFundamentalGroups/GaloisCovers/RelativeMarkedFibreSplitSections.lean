/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.RelativeMarkedFibreBoundary

/-! # Split boundary sections on the original relative fibre -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NeronModelInfra AlgebraicCurve
open AlgebraicGeometry.RelEffCartierDiv

namespace EtaleFundamentalGroups

universe u v

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- Each geometric boundary place identifies the original marked section over
its coefficient field, together with the actual base-changed rational point. -/
theorem relativeMarkedFibre_splitBoundarySections
    {E K : Type u} [Field E] [Field K] [IsAlgClosed K] [Algebra E K]
    {F : Type v} [Field F] [Algebra K F]
    {C U : Scheme.{u}} (c : C ⟶ Spec (.of E)) (i : U ⟶ C)
    {I : Type*} (m : I → (Spec (.of E) ⟶ C)) (hm : ∀ k, m k ≫ c = 𝟙 _)
    (hDistinct : ∀ k l, k ≠ l → Disjoint (Set.range (m k)) (Set.range (m l)))
    (hRange : (Set.range i)ᶜ = ⋃ k, Set.range (m k))
    (M : CurveModel K F) (e : M.C ≅ pullback c (Spec.algebraMap E K))
    (he : e.hom ≫ pullback.snd c (Spec.algebraMap E K) = M.toBase)
    (j : pullback (Spec.algebraMap E K) (i ≫ c) ⟶ M.C)
    (hproj : j ≫ e.hom ≫ pullback.fst c (Spec.algebraMap E K) =
      pullback.snd (Spec.algebraMap E K) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (Spec.algebraMap E K) (i ≫ c))
    (p : M.openBoundaryPlaces j) :
    ∃ (mark : SchemeHomOver (𝟙 (Spec (.of E))) c)
      (x : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase),
      M.pointEquivPlace x = p.val ∧
      x.val ≫ e.hom ≫ pullback.fst c (Spec.algebraMap E K) = Spec.algebraMap E K ≫ mark.val := by
  let b := Spec.algebraMap E K
  let p₀ (k : I) := markedSectionOnFibre c (m k) (hm k) b
  let x (k : I) : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase :=
    ⟨p₀ k ≫ e.inv, by
      rw [Category.assoc, ← he, Iso.inv_hom_id_assoc]
      exact pullback.lift_snd _ _ _⟩
  have hBack (k : I) : (x k).val ≫ e.hom = p₀ k := by
    change (p₀ k ≫ e.inv) ≫ e.hom = p₀ k
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  let y := M.placeEquiv.symm p.val
  have hNot : e.hom y.val ∉ Set.range (j ≫ e.hom) := by
    rintro ⟨z, hz⟩
    apply p.property
    exact ⟨z, e.hom.injective hz⟩
  have h₁ : (j ≫ e.hom) ≫ pullback.fst c b = pullback.snd b (i ≫ c) ≫ i :=
    (Category.assoc _ _ _).trans hproj
  have h₂ : (j ≫ e.hom) ≫ pullback.snd c b = pullback.fst b (i ≫ c) :=
    (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) he).trans hbase)
  obtain ⟨_, hBoundary⟩ := relativeFibreOpen_complement_eq_markedPoints
    c i m hm hDistinct hRange b (j ≫ e.hom) h₁ h₂
  have hy : e.hom y.val ∈ Set.range (fun k => p₀ k (IsLocalRing.closedPoint K)) :=
    hBoundary.symm ▸ hNot
  obtain ⟨k, hk⟩ := hy
  refine ⟨⟨m k, hm k⟩, x k, ?_, ?_⟩
  · have hPoint : pointEquivClosedPoint M.toBase (x k) = y := by
      apply Subtype.ext
      apply e.hom.injective
      change e.hom ((x k).val (IsLocalRing.closedPoint K)) = e.hom y.val
      exact (congrArg (fun z : Spec (.of K) ⟶ pullback c b => z (IsLocalRing.closedPoint K))
        (hBack k)).trans hk
    rw [M.pointEquivPlace_apply, hPoint]
    exact M.placeEquiv.apply_symm_apply p.val
  · rw [← Category.assoc, hBack]
    exact pullback.lift_fst _ _ _

end EtaleFundamentalGroups
