/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.SplittingCover
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.IEqProdKerGraph
public import Nyll.AlgebraicCurves.Geometry.Schemes.BaseChange.ProdKerGraphComapMapOnProdOver
public import Nyll.SchemeTheory.CategoryTheory.MorphismPropertyWidePullbackBase
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.RelEffCartierDivFunctor

/-! # Ordering a family of divisors and the relation between two orderings -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

section Evaluation

variable {𝒞 S T : Scheme.{u}} {f : 𝒞 ⟶ S} {r : ℕ} {g : T ⟶ S}
    {E : RelEffCartierDiv f r (fibrePowOver.toBase f r)}

theorem evaluateFamily_comp {W Z : Scheme.{u}} (D : RelEffCartierDiv f r g)
    (a : W ⟶ Z) (b : Z ⟶ T) :
    D.evaluateFamily (a ≫ b) = (functor f r).map a.op (D.evaluateFamily b) := by
  unfold evaluateFamily
  rw [op_comp, CategoryTheory.Functor.map_comp]
  rfl

/-- Equality with a tuple in the total functor tests the corresponding product of ideals. -/
theorem evaluation_eq_tuple_iff [IsSeparated f] (D : RelEffCartierDiv f r g)
    (hE : E.I = fibrePowOver.tautIdeal f r) {W : Scheme.{u}} (u : W ⟶ T)
    (v : W ⟶ fibrePowOver f r) (hv : v ≫ fibrePowOver.toBase f r = u ≫ g) :
    D.evaluateFamily u = E.evaluateFamily v ↔
      (D.pullbackAlong u rfl).I = prodKerGraph f (g := u ≫ g)
        (fun i => v ≫ fibrePowOver.proj f r i)
        (fun i => by rw [Category.assoc, fibrePowOver.proj_comp, hv]) := by
  have product : (E.pullbackAlong v hv).I = prodKerGraph f (g := u ≫ g)
      (fun i => v ≫ fibrePowOver.proj f r i)
      (fun i => by rw [Category.assoc, fibrePowOver.proj_comp, hv]) := by
    change E.I.comap (mapOnProdOver f v hv) = _
    rw [hE, fibrePowOver.tautIdeal, prodKerGraph_comap_mapOnProdOver]
  rw [← product, eq_comm]
  change E.evaluateFamily v = ⟨u ≫ g, D.pullbackAlong u rfl⟩ ↔ _
  rw [evaluateFamily_eq_iff]
  exact ⟨fun ⟨_, e⟩ => Eq.symm e, fun e => ⟨hv, e.symm⟩⟩

theorem evaluateFamily_of_tautIdeal [IsSeparated f] (hE : E.I = fibrePowOver.tautIdeal f r)
    (u v : T ⟶ fibrePowOver f r) (huv : u ≫ fibrePowOver.toBase f r = v ≫ fibrePowOver.toBase f r) :
    E.evaluateFamily u = E.evaluateFamily v ↔
      SameDivisor f (g := u ≫ fibrePowOver.toBase f r)
        (fun i => u ≫ fibrePowOver.proj f r i)
        (fun i => by rw [Category.assoc, fibrePowOver.proj_comp])
        (fun i => v ≫ fibrePowOver.proj f r i)
        (fun i => by rw [Category.assoc, fibrePowOver.proj_comp, huv]) := by
  rw [evaluation_eq_tuple_iff E hE u v huv.symm, SameDivisor.iff,
    (evaluation_eq_tuple_iff E hE u u rfl).mp rfl]

/-- The ordering cover represents the fibre product of the classifying maps of D and E. -/
theorem exists_orderingCover [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (D : RelEffCartierDiv f r g) (hE : E.I = fibrePowOver.tautIdeal f r) :
    ∃ (P : Scheme.{u}) (p : P ⟶ T) (t : P ⟶ fibrePowOver f r),
      IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
      (∀ x, p.finrank x = r.factorial) ∧ D.evaluateFamily p = E.evaluateFamily t ∧
      ∀ ⦃W : Scheme.{u}⦄ (u : W ⟶ T) (v : W ⟶ fibrePowOver f r),
        D.evaluateFamily u = E.evaluateFamily v → ∃! a : W ⟶ P, a ≫ p = u ∧ a ≫ t = v := by
  obtain ⟨P, base, p, hp, b, hb, fin, flat, fp, surj, rank, split, lifts⟩ := D.exists_split
  subst base
  let t : P ⟶ fibrePowOver f r := WidePullback.lift (p ≫ g) b hb
  have coord (i : Fin r) : t ≫ fibrePowOver.proj f r i = b i := WidePullback.lift_π _ _ _ _ _
  have ht : t ≫ fibrePowOver.toBase f r = p ≫ g := WidePullback.lift_base _ _ _ _
  refine ⟨P, p, t, fin, flat, fp, surj, rank, (evaluation_eq_tuple_iff D hE p t ht).mpr ?_, ?_⟩
  · rw [split, prodKerGraph_eq_prod, prodKerGraph_eq_prod]
    apply Finset.prod_congr rfl
    intro i _
    apply congrArg Scheme.Hom.ker
    apply pullback.hom_ext
    · rw [graphOver_fst, graphOver_fst, coord]
    · rw [graphOver_snd, graphOver_snd]
  intro W u v ev
  have hv : v ≫ fibrePowOver.toBase f r = u ≫ g := congrArg Sigma.fst ev.symm
  obtain ⟨a, ⟨ap, ab⟩, uniq⟩ :=
    lifts (u ≫ g) u rfl _ _ ((evaluation_eq_tuple_iff D hE u v hv).mp ev)
  refine ⟨a, ⟨ap, ?_⟩, ?_⟩
  · apply WidePullback.hom_ext
    · intro i
      rw [Category.assoc, coord, ab]
    · rw [Category.assoc, ht, ← Category.assoc, ap, hv]
  · rintro c ⟨cp, ct⟩
    apply uniq c
    refine ⟨cp, fun i => ?_⟩
    rw [← coord, ← Category.assoc, ct]

end Evaluation

theorem exists_sameDivisorScheme
    {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) [IsSeparated f] [SmoothOfRelativeDimension 1 f] (r : ℕ) :
    ∃ (R : Scheme.{u}) (s t : R ⟶ fibrePowOver f r)
      (hst : s ≫ fibrePowOver.toBase f r = t ≫ fibrePowOver.toBase f r),
      IsClosedImmersion (pullback.lift s t hst) ∧
      (IsFinite s ∧ Flat s ∧ LocallyOfFinitePresentation s ∧ Surjective s ∧
        ∀ x, s.finrank x = r.factorial) ∧
      (IsFinite t ∧ Flat t ∧ LocallyOfFinitePresentation t ∧ Surjective t ∧
        ∀ x, t.finrank x = r.factorial) ∧
      ∀ ⦃T' : Scheme.{u}⦄ (u v : T' ⟶ fibrePowOver f r)
        (huv : u ≫ fibrePowOver.toBase f r = v ≫ fibrePowOver.toBase f r),
        (∃ w : T' ⟶ R, w ≫ s = u ∧ w ≫ t = v) ↔
          SameDivisor f (g := u ≫ fibrePowOver.toBase f r)
            (fun i => u ≫ fibrePowOver.proj f r i)
            (fun i => by rw [Category.assoc, fibrePowOver.proj_comp])
            (fun i => v ≫ fibrePowOver.proj f r i)
            (fun i => by rw [Category.assoc, fibrePowOver.proj_comp, huv]) := by
  obtain ⟨E, hE⟩ := exists_I_eq_prodKerGraph (fibrePowOver.proj f r) (fibrePowOver.proj_comp f r)
  obtain ⟨R, s, t, fin, flat, fp, surj, rank, eq, lifts⟩ := exists_orderingCover E (E := E) hE
  have hst : s ≫ fibrePowOver.toBase f r = t ≫ fibrePowOver.toBase f r := congrArg Sigma.fst eq
  have compatible {W : Scheme.{u}} (w : W ⟶ R) :
      E.evaluateFamily (w ≫ s) = E.evaluateFamily (w ≫ t) := by
    rw [evaluateFamily_comp, evaluateFamily_comp, eq]
  have joint {W : Scheme.{u}} {a b : W ⟶ R} (l : a ≫ s = b ≫ s) (h : a ≫ t = b ≫ t) : a = b :=
    (lifts _ _ (compatible b)).unique (y₁ := a) (y₂ := b) ⟨l, h⟩ ⟨rfl, rfl⟩
  have : IsSeparated (fibrePowOver.toBase f r) :=
    MorphismProperty.widePullback_base (P := @IsSeparated) (fun _ : Fin r => 𝒞)
      (fun _ => f) (fun _ => inferInstance)
  have mono : Mono (pullback.lift s t hst) := by
    constructor
    intro W a b h
    apply joint
    · simpa only [Category.assoc, pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) h
    · simpa only [Category.assoc, pullback.lift_snd] using congrArg (· ≫ pullback.snd _ _) h
  have finite : IsFinite (pullback.lift s t hst) := by
    have : IsFinite (pullback.lift s t hst ≫ pullback.fst _ _) := by rw [pullback.lift_fst]; exact
      fin
    exact IsFinite.of_comp _ (pullback.fst _ _)
  obtain ⟨swap, ⟨left, right⟩, _⟩ := lifts t s eq.symm
  have invol : swap ≫ swap = 𝟙 R :=
    joint (by rw [Category.assoc, left, right, Category.id_comp])
      (by rw [Category.assoc, right, left, Category.id_comp])
  have : IsIso swap := ⟨⟨swap, invol, invol⟩⟩
  refine ⟨R, s, t, hst, (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨finite, mono⟩,
    ⟨fin, flat, fp, surj, rank⟩, ?_, ?_⟩
  · rw [← left]
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
      fun x => (congrFun (Scheme.Hom.finrank_comp_left_of_isIso swap s) x).trans (rank x)⟩
  · intro W u v huv
    rw [← evaluateFamily_of_tautIdeal (E := E) hE u v huv]
    refine ⟨?_, fun h => (lifts u v h).exists⟩
    rintro ⟨w, rfl, rfl⟩
    exact compatible w

end AlgebraicGeometry.RelEffCartierDiv
