/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.Tactic.Ext
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.RelativeSectionTwist
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.ChartSections
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover
public import Nyll.SchemeTheory.Sheaves.IdealSheafDataReducedSubschemeVanishingIdealLeKer
public import Nyll.SchemeTheory.Affine.FiniteSchemeAlgebra
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.SectionIdeal
public import Mathlib.AlgebraicGeometry.Artinian

/-! # Specialization of a marked ideal and an étale block -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra SchemeTheory.Affine.FiniteScheme

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

open RelPicard Scheme.IdealSheafData

/-- Distinct sections over a field have coprime ideals on every affine open. -/
private theorem coprimeSections {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsSeparated p]
    (a b : Spec (.of k) ⟶ X) (ha : a ≫ p = 𝟙 _) (hb : b ≫ p = 𝟙 _) (ne : a ≠ b)
    (U : X.affineOpens) : IsCoprime (a.ker.ideal U) (b.ker.ideal U) := by
  have : IsClosedImmersion a := isClosedImmersion_of_comp_eq_id p a ha
  have : IsClosedImmersion b := isClosedImmersion_of_comp_eq_id p b hb
  have top : a.ker ⊔ b.ker = ⊤ := by
    apply (support_eq_bot_iff _).mp
    rw [support_sup]
    apply bot_unique
    intro z hz
    have mem : z ∈ Set.range a := by
      rw [← a.isClosedEmbedding.isClosed_range.closure_eq, ← Scheme.Hom.support_ker]
      exact hz.1
    obtain ⟨t, rfl⟩ := mem
    have le : b.ker ≤ a.ker := b.ker.le_ker_of_range_subset_support a (by
      rintro _ ⟨u, rfl⟩
      rw [Subsingleton.elim u t]
      exact hz.2)
    have fac := IsClosedImmersion.lift_fac b a le
    have identity : IsClosedImmersion.lift b a le = 𝟙 _ := by
      simpa only [Category.assoc, hb, Category.comp_id, ha] using congrArg (· ≫ p) fac
    rw [identity, Category.id_comp] at fac
    exact (ne fac.symm).elim
  exact Ideal.isCoprime_iff_sup_eq.mpr (congrArg (fun I : X.IdealSheafData => I.ideal U) top)

/-- For a reduced closed image, pointwise coverage gives one inclusion and
pairwise comaximality gives the reverse inclusion. -/
private theorem productOfSections {k : Type u} [Field k] {X Z : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsSeparated p] (j : Z ⟶ X) [IsReduced Z]
    {d : ℕ} (q : Fin d → {u : Spec (.of k) ⟶ X // u ≫ p = 𝟙 _})
    (inj : Function.Injective (fun i => (q i).val))
    (through : ∀ i, ∃ a, a ≫ j = (q i).val)
    (cover : ∀ z : Z, ∃ i, j z ∈ Set.range (q i).val) :
    j.ker = ∏ i, (q i).val.ker := by
  apply le_antisymm
  · apply Scheme.IdealSheafData.le_def.mpr
    intro U
    change j.ker.ideal U ≤ evaluateIdeal U (∏ i, (q i).val.ker)
    rw [map_prod]
    refine le_trans ?_ (Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s := Finset.univ) (J := fun i => (q i).val.ker.ideal U)
      (fun i _ l _ h => coprimeSections p _ _ (q i).property (q l).property (inj.ne h) U)).ge
    refine le_iInf fun i => le_iInf fun _ => ?_
    obtain ⟨a, ha⟩ := through i
    rw [← ha]
    exact Scheme.IdealSheafData.le_def.mp (a.le_ker_comp j) U
  · apply le_ker_of_range_subset_support
    rintro _ ⟨z, rfl⟩
    obtain ⟨i, hit⟩ := cover z
    have le : (∏ l, (q l).val.ker) ≤ (q i).val.ker := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      exact mul_le_of_le_one_left bot_le le_top
    apply support_antitone le
    change j z ∈ ((q i).val.ker.support : Set X)
    rw [Scheme.Hom.support_ker]
    exact subset_closure hit

theorem nonempty_lineBundle_pullbackAlong_iso_invModule_pow_ker_mul_pow_prod_ker
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {ρ : ℕ} (E : RelEffCartierDiv c ρ (𝟙 (Spec (CommRingCat.of R))))
    (r r' d : ℕ) {W : Scheme.{u}} (w : W ⟶ pullback c (𝟙 (Spec (CommRingCat.of R))))
      [IsClosedImmersion w]
    [IsFinite (w ≫ pullback.snd c (𝟙 _))] [Flat (w ≫ pullback.snd c (𝟙 _))] [Etale (w ≫
      pullback.snd c (𝟙 _))]
    (hEI : E.I = (sectionIdeal c ε (𝟙 _)) ^ r * w.ker ^ r')
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of R))
    (q : Fin d → {p : Spec (CommRingCat.of Ω) ⟶ pullback c s // p ≫ pullback.snd c s = 𝟙 _})
    (hqinj : Function.Injective (fun m => (q m).val))
    (hqW : ∀ m, ∃ y : Spec (CommRingCat.of Ω) ⟶ W,
      (q m).val ≫ mapOnProdOver c s (Category.comp_id s)
      = y ≫ w)
    (hqall : ∀ y : Spec (CommRingCat.of Ω) ⟶ W, y ≫ w ≫ pullback.snd c (𝟙 _) = s →
      ∃ m, (q m).val ≫ mapOnProdOver c s (Category.comp_id s) = y ≫ w)
    (pε : {p : Spec (CommRingCat.of Ω) ⟶ pullback c s // p ≫ pullback.snd c s = 𝟙 _})
    (hpε : pε.val ≫ pullback.fst c s = s ≫ ε.val) :
    Nonempty ((E.pullbackAlong s (Category.comp_id s)).lineBundle ≅
      ((pε.val.ker) ^ r * (∏ m, (q m).val.ker) ^ r').invModule) := by
  let F := mapOnProdOver c s (Category.comp_id s)
  let j := pullback.fst F w
  let p := pullback.snd c s
  let b := pullback.snd c (𝟙 (Spec (.of R)))
  have square : IsPullback (pullback.snd F w) (j ≫ p) (w ≫ b) s :=
    (IsPullback.of_hasPullback F w).flip.paste_vert (isPullback_mapOnProdOver c s
      (Category.comp_id s))
  have : IsFinite (j ≫ p) := MorphismProperty.of_isPullback (P := @IsFinite) square inferInstance
  have : Etale (j ≫ p) := MorphismProperty.of_isPullback (P := @Etale) square inferInstance
  have : IsReduced (pullback F w) :=
    isReduced_of_smooth_of_isReduced (j ≫ p)
  have : IsArtinianRing (coordinateAlgebra (j ≫ p)) :=
    IsArtinianRing.of_finite Ω (coordinateAlgebra (j ≫ p))
  have : DiscreteTopology ↥(pullback F w) := (coordinateIso (j ≫ p)).inv.homeomorph.discreteTopology
  have block : w.ker.comap F = ∏ i, (q i).val.ker := by
    rw [← ker_fst_of_isClosedImmersion]
    refine productOfSections p j q hqinj ?_ ?_
    · intro i
      obtain ⟨y, eq⟩ := hqW i
      exact ⟨pullback.lift _ _ eq, pullback.lift_fst _ _ _⟩
    · intro z
      let a := pointOfClosedPoint (j ≫ p) z (isClosed_discrete _)
      have hOver : a ≫ j ≫ p = 𝟙 _ := pointOfClosedPoint_comp _ _ _
      obtain ⟨i, eq⟩ := hqall (a ≫ pullback.snd F w) (by
        rw [Category.assoc, square.w, ← Category.assoc, hOver, Category.id_comp])
      have same : (q i).val = a ≫ j := by
        apply (isPullback_mapOnProdOver c s (Category.comp_id s)).hom_ext
        · change (q i).val ≫ F = (a ≫ pullback.fst F w) ≫ F
          rw [eq, Category.assoc, Category.assoc, pullback.condition]
        · exact (q i).property.trans ((Category.assoc _ _ _).trans hOver).symm
      refine ⟨i, IsLocalRing.closedPoint Ω, ?_⟩
      rw [same]
      exact congrArg j (pointOfClosedPoint_apply _ _ _ _)
  have marked : (sectionIdeal c ε (𝟙 _)).comap F = pε.val.ker := by
    have eq : rigSection c s ε = pε.val :=
      pullback.hom_ext ((pullback.lift_fst _ _ _).trans hpε.symm)
        ((pullback.lift_snd _ _ _).trans pε.property.symm)
    exact (sectionIdeal_comap c ε (⟨s, Category.comp_id s⟩ : SchemeHomOver s (𝟙 _))).trans
      (congrArg Scheme.Hom.ker eq)
  refine ⟨eqToIso ?_⟩
  change (E.I.comap F).invModule = _
  rw [hEI, Stacks.IdealSheaf.comap_mul, Stacks.IdealSheaf.comap_pow, Stacks.IdealSheaf.comap_pow,
    marked, block]

end AlgebraicGeometry.RelEffCartierDiv
