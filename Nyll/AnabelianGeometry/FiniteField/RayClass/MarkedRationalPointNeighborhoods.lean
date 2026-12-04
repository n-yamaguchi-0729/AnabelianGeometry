/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.OpenCurves.TameFirstCoverH1
public import Nyll.AnabelianGeometry.FiniteField.OpenCurves.TameFirstCoverCompactification
public import Nyll.AnabelianGeometry.FiniteField.OpenCurves.TameFirstCoverGeometry
public import Nyll.AnabelianGeometry.FiniteField.Frobenius.AffineOpenH1PointCount
public import Nyll.AnabelianGeometry.FiniteField.PointSections.InteriorSectionCriterion
public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionNeighborhoods
public import Nyll.AnabelianGeometry.FiniteField.RationalPointTower
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MarkedFullAbelianization
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FixedPointSections
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointArithmeticSection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGalois
public import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFieldExtensionConjugacy
public import Nyll.EtaleFundamentalGroups.GaloisCategories.Functoriality
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupDiagram
public import Nyll.EtaleFundamentalGroups.GaloisCovers.GenericPointBaseChange
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.RationalPointFrobenius
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.ArtinFrobeniusDetection
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.FundamentalGroup
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
public import Nyll.AlgebraicCurves.Models.Charts.ProperOpenAffine
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.Descent.FlatMorphisms
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.ProCGroups.Abelian.ArithmeticFirstAbelianization
public import Nyll.ProCGroups.Abelian.ArithmeticFirstQuotient
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.SigmaCoverFrobenius
public import Nyll.ProCGroups.Abelian.FirstCoverArithmeticKernel
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ClosedAndCosets
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Galois.Prorepresentability
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Compatible rational points in abelian open neighborhoods -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale AlgebraicCurve EtaleFundamentalGroups
open EtaleFundamentalGroups.Tame ProCGroups ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.FiniteField NeronModelInfra

namespace AnabelianGeometry.FiniteField

/-- A rational point section projects to its original arithmetic automorphism. -/
theorem rationalPointSection_arithmetic
    (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
    [IsSepClosure k κ] [IsSepClosed κ]
    {U : Scheme.{u}} [IsIntegral U] (f : U ⟶ Spec (.of k))
    (P : SchemeHomOver (𝟙 (Spec (.of k))) f)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
    (tP : fiber (ξ k κ ≫ P.val) ≅ fiber x) (σ : Gal(κ/k)) :
    arithmeticFundamentalGroupHom k κ f x
      (repointedFieldPointGaloisHom k κ P.val x tP σ) = σ := by
  have hP : P.val ≫ f = ξ k k := by
    change P.val ≫ f = Spec.map (𝟙 (CommRingCat.of k))
    rw [Spec.map_id]
    exact P.property
  have h := repointedFieldPointGaloisHom_arithmetic k k κ f P.val hP x tP σ
  have hself : σ.restrictScalars k = σ := by
    apply AlgEquiv.ext
    intro z
    rfl
  exact h.trans hself

/-- An actual rational point lifts to an actual abelian covering exactly when
its original point section has image in that covering subgroup. The reverse
implication descends a fixed fiber point; the forward implication uses
transitivity and removes the stabilizer conjugator only after applying the
given commutative quotient. -/
theorem rationalPoint_lifts_iff_abelian_section_mem
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
    [IsSepClosure k κ] [IsSepClosed κ]
    {U : Scheme.{u}} [IsIntegral U]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
    (P : Spec (.of k) ⟶ U)
    (tP : fiber (ξ k κ ≫ P) ≅ fiber x)
    {A : Type v} [CommGroup A] [TopologicalSpace A]
    (ρ : π₁ᵉᵗ(x) →ₜ* A) (H : OpenSubgroup A) :
    let N := H.comap ρ.toMonoidHom ρ.continuous_toFun
    let W : FiniteEtale U := openSubgroupCover (fiber x) N
    (∃ R : Spec (.of k) ⟶ W.left, R ≫ W.hom = P) ↔
      ∀ σ : Gal(κ/k), ρ (repointedFieldPointGaloisHom k κ P x tP σ) ∈ H := by
  intro N W
  let T : pullback P ⋙ fib k κ ≅ fiber x := pullbackFiberIso P (ξ k κ) ≪≫ tP
  let e := suppliedGaloisEquivFundamentalGroup k κ
  let w := openSubgroupCoverPoint (fiber x) N
  have hsection (σ : Gal(κ/k)) :
      autHomOfCompIso (pullback P) T (e σ) =
        repointedFieldPointGaloisHom k κ P x tP σ := by
    change (pullbackFiberIso P (ξ k κ) ≪≫ tP).conjAut _ =
      tP.conjAut ((pullbackFiberIso P (ξ k κ)).conjAut _)
    exact Iso.trans_conjAut (pullbackFiberIso P (ξ k κ)) tP _
  have hstabilizer (z : (fiber x).obj W) :
      MulAction.stabilizer (Aut (fib k κ))
          (transportedPointOfCompIso (pullback P) T W z) =
        (MulAction.stabilizer (Aut (fiber x)) z).comap
          (autHomOfCompIso (pullback P) T).toMonoidHom :=
    stabilizer_transportedPointOfCompIso (pullback P) T W z
  constructor
  · rintro ⟨R, hR⟩
    let r : Spec (.of k) ⟶ ((pullback P).obj W).left :=
      Limits.pullback.lift R (𝟙 _) (hR.trans (Category.id_comp P).symm)
    have hr : r ≫ ((pullback P).obj W).hom = 𝟙 _ :=
      Limits.pullback.lift_snd _ _ _
    obtain ⟨z₀, hz₀⟩ :=
      (exists_section_iff_exists_fiber_fixed (ξ k κ) ((pullback P).obj W)).mp ⟨r, hr⟩
    let z : (fiber x).obj W := (T.app W).hom z₀
    have hz : transportedPointOfCompIso (pullback P) T W z = z₀ := by
      change (T.app W).inv ((T.app W).hom z₀) = z₀
      exact FintypeCat.hom_inv_id_apply (T.app W) z₀
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Aut (fiber x)) w z
    intro σ
    have hfix : e σ ∈ MulAction.stabilizer (Aut (fib k κ))
        (transportedPointOfCompIso (pullback P) T W z) := by
      rw [hz]
      exact hz₀ (e σ)
    rw [hstabilizer] at hfix
    change autHomOfCompIso (pullback P) T (e σ) ∈
      MulAction.stabilizer (Aut (fiber x)) z at hfix
    rw [hsection, ← hg, MulAction.stabilizer_smul_eq_stabilizer_map_conj,
      openSubgroupCoverPoint_stabilizer] at hfix
    obtain ⟨a, ha, hga⟩ := hfix
    have hvalue : ρ (repointedFieldPointGaloisHom k κ P x tP σ) = ρ a := by
      rw [← hga]
      change ρ (g * a * g⁻¹) = ρ a
      rw [map_mul, map_mul, map_inv]
      exact mul_inv_cancel_comm (ρ g) (ρ a)
    rw [hvalue]
    exact ha
  · intro h
    let z := transportedPointOfCompIso (pullback P) T W w
    have hz : ∀ a : Aut (fib k κ), a • z = z := by
      intro a
      change a ∈ MulAction.stabilizer (Aut (fib k κ)) z
      rw [hstabilizer]
      change autHomOfCompIso (pullback P) T a ∈
        MulAction.stabilizer (Aut (fiber x)) w
      rw [← e.apply_symm_apply a, hsection, openSubgroupCoverPoint_stabilizer]
      exact h (e.symm a)
    obtain ⟨r, hr⟩ :=
      (exists_section_iff_exists_fiber_fixed (ξ k κ) ((pullback P).obj W)).mpr ⟨z, hz⟩
    refine ⟨r ≫ Limits.pullback.fst W.hom P, ?_⟩
    calc
      _ = r ≫ (Limits.pullback.fst W.hom P ≫ W.hom) := Category.assoc _ _ _
      _ = r ≫ (Limits.pullback.snd W.hom P ≫ P) :=
        congrArg (fun g => r ≫ g) Limits.pullback.condition
      _ = (r ≫ Limits.pullback.snd W.hom P) ≫ P := (Category.assoc _ _ _).symm
      _ = P := (congrArg (fun g => g ≫ P) hr).trans (Category.id_comp P)

/-- The same actual open-cover rational-point tower supplies a rational point
whose abelian point section equals the specified arithmetic section. The
arithmetic label identifies elements after the closed subgroup intersection. -/
theorem exists_rationalPoint_of_abelian_openNeighborhoods
    (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
    [IsSepClosure k κ] [IsSepClosed κ]
    {U : Scheme.{u}} [IsIntegral U] [IsNormalIntegral U]
    (f : U ⟶ Spec (.of k)) [QuasiCompact f] [LocallyOfFiniteType f]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
    {A : Type v} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (π : A →ₜ* TopologicalAbelianization Gal(κ/k))
    (s : ArithmeticSection π (⊤ : OpenSubgroup (TopologicalAbelianization Gal(κ/k))))
    (ρ : π₁ᵉᵗ(x) →ₜ* A)
    (hπ : ∀ g, π (ρ g) = TopologicalAbelianization.mk Gal(κ/k)
      (arithmeticFundamentalGroupHom k κ f x g))
    (hpoints : ∀ H : s.Neighborhood,
      Nonempty (SchemeHomOver (𝟙 (Spec (.of k)))
        ((s.openCoverDiagram f x ρ).obj H).hom)) :
    ∃ (Q : SchemeHomOver (𝟙 (Spec (.of k))) f)
      (tQ : fiber (ξ k κ ≫ Q.val) ≅ fiber x),
      ∀ σ : Gal(κ/k), ρ (repointedFieldPointGaloisHom k κ Q.val x tQ σ) =
        s.hom ⟨TopologicalAbelianization.mk Gal(κ/k) σ, trivial⟩ := by
  obtain ⟨a⟩ := (s.nonempty_openCoverPointTower_iff f x ρ).mpr hpoints
  let D : s.Neighborhood ⥤ FiniteEtale U := s.coverDiagram (fiber x) ρ
  let T : s.Neighborhood := ⟨⊤, le_top⟩
  let Q : SchemeHomOver (𝟙 (Spec (.of k))) f :=
    ⟨(a.val T).val ≫ (D.obj T).hom,
      (Category.assoc _ _ _).trans (a.val T).property⟩
  have hcompat := (rationalPointSystem_compatible_iff k
    (s.openCoverDiagram f x ρ) a.val).mp a.property
  have hlift (H : s.Neighborhood) : (a.val H).val ≫ (D.obj H).hom = Q.val := by
    have hHT : H ≤ T := show H.val ≤ (⊤ : OpenSubgroup A) from le_top
    let m := D.map (homOfLE hHT)
    have hm : m.left ≫ (D.obj T).hom = (D.obj H).hom := m.w
    have hp : (a.val H).val ≫ m.left = (a.val T).val := hcompat H T hHT
    calc
      (a.val H).val ≫ (D.obj H).hom =
          ((a.val H).val ≫ m.left) ≫ (D.obj T).hom := by
            exact (congrArg (fun g => (a.val H).val ≫ g) hm.symm).trans
              (Category.assoc _ _ _).symm
      _ = Q.val := congrArg (fun r => r ≫ (D.obj T).hom) hp
  obtain ⟨tQ⟩ := nonempty_fiber_iso (ξ k κ ≫ Q.val) x
  refine ⟨Q, tQ, ?_⟩
  intro σ
  let z := ρ (repointedFieldPointGaloisHom k κ Q.val x tQ σ)
  have hzH (H : s.Neighborhood) : z ∈ H.val :=
    (rationalPoint_lifts_iff_abelian_section_mem k κ x Q.val tQ ρ H.val).mp
      ⟨(a.val H).val, hlift H⟩ σ
  have : CompactSpace (⊤ : OpenSubgroup (TopologicalAbelianization Gal(κ/k))) :=
    isCompact_iff_compactSpace.mp (IsClosed.isCompact
      (⊤ : OpenSubgroup (TopologicalAbelianization Gal(κ/k))).isClosed)
  have hsclosed : IsClosed (s.hom.toMonoidHom.range : Set A) :=
    (isCompact_range s.hom.continuous_toFun).isClosed
  have hz : z ∈ s.hom.toMonoidHom.range := by
    change z ∈ (⟨s.hom.toMonoidHom.range, hsclosed⟩ : ClosedSubgroup A).toSubgroup
    rw [ProCGroups.ProC.closedSubgroup_eq_sInf_open]
    apply Subgroup.mem_sInf.mpr
    intro H hH
    exact hzH ⟨⟨H, hH.1⟩, hH.2⟩
  obtain ⟨g, hg⟩ := hz
  have hlabel : (g : TopologicalAbelianization Gal(κ/k)) =
      TopologicalAbelianization.mk Gal(κ/k) σ := by
    calc
      (g : TopologicalAbelianization Gal(κ/k)) = π (s.hom g) := (s.over g).symm
      _ = π z := congrArg π hg
      _ = TopologicalAbelianization.mk Gal(κ/k)
          (arithmeticFundamentalGroupHom k κ f x
            (repointedFieldPointGaloisHom k κ Q.val x tQ σ)) := hπ _
      _ = TopologicalAbelianization.mk Gal(κ/k) σ :=
        congrArg (TopologicalAbelianization.mk Gal(κ/k))
          (rationalPointSection_arithmetic k κ f Q x tQ σ)
  have hg' : g = ⟨TopologicalAbelianization.mk Gal(κ/k) σ, trivial⟩ :=
    Subtype.ext hlabel
  exact hg.symm.trans (congrArg s.hom hg')

/-- A nonempty omitted locus makes the original open affine. The proof uses
the literal geometric base change and faithfully flat affine descent. -/
theorem isAffine_of_nonempty_curve_boundary
    (k κ : Type u) [Field k] [Field κ] [IsAlgClosed κ] [Algebra k κ]
    {C U : Scheme.{u}} [IsIntegral C] [Nonempty U]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c]
    (j : U ⟶ C) [IsOpenImmersion j]
    (hboundary : ((Set.range j)ᶜ).Nonempty) : IsAffine U := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let b := Spec.algebraMap k κ
  have : Surjective b :=
    ⟨fun x => ⟨IsLocalRing.closedPoint κ, Subsingleton.elim _ x⟩⟩
  let Z := Limits.pullback c b
  let cκ : Z ⟶ Spec (.of κ) := Limits.pullback.snd c b
  have : IsIntegral Z := GeometricallyIntegral.isIntegral_of_subsingleton cκ
  let Y := Limits.pullback b (j ≫ c)
  have : Nonempty Y := by
    obtain ⟨x⟩ := (inferInstance : Nonempty U)
    obtain ⟨y, -⟩ := (Limits.pullback.snd b (j ≫ c)).surjective x
    exact ⟨y⟩
  let jκ : Y ⟶ Z := Limits.pullback.lift
    (Limits.pullback.snd b (j ≫ c) ≫ j) (Limits.pullback.fst b (j ≫ c))
    ((Category.assoc _ _ _).trans Limits.pullback.condition.symm)
  have hfst : jκ ≫ Limits.pullback.fst c b = Limits.pullback.snd b (j ≫ c) ≫ j :=
    Limits.pullback.lift_fst _ _ _
  have hsnd : jκ ≫ Limits.pullback.snd c b = Limits.pullback.fst b (j ≫ c) :=
    Limits.pullback.lift_snd _ _ _
  have hpull : IsPullback (jκ ≫ Limits.pullback.snd c b)
      (Limits.pullback.snd b (j ≫ c)) b (j ≫ c) := by
    rw [hsnd]
    exact IsPullback.of_hasPullback b (j ≫ c)
  have hsmall : IsPullback jκ (Limits.pullback.snd b (j ≫ c))
      (Limits.pullback.fst c b) j :=
    hpull.of_right hfst (IsPullback.of_hasPullback c b).flip
  have : IsOpenImmersion jκ := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := (show MorphismProperty Scheme.{u} from IsOpenImmersion)) hsmall.flip
    (inferInstance : IsOpenImmersion j)
  have hnotSurjective : ¬ Function.Surjective jκ := by
    obtain ⟨q, hq⟩ := hboundary
    obtain ⟨qκ, hqκ⟩ := (Limits.pullback.fst c b).surjective q
    intro hsurj
    obtain ⟨y, hy⟩ := hsurj qκ
    apply hq
    refine ⟨Limits.pullback.snd b (j ≫ c) y, ?_⟩
    exact (congrArg (fun t : Y ⟶ C => t y) hfst).symm.trans
      ((congrArg (Limits.pullback.fst c b) hy).trans hqκ)
  have : IsAffine Y :=
    isAffine_of_not_surjective_openImmersion_of_isAlgClosed cκ jκ hnotSurjective
  exact
    AbelianVarieties.NOSProofs.FpqcAffineness.AlgebraicGeometry.AffineDescent.isAffine_of_isPullback
    (CommRingCat.ofHom (algebraMap k κ)) (j ≫ c)
    (Limits.pullback.fst b (j ≫ c)) (Limits.pullback.snd b (j ≫ c))
    (IsPullback.of_hasPullback b (j ≫ c))

end AnabelianGeometry.FiniteField
