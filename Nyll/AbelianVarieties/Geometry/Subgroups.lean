/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.GroupScheme.OverFieldProperties.OpenImage

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.LimitMorphismAt.Dominant
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.Constructible
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Tactic.Set
public import Nyll.AbelianVarieties.Geometry.PartialActions.Maximality
public import Nyll.AbelianVarieties.Geometry.GroupLaw
public import Nyll.AbelianVarieties.Geometry.PartialActions.Basic
public import Nyll.AbelianVarieties.Geometry.RelativeDimension
public import Nyll.AbelianVarieties.Geometry.SubgroupClosure
public import Nyll.AbelianVarieties.NeronModels.Endomorphisms
public import Nyll.SchemeTheory.LocalGeometry.Dimension
public import Nyll.SchemeTheory.LocalGeometry.FormalNeighborhoods
public import Nyll.AbelianVarieties.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.GeometricallyConnectedIdentityComponent
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.AlgebraicCurves.Geometry.Schemes.LocalGeometry.IsIrreducibleTopologicalKrullDimAddOneLe
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced
public import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
public import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SmoothOfRelativeDimensionLeTopologicalKrullDim
public import Nyll.SchemeTheory.Morphisms.SmoothRelativeDimension
public import Nyll.SchemeTheory.Morphisms.SmoothDimensionCharts
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-!
# Closed subgroups, group-scheme images, and isotropy

Construct identity components and scheme-theoretic images of group homomorphisms,
prove closedness of their images, and obtain positive-dimensional isotropy groups.
Reduced subschemes and partial-action calculus use their existing owners.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry NeronModelInfra
open CategoryTheory.Limits hiding pair
open GoodReductionJacobian GoodReductionJacobian.RelativeGroupLaw TopologicalSpace Topology

universe u v w

namespace GoodReductionJacobian.RelativeGroupLaw

/-- A point factors through an open iff all its tests over the closed base
factor through the specified open of that fibre. For the reverse implication
one test suffices, namely the pullback along the fibre inclusion. -/
private theorem liftOnFibre_iff {R K : Type u} [CommRing R] [Field K] {B : Scheme.{u}}
    {g : B ⟶ Spec (.of R)} (ι : Spec (.of K) ⟶ Spec (.of R)) [IsClosedImmersion ι]
    {H : Scheme.{u}} (j : H ⟶ pullback g ι) [IsOpenImmersion j]
    (U : B.Opens) (fiber : pullback.fst g ι ⁻¹' (U : Set B) = Set.range j)
    (outside : (Set.range (pullback.fst g ι))ᶜ ⊆ (U : Set B))
    {T : Scheme.{u}} {t : T ⟶ Spec (.of R)} (x : SchemeHomOver t g) :
    (∃ z : SchemeHomOver t (U.ι ≫ g), ambientPoint U.ι z = x) ↔
    ∀ (Y : Scheme.{u}) (s : Y ⟶ Spec (.of K)) (u : Y ⟶ T) (hu : u ≫ t = s ≫ ι),
      ∃ y : SchemeHomOver s (j ≫ pullback.snd g ι),
        baseChangePointToBase ι (ambientPoint j y) = schemeHomOverComp u hu x := by
  constructor
  · rintro ⟨z, rfl⟩ Y s u hu
    let a := ambientPoint U.ι z
    let b := baseChangePointOfBase ι (t' := s) (schemeHomOverComp u hu a)
    have onBase : b.val ≫ pullback.fst g ι = u ≫ z.val ≫ U.ι :=
      congrArg Subtype.val (baseChangePointToBase_ofBase ι (t' := s)
        (schemeHomOverComp u hu a))
    have lands : Set.range b.val ⊆ Set.range j := by
      rw [← fiber]
      rintro _ ⟨w, rfl⟩
      change (b.val ≫ pullback.fst g ι) w ∈ U
      rw [onBase, ← SetLike.mem_coe, ← U.range_ι]
      exact ⟨_, rfl⟩
    let y : SchemeHomOver s (j ≫ pullback.snd g ι) :=
      ⟨IsOpenImmersion.lift j b.val lands, by rw [IsOpenImmersion.lift_fac_assoc]; exact b.property⟩
    have eq : ambientPoint j y = b := Subtype.ext (IsOpenImmersion.lift_fac _ _ _)
    exact ⟨y, (congrArg (baseChangePointToBase ι) eq).trans (baseChangePointToBase_ofBase ι _)⟩
  · intro test
    let p := pullback.fst g ι
    let u := pullback.fst x.val p
    let v := pullback.snd x.val p
    have square : u ≫ x.val = v ≫ p := pullback.condition
    have overBase : u ≫ t = (v ≫ pullback.snd g ι) ≫ ι := by
      refine (congrArg (u ≫ ·) x.property.symm).trans ?_
      rw [← Category.assoc, square, Category.assoc, Category.assoc]
      exact congrArg (v ≫ ·) pullback.condition
    obtain ⟨y, eq⟩ := test _ _ u overBase
    have factor : y.val ≫ j = v := by
      apply (cancel_mono p).mp
      exact (congrArg Subtype.val eq).trans square
    have lands : Set.range x.val ⊆ Set.range U.ι := by
      rw [U.range_ι]
      intro b hb
      by_cases h : b ∈ Set.range p
      · obtain ⟨c, rfl⟩ := h
        have hc : c ∈ Set.range v := by
          rw [show v = pullback.snd x.val p from rfl, Scheme.Pullback.range_snd]
          exact hb
        change c ∈ pullback.fst g ι ⁻¹' (U : Set B)
        rw [fiber]
        obtain ⟨w, rfl⟩ := hc
        rw [← factor]
        exact ⟨_, rfl⟩
      · exact outside h
    exact ⟨⟨IsOpenImmersion.lift U.ι x.val lands, by
      rw [IsOpenImmersion.lift_fac_assoc]; exact x.property⟩,
      Subtype.ext (IsOpenImmersion.lift_fac _ _ _)⟩

theorem
    exists_isOpenImmersion_preimage_range_eq_connectedComponent_of_isClosedImmersion
    {R : Type u} [CommRing R] {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)}
    [LocallyOfFiniteType g] [QuasiCompact g] (LB : RelativeGroupLaw R g)
    {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    [IsClosedImmersion ι] :
    ∃ (U : Scheme.{u}) (i : U ⟶ B) (LU : RelativeGroupLaw R (i ≫ g)),
      IsOpenImmersion i ∧
      Set.range i =
        (pullback.fst g ι ''
          (connectedComponent
            (((LB.baseChange ι).one (𝟙 (Spec (CommRingCat.of K)))).val
              (IsLocalRing.closedPoint K)))ᶜ)ᶜ ∧
      pullback.fst g ι ⁻¹' Set.range i =
        connectedComponent
          (((LB.baseChange ι).one (𝟙 (Spec (CommRingCat.of K)))).val (IsLocalRing.closedPoint K)) ∧
      (Set.range (pullback.fst g ι))ᶜ ⊆ Set.range i ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (i ≫ g)),
        NeronModelInfra.schemeHomOverComp (LU.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ g) g) =
          LB.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ g) g))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ g) g))) ∧
      (LB.IsCommutative → LU.IsCommutative) := by
  let p := pullback.fst g ι
  let q := pullback.snd g ι
  have : LocallyOfFiniteType (baseChangeStr ι g) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd g ι))
  have : QuasiCompact (baseChangeStr ι g) :=
    inferInstanceAs (QuasiCompact (pullback.snd g ι))
  obtain ⟨H, j, N, openJ, _, _, _, _, component, _, hom, _⟩ :=
    exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent K (LB.baseChange ι)
  let U : B.Opens := ⟨(p '' (Set.range j)ᶜ)ᶜ,
    ((p.isClosedMap _ j.isOpenEmbedding.isOpen_range.isClosed_compl)).isOpen_compl⟩
  have fiber : p ⁻¹' (U : Set B) = Set.range j := by
    change p ⁻¹' (p '' (Set.range j)ᶜ)ᶜ = _
    rw [Set.preimage_compl, Set.preimage_image_eq _ p.isClosedEmbedding.injective, compl_compl]
  have outside : (Set.range p)ᶜ ⊆ (U : Set B) := by
    rintro b hb ⟨c, _, eq⟩
    exact hb ⟨c, eq⟩
  have preserves : IsHom N (LB.baseChange ι) (⟨j, rfl⟩ : SchemeHomOver (j ≫ q) q) := hom
  have build : ∃ M : RelativeGroupLaw R (U.ι ≫ g), ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) x y,
      ambientPoint U.ι (M.mul t x y) = LB.mul t (ambientPoint U.ι x) (ambientPoint U.ι y) := by
    apply existsLawOnMono U.ι LB
    · intro T t x y
      apply (liftOnFibre_iff ι j U fiber outside _).mpr
      intro Y s u hu
      obtain ⟨a, ha⟩ := (liftOnFibre_iff ι j U fiber outside (ambientPoint U.ι x)).mp ⟨x,
        rfl⟩ Y s u hu
      obtain ⟨b, hb⟩ := (liftOnFibre_iff ι j U fiber outside (ambientPoint U.ι y)).mp ⟨y,
        rfl⟩ Y s u hu
      refine ⟨N.mul s a b, ?_⟩
      have eq : ambientPoint j (N.mul s a b) =
          (LB.baseChange ι).mul s (ambientPoint j a) (ambientPoint j b) := preserves s a b
      rw [eq, baseChangePointToBase_mul, ha, hb, LB.mul_natural]
    · intro T t
      apply (liftOnFibre_iff ι j U fiber outside _).mpr
      intro Y s u hu
      refine ⟨N.one s, ?_⟩
      have eq : ambientPoint j (N.one s) = (LB.baseChange ι).one s := preserves.one s
      rw [eq, baseChangePointToBase_one, LB.one_natural]
    · intro T t x
      apply (liftOnFibre_iff ι j U fiber outside _).mpr
      intro Y s u hu
      obtain ⟨a, ha⟩ := (liftOnFibre_iff ι j U fiber outside (ambientPoint U.ι x)).mp ⟨x,
        rfl⟩ Y s u hu
      refine ⟨N.inv s a, ?_⟩
      have eq : ambientPoint j (N.inv s a) =
          (LB.baseChange ι).inv s (ambientPoint j a) := preserves.inv s a
      rw [eq, baseChangePointToBase_inv, ha, LB.inv_natural]
  obtain ⟨M, compat⟩ := build
  refine ⟨(U : Scheme.{u}), U.ι, M, inferInstance, ?_, ?_, ?_, fun t x y => compat t x y, ?_⟩
  · rw [U.range_ι]
    exact congrArg (fun D : Set (Limits.pullback g ι : Scheme.{u}) => (p '' Dᶜ)ᶜ) component
  · rw [U.range_ι]
    exact fiber.trans component
  · rw [U.range_ι]
    exact outside
  · intro comm T t x y
    apply ambientPoint_injective U.ι t
    rw [compat, compat]
    exact comm t _ _

end GoodReductionJacobian.RelativeGroupLaw

section

namespace GoodReductionJacobian.RelativeGroupLaw

open AlgebraicGeometry.Scheme.IdealSheafData
open AbelianVarieties.NOSProofs.ClosedSubgroups.GoodReductionJacobian.RelativeGroupLaw
open ClosedSubmonoid
  (redSub redι redLift redLift_ι)

/-- Move a group law and its smoothness certificate to the structure
morphism given by composition with the target. -/
theorem homOnComposite {k : Type u} [Field k] {G X : Scheme.{u}}
    {f : G ⟶ Spec (.of k)} {p : X ⟶ Spec (.of k)} (L : RelativeGroupLaw k f)
    (j : SchemeHomOver p f) (D : RelativeGroupLaw k p) (h : IsHom D L j)
    (n : ℕ) (sm : SmoothOfRelativeDimension n p) :
    ∃ M : RelativeGroupLaw k (j.val ≫ f), SmoothOfRelativeDimension n (j.val ≫ f) ∧
      IsHom M L (⟨j.val, rfl⟩ : SchemeHomOver (j.val ≫ f) f) := by
  obtain ⟨j, rfl⟩ := j
  exact ⟨D, sm, h⟩

/-- A subgroup is determined by the three operations on universal points.
This formulation avoids choosing lifts compatible with arbitrary base changes. -/
private theorem lawFromOperations {R : Type u} [CommRing R] {G X : Scheme.{u}}
    {f : G ⟶ Spec (.of R)} (L : RelativeGroupLaw R f) (j : X ⟶ G) [Mono j]
    (unit : ∃ u : Spec (.of R) ⟶ X, u ≫ j = (L.one (𝟙 _)).val)
    (inverse : ∃ v : X ⟶ X, v ≫ j = (L.inv (j ≫ f) ⟨j, rfl⟩).val)
    (product : let p := j ≫ f
               let q := pullback.fst p p ≫ p
               ∃ m : pullback p p ⟶ X, m ≫ j =
                 (L.mul q (ambientPoint j (⟨pullback.fst p p, rfl⟩ : SchemeHomOver q p))
                   (ambientPoint j (⟨pullback.snd p p, pullback.condition.symm⟩ :
                     SchemeHomOver q p))).val) :
    ∃ M : RelativeGroupLaw R (j ≫ f),
      IsHom M L (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f) := by
  have lift {T : Scheme.{u}} {t : T ⟶ Spec (.of R)} (a : SchemeHomOver t f)
      (b : T ⟶ X) (eq : b ≫ j = a.val) :
      ∃ z : SchemeHomOver t (j ≫ f), ambientPoint j z = a :=
    ⟨⟨b, by rw [← Category.assoc, eq, a.property]⟩, Subtype.ext eq⟩
  apply existsLawOnMono j L
  · intro T t x y
    obtain ⟨m, eq⟩ := product
    let p := j ≫ f
    let q := pullback.fst p p ≫ p
    let a : SchemeHomOver q p := ⟨pullback.fst p p, rfl⟩
    let b : SchemeHomOver q p := ⟨pullback.snd p p, pullback.condition.symm⟩
    let r := pullback.lift x.val y.val (x.property.trans y.property.symm)
    have overBase : r ≫ q = t := by
      unfold q
      rw [← Category.assoc, pullback.lift_fst]
      exact x.property
    have h := L.mul_natural q t r overBase (ambientPoint j a) (ambientPoint j b)
    have e : schemeHomOverComp r overBase a = x := Subtype.ext (pullback.lift_fst _ _ _)
    have d : schemeHomOverComp r overBase b = y := Subtype.ext (pullback.lift_snd _ _ _)
    rw [← ambientPoint_natural, ← ambientPoint_natural, e, d] at h
    apply lift _ (r ≫ m)
    rw [Category.assoc, eq]
    exact congrArg Subtype.val h
  · intro T t
    obtain ⟨u, eq⟩ := unit
    apply lift _ (t ≫ u)
    rw [Category.assoc, eq]
    exact congrArg Subtype.val (L.one_natural (𝟙 _) t t (Category.comp_id t))
  · intro T t x
    obtain ⟨v, eq⟩ := inverse
    apply lift _ (x.val ≫ v)
    rw [Category.assoc, eq]
    exact congrArg Subtype.val (L.inv_natural (j ≫ f) t x.val x.property ⟨j, rfl⟩)

private theorem reductionLaw {k : Type u} [Field k] [PerfectField k]
    {G : Scheme.{u}} {f : G ⟶ Spec (.of k)} [LocallyOfFiniteType f]
    (L : RelativeGroupLaw k f) :
    let j := redι (⊤ : Closeds G)
    ∃ D : RelativeGroupLaw k (j ≫ f),
      IsHom D L (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f) := by
  let Z : Closeds G := ⊤
  let p := redι Z ≫ f
  have geo : GeometricallyReduced p := geometricallyReduced_of_isReduced p
  have loc : IsLocallyNoetherian (redSub Z) := LocallyOfFiniteType.isLocallyNoetherian p
  have factor {T : Scheme.{u}} [IsReduced T] (a : T ⟶ G) :
      ∃ b : T ⟶ redSub Z, b ≫ redι Z = a :=
    ⟨redLift Z a (Set.subset_univ _), redLift_ι Z a (Set.subset_univ _)⟩
  exact lawFromOperations L (redι Z) (factor _) (factor _) (factor _)

theorem
    exists_isClosedImmersion_smoothOfRelativeDimension_range_eq_connectedComponent_of_perfectField
    (k : Type u) [Field k] [PerfectField k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType f] [QuasiCompact f] (L : RelativeGroupLaw k f) :
    ∃ (G₀ : Scheme.{u}) (i : G₀ ⟶ G) (L₀ : RelativeGroupLaw k (i ≫ f)) (n : ℕ),
      IsClosedImmersion i ∧ IrreducibleSpace G₀ ∧ SmoothOfRelativeDimension n (i ≫ f) ∧
      GeometricallyIrreducible (i ≫ f) ∧
      IsOpen (Set.range i) ∧
      Set.range i =
        connectedComponent ((L.one (𝟙 (Spec (CommRingCat.of k)))).val (IsLocalRing.closedPoint k)) ∧
      topologicalKrullDim G₀ = n ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (L₀.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) ∧
      (L.IsCommutative → L₀.IsCommutative) ∧
      ∃ S : Set (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f), S.Finite ∧
        ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
          ∃ s ∈ S, ∃ a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f),
            x = L.mul (𝟙 (Spec (CommRingCat.of k))) s
              (NeronModelInfra.schemeHomOverComp a (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)) := by
  let Z : Closeds G := ⊤
  let j := redι Z
  let p := j ≫ f
  have factor {T : Scheme.{u}} [IsReduced T] (a : T ⟶ G) :
      ∃ b : T ⟶ redSub Z, b ≫ j = a :=
    ⟨redLift Z a (Set.subset_univ _), redLift_ι Z a (Set.subset_univ _)⟩
  have geo : GeometricallyReduced p := geometricallyReduced_of_isReduced p
  obtain ⟨D, incl⟩ := reductionLaw L
  have sm : Smooth p := smooth_of_geometricallyReduced_of_locallyOfFiniteType D
  obtain ⟨X, i, M, oi, ci, irr, gi, _, ri, _, prod, _, S, fin, cover⟩ :=
    exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent k D
  have sub : IsHom M D (⟨i, rfl⟩ : SchemeHomOver (i ≫ p) p) := prod
  obtain ⟨n, hn⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace (i ≫ p)
  have lifts (x : SchemeHomOver (𝟙 _) f) :
      ∃ a : SchemeHomOver (𝟙 _) p, ambientPoint j a = x := by
    obtain ⟨b, e⟩ := factor x.val
    exact ⟨⟨b, by unfold p; rw [← Category.assoc, e, x.property]⟩, Subtype.ext e⟩
  let m : SchemeHomOver (i ≫ p) f := NeronModelInfra.schemeHomOverComp
    (⟨i, rfl⟩ : SchemeHomOver (i ≫ p) p) ⟨j, rfl⟩
  obtain ⟨N, smooth, hom⟩ := homOnComposite L m M (sub.comp incl) n hn
  have surj : Set.range j = Set.univ := range_subschemeι_vanishingIdeal Z
  have home : IsHomeomorph j := isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨j.isClosedEmbedding.isEmbedding, Set.range_eq_univ.mp surj⟩
  refine ⟨X, i ≫ j, N, n, inferInstance, irr, smooth, ?_, ?_, ?_, ?_, hom, ?_, ?_⟩
  · rw [Category.assoc]
    exact gi
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact home.isOpenMap _ i.isOpenEmbedding.isOpen_range
  · let a := (D.one (𝟙 _)).val (IsLocalRing.closedPoint k)
    have e := (home.homeomorph j).image_connectedComponentIn (s := Set.univ)
      (x := a) (Set.mem_univ a)
    rw [Set.image_univ, connectedComponentIn_univ] at e
    change j '' connectedComponent a = connectedComponentIn (Set.range j) (j a) at e
    rw [surj, connectedComponentIn_univ] at e
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, ri, e]
    exact congrArg connectedComponent (congrArg
      (fun x : SchemeHomOver (𝟙 _) f => x.val (IsLocalRing.closedPoint k)) (incl.one (𝟙 _)))
  · exact le_antisymm (SmoothOfRelativeDimension.topologicalKrullDim_le (i ≫ p) n)
      (SmoothOfRelativeDimension.le_topologicalKrullDim (i ≫ p) n)
  · intro comm T t x y
    apply ambientPoint_injective (i ≫ j) t
    exact (hom t x y).trans ((comm t _ _).trans (hom t y x).symm)
  refine ⟨ambientPoint j '' S, fin.image _, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := lifts x
  obtain ⟨s, hs, y, eq⟩ := cover z
  refine ⟨ambientPoint j s, Set.mem_image_of_mem _ hs,
    ⟨y.val, by rw [Category.assoc]; exact y.property⟩, ?_⟩
  rw [eq]
  exact incl _ _ _

end GoodReductionJacobian.RelativeGroupLaw
end

section
namespace GoodReductionJacobian.RelativeGroupLaw

/-- Check factorization through the schematic image after a schematically
dominant map. This treats the inverse and the product by the same argument. -/
private theorem descendToImage {X Y A B : Scheme.{u}} (σ : X ⟶ Y) [QuasiCompact σ]
    (d : A ⟶ B) [IsSchemeTheoreticallyDominant d] (a : A ⟶ X) (b : B ⟶ Y)
    (eq : d ≫ b = a ≫ σ) : ∃ w : B ⟶ σ.image, w ≫ σ.imageι = b := by
  have bound : σ.ker ≤ b.ker := by
    have h : (d ≫ b).ker = b.ker := by
      rw [Scheme.Hom.ker_comp, (inferInstance : IsSchemeTheoreticallyDominant d).ker_eq_bot,
        Scheme.IdealSheafData.map_bot]
    rw [← h, eq, Scheme.Hom.ker_comp, ← Scheme.IdealSheafData.map_bot σ]
    exact Scheme.IdealSheafData.map_mono _ bot_le
  have le : σ.imageι.ker ≤ b.ker :=
    (Scheme.IdealSheafData.ker_subschemeι _).trans_le bound
  exact ⟨IsClosedImmersion.lift σ.imageι b le, IsClosedImmersion.lift_fac _ _ _⟩

/-- Replace the two factors independently. Each comparison is a base change
of the same dominant morphism along a flat projection. -/
private theorem doubleDominant {S X Y : Scheme.{u}} (g : X ⟶ S) [Flat g] (p : Y ⟶ S) [Flat p]
    (d : X ⟶ Y) [QuasiCompact d] [IsSchemeTheoreticallyDominant d] (eq : d ≫ p = g) :
    ∃ b : pullback g g ⟶ pullback p p, IsSchemeTheoreticallyDominant b ∧
      b ≫ pullback.fst p p = pullback.fst g g ≫ d ∧
      b ≫ pullback.snd p p = pullback.snd g g ≫ d := by
  have changeFactor {Z T U : Scheme.{u}} {s : Z ⟶ S} [Flat s]
      {l : T ⟶ X} {r : T ⟶ Z} {i : U ⟶ Y} {j : U ⟶ Z}
      (h : IsPullback l r g s) (k : IsPullback i j p s) :
      ∃ u : T ⟶ U, IsSchemeTheoreticallyDominant u ∧ u ≫ i = l ≫ d ∧ u ≫ j = r := by
    have pasted : IsPullback l r (d ≫ p) s := eq.symm ▸ h
    have : Flat i := MorphismProperty.of_isPullback (P := @Flat) k.flip (inferInstance : Flat s)
    exact ⟨_, IsSchemeTheoreticallyDominant.of_isPullback (IsPullback.of_bot' pasted k),
      k.lift_fst _ _ _, k.lift_snd _ _ _⟩
  obtain ⟨a, ha, left, right⟩ := changeFactor (IsPullback.of_hasPullback g g)
    (IsPullback.of_hasPullback p g)
  obtain ⟨b, hb, snd, fst⟩ := changeFactor (IsPullback.of_hasPullback p g).flip
    (IsPullback.of_hasPullback p p).flip
  refine ⟨a ≫ b, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, fst, left]
  · rw [Category.assoc, snd, ← Category.assoc, right]

theorem
    exists_relativeGroupLaw_image_of_homomorphism_of_flat
    {R : Type u} [CommRing R]
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    {X : Scheme.{u}} {g : X ⟶ Spec (CommRingCat.of R)} [Flat g] (LX : RelativeGroupLaw R g) (σ :
      SchemeHomOver g f)
    [QuasiCompact σ.val] [Flat (σ.val.imageι ≫ f)]
    (hσ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t g),
      NeronModelInfra.schemeHomOverComp (LX.mul t x y) σ =
        L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ)) :
    ∃ LB : RelativeGroupLaw R (σ.val.imageι ≫ f),
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (σ.val.imageι ≫
        f)),
        NeronModelInfra.schemeHomOverComp (LB.mul t x y) (⟨σ.val.imageι, rfl⟩ : SchemeHomOver
          (σ.val.imageι ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x ⟨σ.val.imageι, rfl⟩)
            (NeronModelInfra.schemeHomOverComp y ⟨σ.val.imageι, rfl⟩)) ∧
      ((∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f), L.mul t x
        y = L.mul t y x) →
        ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (σ.val.imageι ≫
          f)),
          LB.mul t x y = LB.mul t y x) := by
  let j := σ.val.imageι
  let p := j ≫ f
  let d := σ.val.toImage
  have fac : d ≫ j = σ.val := Scheme.Hom.toImage_imageι _
  have overBase : d ≫ p = g := by unfold p; rw [← Category.assoc, fac, σ.property]
  have hom : IsHom LX L σ := hσ
  obtain ⟨M, incl⟩ := lawFromOperations L j (by
    refine ⟨(LX.one (𝟙 _)).val ≫ d, ?_⟩
    rw [Category.assoc, fac]
    exact congrArg Subtype.val (hom.one _)) (by
    apply descendToImage σ.val d (LX.inv g (schemeHomOverId g)).val
    have h := L.inv_natural p g d overBase ⟨j, rfl⟩
    have e : schemeHomOverComp d overBase (⟨j, rfl⟩ : SchemeHomOver p f) = σ := Subtype.ext fac
    have hσid := (schemeHomOverComp_id_left σ).symm
    have hi := congrArg (L.inv g) (e.trans hσid)
    replace h := h.trans (hi.trans (hom.inv g (schemeHomOverId g)).symm)
    exact congrArg Subtype.val h) (by
    obtain ⟨b, dom, fst, snd⟩ := doubleDominant g p d overBase
    let q := pullback.fst p p ≫ p
    let t := pullback.fst g g ≫ g
    let a : SchemeHomOver t g := ⟨pullback.fst g g, rfl⟩
    let c : SchemeHomOver t g := ⟨pullback.snd g g, pullback.condition.symm⟩
    let u : SchemeHomOver q p := ⟨pullback.fst p p, rfl⟩
    let v : SchemeHomOver q p := ⟨pullback.snd p p, pullback.condition.symm⟩
    have eq : b ≫ q = t := by unfold q t; rw [← Category.assoc, fst, Category.assoc, overBase]
    have left : schemeHomOverComp b eq (ambientPoint j u) =
        NeronModelInfra.schemeHomOverComp a σ :=
      Subtype.ext (by
        change b ≫ pullback.fst p p ≫ j = pullback.fst g g ≫ σ.val
        rw [← Category.assoc, fst, Category.assoc, fac])
    have right : schemeHomOverComp b eq (ambientPoint j v) =
        NeronModelInfra.schemeHomOverComp c σ :=
      Subtype.ext (by
        change b ≫ pullback.snd p p ≫ j = pullback.snd g g ≫ σ.val
        rw [← Category.assoc, snd, Category.assoc, fac])
    have r := L.mul_natural q t b eq (ambientPoint j u) (ambientPoint j v)
    rw [left, right, ← hom.mul] at r
    exact descendToImage σ.val b (LX.mul t a c).val _ (congrArg Subtype.val r))
  refine ⟨M, incl, ?_⟩
  intro comm T t x y
  apply ambientPoint_injective j t
  exact (incl t x y).trans ((comm t _ _).trans (incl t y x).symm)

end GoodReductionJacobian.RelativeGroupLaw
end

section

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open AbelianVarieties.NOSProofs.TranslationAutomorphisms.Translations
open AbelianVarieties.NOSProofs.ClosedSubgroups.GoodReductionJacobian.RelativeGroupLaw
open ClosedSubmonoid
  (redSub redι redLift redLift_ι exists_clpt_eq)
open AlgebraicGeometry.Scheme.IdealSheafData

variable {k : Type u} [Field k] [IsAlgClosed k] {G H : Scheme.{u}}
  {f : G ⟶ Spec (.of k)} {g : H ⟶ Spec (.of k)}

omit [IsAlgClosed k] in
private theorem closedOfOpen (L : RelativeGroupLaw k f) (M : RelativeGroupLaw k g)
    (q : SchemeHomOver f g) (hom : IsHom L M q) (h : IsOpen (Set.range q.val)) :
    IsClosed (Set.range q.val) := by
  let := L.grpObjOverMk
  let := M.grpObjOverMk
  let m : Over.mk f ⟶ Over.mk g := Over.homMk q.val q.property
  have one (T : Over (Spec (.of k))) : (1 : T ⟶ Over.mk f) ≫ m = 1 := by
    apply (overHomEquivSchemeHomOver T g).injective
    rw [M.overHomEquivSchemeHomOver_one]
    exact (congrArg (fun a => NeronModelInfra.schemeHomOverComp a q)
      (L.overHomEquivSchemeHomOver_one T)).trans (hom.one _)
  have product (T : Over (Spec (.of k))) (a b : T ⟶ Over.mk f) :
      (a * b) ≫ m = (a ≫ m) * (b ≫ m) := by
    apply (overHomEquivSchemeHomOver T g).injective
    rw [M.overHomEquivSchemeHomOver_mul]
    exact (congrArg (fun x => NeronModelInfra.schemeHomOverComp x q)
      (L.overHomEquivSchemeHomOver_mul T a b)).trans (hom.mul _ _ _)
  have mon : IsMonHom m := by
    constructor
    · simpa only [Hom.one_def, toUnit_unit, Category.id_comp] using one (𝟙_ (Over (Spec (.of k))))
    · simpa only [Hom.mul_def, lift_fst_snd, Category.id_comp, lift_fst_comp_snd_comp] using
        product (Over.mk f ⊗ Over.mk f) (fst (Over.mk f) (Over.mk f)) (snd (Over.mk f) (Over.mk f))
  let a : Grp.mk (Over.mk f) ⟶ Grp.mk (Over.mk g) := Grp.homMk m
  exact isClosed_range_of_isOpen a h

/-- Translate the flat locus to each closed point of the source. -/
private theorem translateFlat [LocallyOfFiniteType f]
    (L : RelativeGroupLaw k f) (M : RelativeGroupLaw k g)
    (q : SchemeHomOver f g) (hom : IsHom L M q)
    (V : G.Opens) (ne : (V : Set G).Nonempty) (flat : Flat (V.ι ≫ q.val)) : Flat q.val := by
  have : JacobsonSpace G := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, hx, closed⟩ := nonempty_inter_closedPoints ne V.isOpen.isLocallyClosed
  obtain ⟨a, rfl⟩ := exists_clpt_eq f closed
  let W := fun b : SchemeHomOver (𝟙 _) f => (rtIso L b).hom ''ᵁ V
  have localProperty (P : MorphismProperty Scheme.{u})
      (Q : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop)
      [HasRingHomProperty P Q] : IsZariskiLocalAtSource P := inferInstance
  have : IsZariskiLocalAtSource (@Flat : MorphismProperty Scheme.{u}) :=
    localProperty _ RingHom.Flat
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat) W
  · by_contra e
    have miss : ((↑(⨆ b, W b) : Set G)ᶜ).Nonempty :=
      Set.nonempty_compl.mpr (fun h => e (TopologicalSpace.Opens.ext h))
    obtain ⟨z, hz, cz⟩ := nonempty_inter_closedPoints miss
      (⨆ b, W b).isOpen.isClosed_compl.isLocallyClosed
    obtain ⟨c, rfl⟩ := exists_clpt_eq f cz
    let b := L.mul (𝟙 _) (L.inv (𝟙 _) a) c
    have unit : const b (𝟙 _) = b := Subtype.ext (Category.id_comp _)
    have action : a.val ≫ (rtIso L b).hom = c.val := by
      have h := comp_rt L b _ a
      rw [unit] at h
      unfold b at h
      rw [← L.mul_assoc, L.mul_inv_cancel, L.one_mul] at h
      exact h
    apply hz
    exact Opens.mem_iSup.mpr ⟨b, a.val (IsLocalRing.closedPoint k), hx,
      congrArg (fun u : Spec (.of k) ⟶ G => u (IsLocalRing.closedPoint k)) action⟩
  intro b
  let r := (rtIso L b).hom
  let c := NeronModelInfra.schemeHomOverComp b q
  let s := (rtIso M c).hom
  have commute : r ≫ q.val = q.val ≫ s := by
    have e := hom.mul f (schemeHomOverId f) (const b f)
    have fixed : NeronModelInfra.schemeHomOverComp (const b f) q = const c f :=
      Subtype.ext (Category.assoc _ _ _)
    rw [fixed, schemeHomOverComp_id_left] at e
    exact (congrArg Subtype.val e).trans (comp_rt M c _ q).symm
  have eq : (W b).ι ≫ q.val = (r.isoImage V).inv ≫ (V.ι ≫ q.val) ≫ s := by
    rw [Category.assoc, ← commute, ← Scheme.Hom.isoImage_inv_ι r V]
    simp only [Category.assoc]
  rw [eq]
  infer_instance

/-- The image of a reduced group carries the quotient topology. Dominance
makes the generic flat chart meet the source. The group structure makes the
resulting open image closed by Stacks Tag 047S. -/
private theorem faithfullyFlatImage [LocallyOfFiniteType f] [QuasiCompact f] [IsReduced G]
    [LocallyOfFiniteType g] (L : RelativeGroupLaw k f) (M : RelativeGroupLaw k g)
    (φ : SchemeHomOver f g) (hom : IsHom L M φ) :
    Flat φ.val.toImage ∧ Surjective φ.val.toImage := by
  have : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian G := {}
  let i := φ.val.imageι
  let p := i ≫ g
  let d : SchemeHomOver f p := ⟨φ.val.toImage, by
    unfold p i
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, φ.property]⟩
  obtain ⟨D, incl, _⟩ := exists_relativeGroupLaw_image_of_homomorphism_of_flat M L φ hom
  have hd : IsHom L D d := by
    have e {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} (a : SchemeHomOver t f) :
        ambientPoint i (NeronModelInfra.schemeHomOverComp a d) =
          NeronModelInfra.schemeHomOverComp a φ := by
      apply Subtype.ext
      change (a.val ≫ φ.val.toImage) ≫ φ.val.imageι = a.val ≫ φ.val
      rw [Category.assoc, Scheme.Hom.toImage_imageι]
    intro T t x y
    apply ambientPoint_injective i t
    rw [e, hom.mul]
    exact ((incl t _ _).trans (congrArg₂ (M.mul t) (e x) (e y))).symm
  have : IsReduced φ.val.image := IsSchemeTheoreticallyDominant.isReduced φ.val.toImage
  have : IsLocallyNoetherian φ.val.image := LocallyOfFiniteType.isLocallyNoetherian p
  have : Nonempty φ.val.image := ⟨(D.one (𝟙 _)).val (IsLocalRing.closedPoint k)⟩
  have : LocallyOfFiniteType (d.val ≫ p) := by rw [d.property]; infer_instance
  have : LocallyOfFiniteType d.val := locallyOfFiniteType_of_comp d.val p
  obtain ⟨U, ne, flat⟩ :=
    exists_nonempty_flat_preimage_iota_comp_of_isReduced_of_locallyOfFiniteType d.val
  have openMap : Flat d.val := translateFlat L D d hd (d.val ⁻¹ᵁ U)
    (d.val.denseRange.exists_mem_open U.isOpen ne) flat
  have closed := closedOfOpen L D d hd d.val.isOpenMap.isOpen_range
  exact ⟨openMap, ⟨Set.range_eq_univ.mp
    (closed.closure_eq.symm.trans d.val.denseRange.closure_range)⟩⟩

theorem
    isClosed_range_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k]
    {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType f] [QuasiCompact f]
    (L : RelativeGroupLaw k f)
    {H : Scheme.{u}} {g : H ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType g] [QuasiCompact g]
    (M : RelativeGroupLaw k g)
    (φ : SchemeHomOver f g)
    (hφ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) φ =
        M.mul t (NeronModelInfra.schemeHomOverComp x φ)
          (NeronModelInfra.schemeHomOverComp y φ)) :
    IsClosed (Set.range φ.val) := by
  let Z : Closeds G := ⊤
  let j := redι Z
  let p := j ≫ f
  obtain ⟨D, incl⟩ := reductionLaw L
  let q := NeronModelInfra.schemeHomOverComp (⟨j, rfl⟩ : SchemeHomOver p f) φ
  have h : IsHom L M φ := hφ
  obtain ⟨_, onto⟩ := faithfullyFlatImage D M q (incl.comp h)
  have eq : Set.range q.val = Set.range φ.val := by
    change Set.range (j ≫ φ.val) = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      show Set.range j = Set.univ from range_subschemeι_vanishingIdeal Z, Set.image_univ]
  rw [← eq, ← Scheme.Hom.toImage_imageι q.val, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp, q.val.toImage.surjective.range_eq, Set.image_univ]
  exact q.val.imageι.isClosedEmbedding.isClosed_range

end GoodReductionJacobian.RelativeGroupLaw
end

section
namespace GoodReductionJacobian.RelativeGroupLaw

theorem
    exists_isClosedImmersion_connectedSpace_lt_of_range_ne_univ
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (g : ℕ) [SmoothOfRelativeDimension g f]
    {H : Scheme.{u}} (i : H ⟶ G) [IsClosedImmersion i] (LH : RelativeGroupLaw k (i ≫ f))
    (hi : (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LH.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))))
    (hne : Set.range i ≠ Set.univ)
    (hdim : 1 ≤ topologicalKrullDim
      ↥(connectedComponent ((LH.one (𝟙 (Spec (CommRingCat.of k)))).val (IsLocalRing.closedPoint
        k)))) :
    ∃ (H' : Scheme.{u}) (i' : H' ⟶ G) (LH' : RelativeGroupLaw k (i' ≫ f)) (h : ℕ),
      IsClosedImmersion i' ∧ ConnectedSpace H' ∧ SmoothOfRelativeDimension h (i' ≫ f) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i' ≫ f)),
        NeronModelInfra.schemeHomOverComp (LH'.mul t x y) (⟨i', rfl⟩ : SchemeHomOver (i' ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i', rfl⟩ : SchemeHomOver (i' ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i', rfl⟩ : SchemeHomOver (i' ≫ f) f))) ∧
      1 ≤ h ∧ h < g := by
  have smooth : Smooth f := SmoothOfRelativeDimension.smooth g f
  have : IsIntegral G := AlgebraicGeometry.isIntegral_of_smooth_of_preconnectedSpace f
  obtain ⟨X, j, M, n, closed, irr, dim, _, _, range, krull, mul, _, _⟩ :=
    exists_isClosedImmersion_smoothOfRelativeDimension_range_eq_connectedComponent_of_perfectField k
      LH
  have hom : IsHom M LH (⟨j, rfl⟩ : SchemeHomOver (j ≫ i ≫ f) (i ≫ f)) := mul
  have inc : IsHom LH L (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) := hi
  have pos : 1 ≤ n := by
    rw [← range, ← IsHomeomorph.topologicalKrullDim_eq _
      j.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph, krull] at hdim
    exact_mod_cast hdim
  have smaller : n < g := by
    have strict : Set.range (j ≫ i) ≠ Set.univ := by
      intro eq
      apply hne
      exact Set.range_eq_univ.mpr (fun z => by
        obtain ⟨a, ha⟩ := Set.range_eq_univ.mp eq z
        exact ⟨j a, ha⟩)
    have bound := IsIrreducible.topologicalKrullDim_add_one_le_of_isClosed_of_ne
      (IrreducibleSpace.isIrreducible_univ G) (j ≫ i).isClosedEmbedding.isClosed_range
      (Set.subset_univ _) strict
    have e := IsHomeomorph.topologicalKrullDim_eq _
      (j ≫ i).isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph
    rw [← e, krull] at bound
    have b := bound.trans ((topologicalKrullDim_subspace_le G _).trans
      (SmoothOfRelativeDimension.topologicalKrullDim_le f g))
    exact Nat.lt_of_succ_le (by exact_mod_cast b)
  obtain ⟨D, hs, hD⟩ := homOnComposite L (NeronModelInfra.schemeHomOverComp
    (⟨j, rfl⟩ : SchemeHomOver (j ≫ i ≫ f) (i ≫ f)) ⟨i, rfl⟩) M (hom.comp inc) n dim
  exact ⟨X, j ≫ i, D, n, inferInstance, inferInstance, hs, hD, pos, smaller⟩

end GoodReductionJacobian.RelativeGroupLaw
end

section

namespace GoodReductionJacobian.PartialAction

open AbelianVarieties.NOSProofs.PartialActionLaws.GoodReductionJacobian.PartialAction.ActionLaws
  (ltrans kpt_ltrans range_kPoint kLift kLift_ι)
open AbelianVarieties.NOSProofs.TranslationAutomorphisms.Translations (comp_rt const)
open AbelianVarieties.NOSProofs.ClosedSubgroups.GoodReductionJacobian.RelativeGroupLaw
open ClosedSubmonoid
  (isClosed_clpt onPoints)

/-- Extend a multiplication test to the closure by continuity in each variable. -/
private theorem closureProduct {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (.of k)}
    (L : RelativeGroupLaw k f) (S : Set (SchemeHomOver (𝟙 _) f))
    (closed : ∀ x ∈ S, ∀ y ∈ S, L.mul (𝟙 _) x y ∈ S) :
    let ev := fun x : SchemeHomOver (𝟙 _) f => x.val (IsLocalRing.closedPoint k)
    ∀ x y, ev x ∈ closure (ev '' S) → ev y ∈ closure (ev '' S) →
      ev (L.mul (𝟙 _) x y) ∈ closure (ev '' S) := by
  intro ev x y hx hy
  have h (a : SchemeHomOver (𝟙 _) f) (ha : a ∈ S) :
      ev (L.mul (𝟙 _) a y) ∈ closure (ev '' S) := by
    have step : closure (ev '' S) ⊆ ltrans L a ⁻¹' closure (ev '' S) := by
      apply closure_minimal _ (isClosed_closure.preimage (ltrans L a).continuous)
      rintro _ ⟨b, hb, rfl⟩
      apply subset_closure
      exact ⟨_, closed a ha b hb, congrArg
        (fun z : Spec (.of k) ⟶ G => z (IsLocalRing.closedPoint k)) (kpt_ltrans L a b).symm⟩
    change (L.mul (𝟙 _) a y).val _ ∈ _
    rw [← kpt_ltrans]
    exact step hy
  have e (a : SchemeHomOver (𝟙 _) f) : L.translate y (ev a) = ev (L.mul (𝟙 _) a y) := by
    have u := comp_rt L y _ a
    rw [show const y (𝟙 _) = y from Subtype.ext (Category.id_comp _)] at u
    exact congrArg (fun z : Spec (.of k) ⟶ G => z (IsLocalRing.closedPoint k)) u
  rw [← e]
  suffices closure (ev '' S) ⊆ L.translate y ⁻¹' closure (ev '' S) from this hx
  apply closure_minimal _ (isClosed_closure.preimage (L.translate y).continuous)
  rintro _ ⟨a, ha, rfl⟩
  change L.translate y (ev a) ∈ closure (ev '' S)
  rw [e]
  exact h a ha

private theorem fibrePositive {n : ℕ} {x y : WithBot ℕ∞}
    (large : (n : WithBot ℕ∞) ≤ x + y) (small : y + 1 ≤ (n : WithBot ℕ∞)) : 1 ≤ x := by
  by_contra! h
  have bound : x ≤ 0 := by
    induction x using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe z =>
      induction z using ENat.recTopCoe with
      | top => exact (not_lt_of_ge le_top h).elim
      | coe z =>
        have : z < 1 := by exact_mod_cast h
        exact_mod_cast Nat.le_of_lt_succ this
  have hy := large.trans (add_le_add bound (le_refl y))
  rw [zero_add] at hy
  have absurd := (add_le_add hy (le_refl (1 : WithBot ℕ∞))).trans small
  have : n + 1 ≤ n := by exact_mod_cast absurd
  exact Nat.not_succ_le_self n this

theorem
    exists_isClosedImmersion_range_ne_univ_of_act_ne
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (g : ℕ) [SmoothOfRelativeDimension g f]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] [LocallyOfFiniteType p]
    (a : PartialAction k f p) (hu : a.UnitActs L) (ha : a.Assoc L)
    (W : Set ↥P) (hW : IsClosed W) (hWg : topologicalKrullDim ↥W + 1 ≤ (g : WithBot ℕ∞))
    (hst : a.Stable W)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    (hP₀ : P₀.val (IsLocalRing.closedPoint k) ∈ W)
    (he : a.Defined (L.one (𝟙 (Spec (CommRingCat.of k)))) P₀)
    (γ₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hγ₀ : a.Defined γ₀ P₀)
    (hne : a.act γ₀ P₀ hγ₀ ≠ P₀) :
    ∃ (H : Scheme.{u}) (i : H ⟶ G) (LH : RelativeGroupLaw k (i ≫ f)),
      IsClosedImmersion i ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LH.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) ∧
      Set.range i ≠ Set.univ ∧
      1 ≤ topologicalKrullDim
        ↥(connectedComponent ((LH.one (𝟙 (Spec (CommRingCat.of k)))).val (IsLocalRing.closedPoint
          k))) := by
  have sm : Smooth f := SmoothOfRelativeDimension.smooth g f
  let pt := IsLocalRing.closedPoint k
  let ev := fun x : SchemeHomOver (𝟙 _) f => x.val pt
  let S : Set (SchemeHomOver (𝟙 _) f) := {x | ∃ d : a.Defined x P₀, a.act x P₀ d = P₀}
  have unit : L.one (𝟙 _) ∈ S := ⟨he, hu _ _ he⟩
  have mul : ∀ x ∈ S, ∀ y ∈ S, L.mul (𝟙 _) x y ∈ S := by
    rintro x ⟨dx, fx⟩ y ⟨dy, fy⟩
    have ok : a.Defined x (a.act y P₀ dy) := by rw [fy]; exact dx
    obtain ⟨d, e⟩ := ha _ x y P₀ dy ok
    exact ⟨d, e.symm.trans ((a.act_congr rfl fy ok dx).trans fx)⟩
  obtain ⟨H, i, D, ci, _, range, hom⟩ :=
    RelativeGroupLaw.exists_isClosedImmersion_isReduced_range_eq_of_isClosed_of_mul_mem
      k f L (closure (ev '' S)) isClosed_closure (subset_closure ⟨_, unit, rfl⟩)
        (closureProduct L S mul)
  let j := pullback.lift (𝟙 G) (f ≫ P₀.val)
    (show 𝟙 G ≫ f = (f ≫ P₀.val) ≫ p by rw [Category.id_comp, Category.assoc, P₀.property,
      Category.comp_id])
  let U := j ⁻¹ᵁ a.domain
  have paired (x : SchemeHomOver (𝟙 _) f) : x.val ≫ j = pair x P₀ := by
    apply pullback.hom_ext
    · simp only [j, pair, Category.assoc, pullback.lift_fst, Category.comp_id]
    · simp only [j, pair, Category.assoc, pullback.lift_snd]
      rw [← Category.assoc, x.property, Category.id_comp]
  have mem (x : SchemeHomOver (𝟙 _) f) : a.Defined x P₀ ↔ ev x ∈ U := by
    rw [Defined, ← paired, range_kPoint, Set.singleton_subset_iff]
    rfl
  let r := IsOpenImmersion.lift a.domain.ι (U.ι ≫ j) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    exact z.property)
  have fac : r ≫ a.domain.ι = U.ι ≫ j := IsOpenImmersion.lift_fac _ _ _
  let b := r ≫ a.hom
  let F : Set (U : Scheme.{u}) := b ⁻¹' {P₀.val pt}
  have closed : IsClosed F := (isClosed_clpt p P₀).preimage b.continuous
  have criterion (x : SchemeHomOver (𝟙 _) f) (z : (U : Scheme.{u}))
      (hz : U.ι z = ev x) : z ∈ F ↔ x ∈ S := by
    have dx : a.Defined x P₀ := (mem x).mpr (by rw [← hz]; exact z.property)
    have e : r z = a.liftDom x P₀ dx pt := by
      apply a.domain.ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, fac, Scheme.Hom.comp_apply, hz]
      exact congrArg (fun m : Spec (.of k) ⟶ _ => m pt)
        ((paired x).trans (liftDom_ι a x P₀ dx).symm)
    change a.hom (r z) = P₀.val pt ↔ _
    rw [e]
    exact ⟨fun h => ⟨dx, Subtype.ext (ext_of_apply_closedPoint_eq p
      (a.act x P₀ dx).property P₀.property h)⟩,
      fun ⟨d, h⟩ => congrArg (fun q : SchemeHomOver (𝟙 _) p => q.val pt) h⟩
  have fibre : U.ι ⁻¹' Set.range i = F := by
    rw [range, U.ι.isOpenMap.preimage_closure_eq_closure_preimage U.ι.continuous]
    apply Set.Subset.antisymm
    · apply closure_minimal _ closed
      rintro z ⟨x, hx, eq⟩
      exact (criterion x z eq.symm).mpr hx
    refine onPoints (U.ι ≫ f) F closed _ isClosed_closure ?_
    intro x hx
    let y := ambientPoint U.ι x
    exact subset_closure ⟨y, (criterion y _ rfl).mp hx, rfl⟩
  refine ⟨H, i, D, ci, hom, ?_, ?_⟩
  · intro full
    let z : (U : Scheme.{u}) := ⟨_, (mem γ₀).mp hγ₀⟩
    have hz : z ∈ F := by rw [← fibre, full]; exact Set.mem_univ _
    obtain ⟨d, moved⟩ := (criterion γ₀ z rfl).mp hz
    exact hne moved
  let o : (U : Scheme.{u}) := ⟨_, (mem _).mp he⟩
  have ho : o ∈ F := (criterion _ o rfl).mpr unit
  have irr : IsIntegral G := AlgebraicGeometry.isIntegral_of_smooth_of_preconnectedSpace f
  have : Nonempty (U : Scheme.{u}) := ⟨o⟩
  have : IrreducibleSpace (U : Scheme.{u}) := U.ι.isOpenEmbedding.irreducibleSpace
  have overBase : b ≫ p = U.ι ≫ f := by
    unfold b
    rw [Category.assoc, a.hom_comp, ← Category.assoc, fac, Category.assoc]
    exact congrArg (fun e => U.ι ≫ e) (show j ≫ pullback.snd f p ≫ p = f by
      rw [← Category.assoc, show j ≫ pullback.snd f p = f ≫ P₀.val from pullback.lift_snd _ _ _,
        Category.assoc, P₀.property, Category.comp_id])
  obtain ⟨Z, zo, sub, irz, _, dim⟩ :=
    exists_isIrreducible_topologicalKrullDim_le_add_of_apply_eq_of_isClosed_singleton
      (U.ι ≫ f) p b overBase (isClosed_clpt p P₀) (show b o = P₀.val pt from ho)
  have low : 1 ≤ topologicalKrullDim ↥Z := by
    have stable : closure (Set.range b) ⊆ W := by
      apply closure_minimal _ hW
      rintro _ ⟨z, rfl⟩
      apply hst (r z)
      rw [← Scheme.Hom.comp_apply r a.domain.ι, fac, ← Scheme.Hom.comp_apply, Category.assoc]
      simp only [j, pullback.lift_snd, Scheme.Hom.comp_apply]
      exact (show f (U.ι z) = pt from Subsingleton.elim _ _).symm ▸ hP₀
    have smU : SmoothOfRelativeDimension g (U.ι ≫ f) := by
      simpa only [zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + g) (U.ι ≫ f))
    exact fibrePositive ((SmoothOfRelativeDimension.le_topologicalKrullDim (U.ι ≫ f) g).trans dim)
      ((add_le_add (IsEmbedding.inclusion stable).isInducing.topologicalKrullDim_le le_rfl).trans
        hWg)
  let e := i.isClosedEmbedding.isEmbedding.toHomeomorph
  let map : ↥Z → Set.range i := fun z => ⟨U.ι z.val, by
    change z.val ∈ U.ι ⁻¹' Set.range i
    rw [fibre]
    exact sub z.property⟩
  have emb : IsInducing (e.symm ∘ map) :=
    e.symm.isInducing.comp
      ((U.ι.isOpenEmbedding.isInducing.comp IsInducing.subtypeVal).codRestrict _)
  have : IrreducibleSpace ↥Z := Subtype.irreducibleSpace irz
  have inc : RelativeGroupLaw.IsHom D L (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) := hom
  have base : (D.one (𝟙 _)).val pt ∈ Set.range (e.symm ∘ map) := by
    refine ⟨⟨o, zo⟩, e.symm_apply_eq.mpr ?_⟩
    exact Subtype.ext (congrArg ev (inc.one _)).symm
  have inside := (isPreconnected_range emb.continuous).subset_connectedComponent base
  exact low.trans (emb.codRestrict (fun z => inside ⟨z, rfl⟩)).topologicalKrullDim_le

end GoodReductionJacobian.PartialAction
end

section
namespace GoodReductionJacobian.RelativeGroupLaw

theorem
    isClosedImmersion_of_mono_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k]
    {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType f] [QuasiCompact f]
    [IsReduced G] (L : RelativeGroupLaw k f)
    {H : Scheme.{u}} {g : H ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType g] [QuasiCompact g]
    (M : RelativeGroupLaw k g)
    (φ : SchemeHomOver f g) [Mono φ.val]
    (hφ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) φ =
        M.mul t (NeronModelInfra.schemeHomOverComp x φ)
          (NeronModelInfra.schemeHomOverComp y φ)) :
    IsClosedImmersion φ.val := by
  obtain ⟨flat, onto⟩ := faithfullyFlatImage L M φ hφ
  have : QuasiCompact (φ.val ≫ g) := by rw [φ.property]; infer_instance
  have : IsLocallyNoetherian H := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace H := QuasiCompact.compactSpace_of_compactSpace g
  have : IsNoetherian H := {}
  have : QuasiSeparated g := QuasiSeparated.of_quasiSeparatedSpace g
  have : QuasiCompact φ.val := QuasiCompact.of_comp φ.val g
  have eq := Scheme.Hom.toImage_imageι φ.val
  have mono : Mono φ.val.toImage := mono_of_mono_fac eq
  have iso : IsIso φ.val.toImage := Flat.isIso_of_surjective_of_mono φ.val.toImage
  rw [← eq]
  infer_instance

end GoodReductionJacobian.RelativeGroupLaw
end
