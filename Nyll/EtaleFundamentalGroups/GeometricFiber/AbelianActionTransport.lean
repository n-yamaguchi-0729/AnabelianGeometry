/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroupComposition
public import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceBasePointComparison
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Mathlib.CategoryTheory.Conj

/-!
# Transport of an actual trivial full abelian action

Naturality transports the action along an actual commuting square whose
fundamental-group map is surjective. Changing the geometric basepoint then
identifies it with the canonical pointed map at an actual fixed point.
Differences between specified fiber comparisons are inner conjugations;
the full topological abelianization removes precisely these differences.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

universe u

private theorem pointedFundamentalGroupHom_eq_conjAut
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω]
    (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y)
    (h : x ≫ f = y) (a : π₁ᵉᵗ(x)) :
    pointedFundamentalGroupHom f x y h a =
      (eqToIso (congrArg fiber h)).conjAut (fundamentalGroupHom f x a) := by
  subst y
  rfl

/-- Changing a comparison of the same geometric fiber functors does not change
the image of an automorphism in the full topological abelianization. -/
theorem abelianization_mk_conjAut_eq
    {X : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [Field Ω']
    {x : Spec (.of Ω) ⟶ X} {y : Spec (.of Ω') ⟶ X}
    (s t : fiber x ≅ fiber y) (a : π₁ᵉᵗ(x)) :
    TopologicalAbelianization.mk π₁ᵉᵗ(y) (t.conjAut a) =
      TopologicalAbelianization.mk π₁ᵉᵗ(y) (s.conjAut a) := by
  change TopologicalAbelianization.mk π₁ᵉᵗ(y) (continuousConjAut t a) =
    TopologicalAbelianization.mk π₁ᵉᵗ(y) (continuousConjAut s a)
  rw [continuousConjAut_eq_conj s t]
  change TopologicalAbelianization.mk π₁ᵉᵗ(y)
    (Aut.of (s.symm ≪≫ t) * continuousConjAut s a * (Aut.of (s.symm ≪≫ t))⁻¹) = _
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]

/-- A trivial full abelian action at one geometric point becomes the
canonical trivial pointed action at any actual fixed geometric point.
The comparison between the two original fiber functors is supplied by
connectedness, not included as an additional hypothesis. -/
theorem pointed_fullAbelianAction_eq_id_of_fullAbelianAction_eq_id
    {X : Scheme.{u}} [ConnectedSpace X]
    {Ω κ : Type u} [Field Ω] [IsSepClosed Ω] [Field κ] [IsSepClosed κ]
    (f : X ⟶ X) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of κ) ⟶ X)
    (hy : y ≫ f = y) (t : fiber (x ≫ f) ≅ fiber x)
    (hAb : TopologicalAbelianization.map
        ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
          (fundamentalGroupHom f x)) =
      ContinuousMonoidHom.id (TopologicalAbelianization π₁ᵉᵗ(x))) :
    TopologicalAbelianization.map (pointedFundamentalGroupHom f y y hy) =
      ContinuousMonoidHom.id (TopologicalAbelianization π₁ᵉᵗ(y)) := by
  obtain ⟨s⟩ := nonempty_fiber_iso x y
  let r : fiber (x ≫ f) ≅ fiber (y ≫ f) :=
    (pullbackFiberIso f x).symm ≪≫
      Functor.isoWhiskerLeft (pullback f) s ≪≫ pullbackFiberIso f y
  let c : fiber (y ≫ f) ≅ fiber y := eqToIso (congrArg fiber hy)
  have hnatural (a : π₁ᵉᵗ(x)) :
      (r ≪≫ c).conjAut (fundamentalGroupHom f x a) =
        pointedFundamentalGroupHom f y y hy (s.conjAut a) := by
    rw [Iso.trans_conjAut]
    have hr : r.conjAut (fundamentalGroupHom f x a) =
        fundamentalGroupHom f y (s.conjAut a) :=
      fundamentalGroupHom_conjAut f x y s a
    rw [hr]
    exact (pointedFundamentalGroupHom_eq_conjAut f y y hy (s.conjAut a)).symm
  apply TopologicalAbelianization.hom_ext
  intro b
  obtain ⟨a, rfl⟩ := s.conjAut.surjective b
  change TopologicalAbelianization.mk π₁ᵉᵗ(y)
    (pointedFundamentalGroupHom f y y hy (s.conjAut a)) =
      TopologicalAbelianization.mk π₁ᵉᵗ(y) (s.conjAut a)
  rw [← hnatural a]
  calc
    TopologicalAbelianization.mk π₁ᵉᵗ(y)
        ((r ≪≫ c).conjAut (fundamentalGroupHom f x a)) =
      TopologicalAbelianization.mk π₁ᵉᵗ(y)
        ((t ≪≫ s).conjAut (fundamentalGroupHom f x a)) :=
      abelianization_mk_conjAut_eq (t ≪≫ s) (r ≪≫ c) _
    _ = TopologicalAbelianization.mk π₁ᵉᵗ(y) (s.conjAut a) := by
      rw [Iso.trans_conjAut]
      have ha : TopologicalAbelianization.mk π₁ᵉᵗ(x)
          (t.conjAut (fundamentalGroupHom f x a)) =
          TopologicalAbelianization.mk π₁ᵉᵗ(x) a :=
        DFunLike.congr_fun hAb (TopologicalAbelianization.mk π₁ᵉᵗ(x) a)
      exact congrArg (TopologicalAbelianization.map
        (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut s))) ha

private theorem pointedFundamentalGroupHom_congr
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω]
    {f g : X ⟶ Y} (hfg : f = g)
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y)
    (hf : x ≫ f = y) (hg : x ≫ g = y) :
    pointedFundamentalGroupHom f x y hf = pointedFundamentalGroupHom g x y hg := by
  subst g
  rfl

private theorem fundamentalGroupHom_commuting_square
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω]
    (f : X ⟶ X) (j : X ⟶ Y) (g : Y ⟶ Y)
    (hcomm : f ≫ j = j ≫ g) (x : Spec (.of Ω) ⟶ X)
    (hpoint : (x ≫ f) ≫ j = (x ≫ j) ≫ g) (a : π₁ᵉᵗ(x)) :
    (eqToIso (congrArg fiber hpoint)).conjAut
        (fundamentalGroupHom j (x ≫ f) (fundamentalGroupHom f x a)) =
      fundamentalGroupHom g (x ≫ j) (fundamentalGroupHom j x a) := by
  have hleft := pointedFundamentalGroupHom_comp f j x (x ≫ f) ((x ≫ j) ≫ g)
    rfl hpoint
  have hright := pointedFundamentalGroupHom_comp j g x (x ≫ j) ((x ≫ j) ≫ g)
    rfl rfl
  have hcompare := pointedFundamentalGroupHom_congr hcomm x ((x ≫ j) ≫ g)
    ((Category.assoc x f j).symm.trans hpoint) (Category.assoc x j g).symm
  have hmaps := hleft.trans (hcompare.trans hright.symm)
  have hvalue := DFunLike.congr_fun hmaps a
  change pointedFundamentalGroupHom j (x ≫ f) ((x ≫ j) ≫ g) hpoint
    (fundamentalGroupHom f x a) =
      fundamentalGroupHom g (x ≫ j) (fundamentalGroupHom j x a) at hvalue
  rw [pointedFundamentalGroupHom_eq_conjAut] at hvalue
  exact hvalue

/-- An actual commuting square transports a trivial full abelian action
through a surjective fundamental-group map. The target fiber comparison
is constructed by whiskering the original specified comparison. -/
theorem exists_fullAbelianAction_eq_id_of_surjective_square
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω]
    (f : X ⟶ X) (j : X ⟶ Y) (g : Y ⟶ Y)
    (hcomm : f ≫ j = j ≫ g) (x : Spec (.of Ω) ⟶ X)
    (hj : Function.Surjective (fundamentalGroupHom j x))
    (t : fiber (x ≫ f) ≅ fiber x)
    (hAb : TopologicalAbelianization.map
        ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
          (fundamentalGroupHom f x)) =
      ContinuousMonoidHom.id (TopologicalAbelianization π₁ᵉᵗ(x))) :
    ∃ s : fiber ((x ≫ j) ≫ g) ≅ fiber (x ≫ j),
      TopologicalAbelianization.map
        ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut s)).comp
          (fundamentalGroupHom g (x ≫ j))) =
        ContinuousMonoidHom.id (TopologicalAbelianization π₁ᵉᵗ(x ≫ j)) := by
  have hpoint : (x ≫ f) ≫ j = (x ≫ j) ≫ g := by
    rw [Category.assoc, hcomm, Category.assoc]
  let r : fiber ((x ≫ f) ≫ j) ≅ fiber (x ≫ j) :=
    (pullbackFiberIso j (x ≫ f)).symm ≪≫
      Functor.isoWhiskerLeft (pullback j) t ≪≫ pullbackFiberIso j x
  let c : fiber ((x ≫ f) ≫ j) ≅ fiber ((x ≫ j) ≫ g) :=
    eqToIso (congrArg fiber hpoint)
  let s : fiber ((x ≫ j) ≫ g) ≅ fiber (x ≫ j) := c.symm ≪≫ r
  have hcs : c ≪≫ s = r := by
    dsimp only [s]
    rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  have hnatural (a : π₁ᵉᵗ(x)) :
      s.conjAut (fundamentalGroupHom g (x ≫ j) (fundamentalGroupHom j x a)) =
        fundamentalGroupHom j x (t.conjAut (fundamentalGroupHom f x a)) := by
    have hsquare := fundamentalGroupHom_commuting_square f j g hcomm x hpoint a
    change c.conjAut (fundamentalGroupHom j (x ≫ f) (fundamentalGroupHom f x a)) =
      fundamentalGroupHom g (x ≫ j) (fundamentalGroupHom j x a) at hsquare
    rw [← hsquare, ← Iso.trans_conjAut, hcs]
    exact fundamentalGroupHom_conjAut j (x ≫ f) x t (fundamentalGroupHom f x a)
  refine ⟨s, ?_⟩
  apply TopologicalAbelianization.hom_ext
  intro b
  obtain ⟨a, rfl⟩ := hj b
  change TopologicalAbelianization.mk π₁ᵉᵗ(x ≫ j)
    (s.conjAut (fundamentalGroupHom g (x ≫ j) (fundamentalGroupHom j x a))) =
      TopologicalAbelianization.mk π₁ᵉᵗ(x ≫ j) (fundamentalGroupHom j x a)
  rw [hnatural a]
  have ha : TopologicalAbelianization.mk π₁ᵉᵗ(x)
      (t.conjAut (fundamentalGroupHom f x a)) =
      TopologicalAbelianization.mk π₁ᵉᵗ(x) a :=
    DFunLike.congr_fun hAb (TopologicalAbelianization.mk π₁ᵉᵗ(x) a)
  exact congrArg (TopologicalAbelianization.map (fundamentalGroupHom j x)) ha


/-- The full abelian maps of two actual scheme morphisms compose for any
specified comparisons of their three geometric fiber functors. -/
theorem fullAbelianMap_comp
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {ΩX ΩY ΩZ : Type u} [Field ΩX] [Field ΩY] [Field ΩZ]
    (x : Spec (.of ΩX) ⟶ X) (y : Spec (.of ΩY) ⟶ Y)
    (z : Spec (.of ΩZ) ⟶ Z)
    (t : fiber (x ≫ f) ≅ fiber y) (s : fiber (y ≫ g) ≅ fiber z)
    (r : fiber (x ≫ (f ≫ g)) ≅ fiber z) :
    TopologicalAbelianization.map
        ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut r)).comp
          (fundamentalGroupHom (f ≫ g) x)) =
      (TopologicalAbelianization.map
        ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut s)).comp
          (fundamentalGroupHom g y))).comp
        (TopologicalAbelianization.map
          ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
            (fundamentalGroupHom f x))) := by
  let q : fiber ((x ≫ f) ≫ g) ≅ fiber (y ≫ g) :=
    (pullbackFiberIso g (x ≫ f)).symm ≪≫
      Functor.isoWhiskerLeft (pullback g) t ≪≫ pullbackFiberIso g y
  let c : pullback (f ≫ g) ⋙ fiber x ≅ fiber z :=
    pullbackCompositeFiberIso f g x ≪≫ q ≪≫ s
  let r' : fiber (x ≫ (f ≫ g)) ≅ fiber z :=
    (pullbackFiberIso (f ≫ g) x).symm ≪≫ c
  have hr : pullbackFiberIso (f ≫ g) x ≪≫ r' = c := by
    dsimp only [r']
    rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  have hc (a : π₁ᵉᵗ(x)) : autHomOfCompIso (pullback (f ≫ g)) c a =
      s.conjAut (q.conjAut
        (autHomOfCompIso (pullback (f ≫ g)) (pullbackCompositeFiberIso f g x) a)) := by
    simp only [c, autHomOfCompIso_apply, Iso.trans_conjAut]
  have hcomp (a : π₁ᵉᵗ(x)) : autHomOfCompIso (pullback (f ≫ g)) c a =
      s.conjAut (fundamentalGroupHom g y (t.conjAut (fundamentalGroupHom f x a))) := by
    rw [hc, ← fundamentalGroupHom_comp_eq_autHomOfCompIso]
    exact congrArg s.conjAut
      (fundamentalGroupHom_conjAut g (x ≫ f) y t (fundamentalGroupHom f x a))
  apply TopologicalAbelianization.hom_ext
  intro a
  change TopologicalAbelianization.mk π₁ᵉᵗ(z)
      (r.conjAut (fundamentalGroupHom (f ≫ g) x a)) =
    TopologicalAbelianization.mk π₁ᵉᵗ(z)
      (s.conjAut (fundamentalGroupHom g y (t.conjAut (fundamentalGroupHom f x a))))
  have hcanonical : r'.conjAut (fundamentalGroupHom (f ≫ g) x a) =
      autHomOfCompIso (pullback (f ≫ g)) c a := by
    rw [← hr]
    simp only [fundamentalGroupHom, autHomOfCompIso_apply, Iso.trans_conjAut]
  exact (abelianization_mk_conjAut_eq r' r (fundamentalGroupHom (f ≫ g) x a)).trans
    (congrArg (TopologicalAbelianization.mk π₁ᵉᵗ(z)) (hcanonical.trans (hcomp a)))

/-- The full abelian map of the actual identity morphism is the identity
for every comparison with its original geometric fiber functor. -/
theorem fullAbelianMap_id
    {X : Scheme.{u}} [ConnectedSpace X]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) (t : fiber (x ≫ 𝟙 X) ≅ fiber x) :
    TopologicalAbelianization.map
        ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
          (fundamentalGroupHom (𝟙 X) x)) =
      ContinuousMonoidHom.id (TopologicalAbelianization π₁ᵉᵗ(x)) := by
  let s : fiber (x ≫ 𝟙 X) ≅ fiber x :=
    eqToIso (congrArg fiber (Category.comp_id x))
  apply TopologicalAbelianization.hom_ext
  intro a
  change TopologicalAbelianization.mk π₁ᵉᵗ(x)
      (t.conjAut (fundamentalGroupHom (𝟙 X) x a)) =
    TopologicalAbelianization.mk π₁ᵉᵗ(x) a
  have hs : s.conjAut (fundamentalGroupHom (𝟙 X) x a) = a :=
    (pointedFundamentalGroupHom_eq_conjAut (𝟙 X) x x (Category.comp_id x) a).symm.trans
      (DFunLike.congr_fun (pointedFundamentalGroupHom_id x) a)
  exact (abelianization_mk_conjAut_eq s t (fundamentalGroupHom (𝟙 X) x a)).trans
    (congrArg (TopologicalAbelianization.mk π₁ᵉᵗ(x)) hs)

/-- An endomorphism over the original scheme acts trivially after the
original full abelian map to that scheme. This holds for every comparison
of the two geometric fibers, without any surjectivity assumption. -/
theorem fullAbelianMap_comp_eq_of_over
    {X Y : Scheme.{u}} (j : X ⟶ Y) (f : X ⟶ X) (hf : f ≫ j = j)
    {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ X)
    (t : fiber (x ≫ f) ≅ fiber x) :
    (TopologicalAbelianization.map (fundamentalGroupHom j x)).comp
      (TopologicalAbelianization.map
        ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
          (fundamentalGroupHom f x))) =
      TopologicalAbelianization.map (fundamentalGroupHom j x) := by
  have hp : x ≫ (f ≫ j) = x ≫ j := congrArg (fun g => x ≫ g) hf
  let r : fiber (x ≫ (f ≫ j)) ≅ fiber (x ≫ j) := eqToIso (congrArg fiber hp)
  let s : fiber (x ≫ j) ≅ fiber (x ≫ j) := Iso.refl _
  have hc := fullAbelianMap_comp f j x x (x ≫ j) t s r
  have hr (a : π₁ᵉᵗ(x)) :
      r.conjAut (fundamentalGroupHom (f ≫ j) x a) = fundamentalGroupHom j x a :=
    (pointedFundamentalGroupHom_eq_conjAut (f ≫ j) x (x ≫ j) hp a).symm.trans
      (DFunLike.congr_fun
        (pointedFundamentalGroupHom_congr hf x (x ≫ j) hp rfl) a)
  apply TopologicalAbelianization.hom_ext
  intro a
  have ha : TopologicalAbelianization.mk π₁ᵉᵗ(x ≫ j)
      (r.conjAut (fundamentalGroupHom (f ≫ j) x a)) =
    TopologicalAbelianization.mk π₁ᵉᵗ(x ≫ j)
      (s.conjAut (fundamentalGroupHom j x
        (t.conjAut (fundamentalGroupHom f x a)))) :=
    DFunLike.congr_fun hc (TopologicalAbelianization.mk π₁ᵉᵗ(x) a)
  have hs (b : π₁ᵉᵗ(x ≫ j)) : s.conjAut b = b := by
    apply Aut.ext
    simp only [s, Iso.conjAut_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
  rw [hs] at ha
  exact ha.symm.trans (congrArg (TopologicalAbelianization.mk π₁ᵉᵗ(x ≫ j)) (hr a))

end AlgebraicGeometry.FiniteEtale
