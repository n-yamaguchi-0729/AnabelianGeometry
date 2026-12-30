/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Descent.DescentAction
public import Mathlib.CategoryTheory.EffectiveEpi.Basic

/-! # Descent of points via the slice adjunction

A test object over the covering scheme has a classification equivalence.
Compatibility makes it natural even for arrows over the original base.
Consequently a matching section classifies a map constant on the kernel pair.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace AlgebraicGeometry.DescentAction

variable {S S' : Scheme.{u}} (s : S' ⟶ S) (G : (Over S)ᵒᵖ ⥤ Type (u + 1))

/-- A section on the cover agrees on every pair of maps over the test object. -/
def Matching (T : Over S) (z : G.obj (op ((Over.map s).obj ((Over.pullback s).obj T)))) : Prop :=
  ∀ ⦃W : Over S⦄ (a b : W ⟶ (Over.map s).obj ((Over.pullback s).obj T)),
    a ≫ coverT s T = b ≫ coverT s T → G.map a.op z = G.map b.op z

variable {X' : Scheme.{u}} (x' : X' ⟶ S')
  (hX' : ((Over.map s).op ⋙ G).RepresentableBy (Over.mk x'))
  {X : Scheme.{u}} (f : X ⟶ S) (e : pullback f s ≅ X')
  (he : e.hom ≫ x' = pullback.snd f s)

/-- Restrict the transported universal section along a base-changed point. -/
def localPoint {T : Over S} (m : T ⟶ Over.mk f) :
    G.obj (op ((Over.map s).obj ((Over.pullback s).obj T))) :=
  G.map ((Over.map s).map ((Over.pullback s).map m)).op (univBC s G x' hX' f e he)

/-- Classify sections over a test object after base change. -/
def classify (U : Over S') :
    ((Over.map s).obj U ⟶ Over.mk f) ≃ G.obj (op ((Over.map s).obj U)) :=
  let E := eOver s x' f e he
  let post : (U ⟶ (Over.pullback s).obj (Over.mk f)) ≃ (U ⟶ Over.mk x') :=
    E.homToEquiv
  ((Over.mapPullbackAdj s).homEquiv U (Over.mk f)).trans (post.trans hX'.homEquiv)

variable (hc : eRel s x' f e he ≫ repAct s G x' hX' = (canonical s f).act ≫ e.hom)

include hc in
theorem evaluate {U : Over S'}
    (a : (Over.map s).obj U ⟶ (Over.map s).obj (Over.mk (pullback.snd f s))) :
    G.map a.op (univBC s G x' hX' f e he) =
      classify s G x' hX' f e he U (a ≫ coverT s (Over.mk f)) := by
  let adj := Over.mapPullbackAdj s
  let b := adj.homEquiv U (Over.mk f) (a ≫ coverT s (Over.mk f))
  have lift : (Over.map s).map b ≫ coverT s (Over.mk f) = a ≫ coverT s (Over.mk f) := by
    have eq := (adj.homEquiv U (Over.mk f)).symm_apply_apply (a ≫ coverT s (Over.mk f))
    rw [Adjunction.homEquiv_counit] at eq
    rw [← counit_app_eq_coverT]
    exact eq
  refine (univBC_compatible s G x' hX' f e he hc a _ lift.symm).trans ?_
  change _ = hX'.homEquiv (b ≫ (eOver s x' f e he).hom)
  exact (hX'.homEquiv_comp b (eOver s x' f e he).hom).symm

include hc in
theorem classify_precomp {U V : Over S'}
    (a : (Over.map s).obj V ⟶ (Over.map s).obj U) (m : (Over.map s).obj U ⟶ Over.mk f) :
    G.map a.op (classify s G x' hX' f e he U m) =
      classify s G x' hX' f e he V (a ≫ m) := by
  obtain ⟨b, rfl⟩ := ((Over.mapPullbackAdj s).homEquiv U (Over.mk f)).symm.surjective m
  rw [Adjunction.homEquiv_counit, counit_app_eq_coverT, ← evaluate s G x' hX' f e he hc,
    ← Category.assoc, ← evaluate s G x' hX' f e he hc, op_comp, G.map_comp, types_comp_apply]

/-- Effective epimorphy descends precisely the classified matching sections. -/
def matchingEquiv {T : Over S} [EffectiveEpi (pullback.fst T.hom s)] :
    (T ⟶ Over.mk f) ≃
      {z : G.obj (op ((Over.map s).obj ((Over.pullback s).obj T))) // Matching s G T z} := by
  let U := (Over.pullback s).obj T
  let d := classify s G x' hX' f e he
  have test (m : T ⟶ Over.mk f) :
      localPoint s G x' hX' f e he m = d U (coverT s T ≫ m) := by
    rw [coverT_comp]
    exact evaluate s G x' hX' f e he hc _
  have valid (m : T ⟶ Over.mk f) : Matching s G T (localPoint s G x' hX' f e he m) := by
    intro W a b eq
    let k := (Over.map s).map ((Over.pullback s).map m)
    have hk : k ≫ coverT s (Over.mk f) = coverT s T ≫ m := (coverT_comp s m).symm
    have same : (a ≫ k) ≫ coverT s (Over.mk f) = (b ≫ k) ≫ coverT s (Over.mk f) := by
      rw [Category.assoc, Category.assoc, hk, ← Category.assoc, eq, Category.assoc]
    simpa only [op_comp, G.map_comp, types_comp_apply, k, localPoint] using
      univBC_compatible s G x' hX' f e he hc (a ≫ k) (b ≫ k) same
  refine Equiv.ofBijective (fun m => ⟨_, valid m⟩) ⟨?_, ?_⟩
  · intro m n eq
    have same := (d U).injective ((test m).symm.trans ((congrArg Subtype.val eq).trans (test n)))
    ext
    exact (cancel_epi (pullback.fst T.hom s)).mp (congrArg (fun r => r.left) same)
  · rintro ⟨z, hz⟩
    obtain ⟨m, rfl⟩ := (d U).surjective z
    have compatible {W : Scheme.{u}} (a b : W ⟶ pullback T.hom s)
        (eq : a ≫ pullback.fst T.hom s = b ≫ pullback.fst T.hom s) :
        a ≫ m.left = b ≫ m.left := by
      let V := Over.mk (a ≫ pullback.snd T.hom s)
      let p : (Over.map s).obj V ⟶ (Over.map s).obj U :=
        Over.homMk a (Category.assoc _ _ _).symm
      let q : (Over.map s).obj V ⟶ (Over.map s).obj U := Over.homMk b (by
        change b ≫ pullback.snd T.hom s ≫ s = (a ≫ pullback.snd T.hom s) ≫ s
        rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← eq, Category.assoc])
      have pair : p ≫ coverT s T = q ≫ coverT s T := by ext; exact eq
      have same := (d V).injective
        ((classify_precomp s G x' hX' f e he hc p m).symm.trans
          ((hz p q pair).trans (classify_precomp s G x' hX' f e he hc q m)))
      exact congrArg (fun r => r.left) same
    let l := EffectiveEpi.desc (pullback.fst T.hom s) m.left compatible
    have fac : pullback.fst T.hom s ≫ l = m.left := EffectiveEpi.fac _ _ _
    have over : l ≫ f = T.hom := by
      apply (cancel_epi (pullback.fst T.hom s)).mp
      rw [← Category.assoc, fac, pullback.condition]
      exact Over.w m
    let g : T ⟶ Over.mk f := Over.homMk l over
    have eq : coverT s T ≫ g = m := by ext; exact fac
    exact ⟨g, Subtype.ext ((test g).trans (congrArg (d U) eq))⟩

end AlgebraicGeometry.DescentAction

end
