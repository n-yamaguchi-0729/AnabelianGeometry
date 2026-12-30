/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Descent.RepresentableMatching
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# A compatible global representation after effective descent

The sheaf condition identifies a global section with a matching local class.
Composing with effective descent gives the classification and its local formula.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

namespace AlgebraicGeometry.DescentAction

variable {S S' : Scheme.{u}} (s : S' ⟶ S)
  (G : (Over S)ᵒᵖ ⥤ Type (u + 1))

theorem isSheafFor_coverT_of_isRepresentable
    [G.IsRepresentable] [Flat s] [Surjective s] [QuasiCompact s] (T : Over S) :
    Presieve.IsSheafFor G (Presieve.singleton (coverT s T)) := by
  apply (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (J := Scheme.fpqcTopology.over S) G).isSheafFor
  rw [← Presieve.ofArrows_pUnit.{0}, ← Sieve.ofArrows,
    GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows,
    Sieve.ofArrows, Presieve.ofArrows_pUnit.{0}]
  exact Precoverage.generate_mem_toGrothendieck
    (pullback.fst T.hom s).singleton_mem_fpqcPrecoverage

variable {X' : Scheme.{u}} (x' : X' ⟶ S')
  (hX' : ((Over.map s).op ⋙ G).RepresentableBy (Over.mk x'))
  {X : Scheme.{u}} (f : X ⟶ S) (e : pullback f s ≅ X')
  (he : e.hom ≫ x' = pullback.snd f s)
  (hG : ∀ T : Over S, Presieve.IsSheafFor G (Presieve.singleton (coverT s T)))
  (hc : eRel s x' f e he ≫ repAct s G x' hX' = (canonical s f).act ≫ e.hom)

/-- Sheaf gluing identifies global sections with matching sections. -/
def restrictEquiv (T : Over S)
    (hs : Presieve.IsSheafFor G (Presieve.singleton (coverT s T))) :
    G.obj (op T) ≃ {z : G.obj (op ((Over.map s).obj ((Over.pullback s).obj T))) //
      Matching s G T z} := by
  have valid (x : G.obj (op T)) : Matching s G T (G.map (coverT s T).op x) := by
    intro W a b eq
    have h := congrArg (fun k : W ⟶ T => G.map k.op x) eq
    simpa only [op_comp, G.map_comp, types_comp_apply] using h
  refine Equiv.ofBijective (fun x => ⟨_, valid x⟩) ⟨?_, ?_⟩
  · exact fun _ _ eq => Presieve.isSeparatedFor_singleton.1 hs.isSeparatedFor
      (congrArg Subtype.val eq)
  · rintro ⟨z, matchZ⟩
    obtain ⟨x, hx, _⟩ := (Presieve.isSheafFor_singleton.1 hs) z (fun a b h => matchZ a b h)
    exact ⟨x, Subtype.ext hx⟩

variable [∀ T : Over S, EffectiveEpi (pullback.fst T.hom s)]

/-- Classification by matching sections followed by sheaf gluing. -/
def globalRepresentation : G.RepresentableBy (Over.mk f) where
  homEquiv {T} := (matchingEquiv s G x' hX' f e he hc).trans (restrictEquiv s G T (hG T)).symm
  homEquiv_comp {T U} a m := by
    have formula {V : Over S} (n : V ⟶ Over.mk f) :
        G.map (coverT s V).op ((restrictEquiv s G V (hG V)).symm
          (matchingEquiv s G x' hX' f e he hc n)) = localPoint s G x' hX' f e he n :=
      congrArg Subtype.val ((restrictEquiv s G V (hG V)).apply_symm_apply _)
    apply Presieve.isSeparatedFor_singleton.1 (hG _).isSeparatedFor
    change G.map (coverT s _).op ((restrictEquiv s G _ (hG _)).symm
      (matchingEquiv s G x' hX' f e he hc (a ≫ m))) =
      G.map (coverT s _).op (G.map a.op ((restrictEquiv s G _ (hG _)).symm
        (matchingEquiv s G x' hX' f e he hc m)))
    rw [formula, ← Functor.map_comp_apply, ← op_comp, coverT_comp, op_comp, Functor.map_comp_apply,
      formula, localPoint, Functor.map_comp, Functor.map_comp, op_comp, Functor.map_comp_apply]
    rfl

theorem globalRepresentation_localPoint {T : Over S} (m : T ⟶ Over.mk f) :
    G.map (coverT s T).op
        ((globalRepresentation s G x' hX' f e he hG hc).homEquiv m) =
      localPoint s G x' hX' f e he m :=
  congrArg Subtype.val ((restrictEquiv s G T (hG T)).apply_symm_apply
    (matchingEquiv s G x' hX' f e he hc m))

end AlgebraicGeometry.DescentAction
