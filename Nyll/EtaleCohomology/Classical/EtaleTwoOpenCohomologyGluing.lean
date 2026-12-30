/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.EtaleRestrictionObjectCohomology
public import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
public import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Gluing actual etale cohomology across two open pieces

The existing Mayer–Vietoris sequence glues compatible cohomology classes.
Here the covering condition is proved from the actual two underlying
scheme maps. This supplies globalization of locally lifted Witt classes
without rebuilding finite-etale torsor descent.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace EtaleCohomology

universe u

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

variable {X : Scheme.{u}} {U V W : X.Etale}
  (f : U ⟶ W) (g : V ⟶ W) [Mono f] [Mono g] [HasPullback f g]

/-- The actual pullback square for two etale-site monomorphisms covering their target. -/
def twoMonoEtaleMayerVietoris
    (hc : ∀ w : W.left, (∃ u, f.left u = w) ∨ (∃ v, g.left v = w)) :
    X.smallEtaleTopology.MayerVietorisSquare := by
  let sq : Square X.Etale :=
    { f₁₂ := pullback.fst f g
      f₁₃ := pullback.snd f g
      f₂₄ := f
      f₃₄ := g
      fac := pullback.condition }
  have hp : sq.IsPullback := IsPullback.of_hasPullback f g
  have hcover : Sieve.ofTwoArrows f g ∈ X.smallEtaleTopology W := by
    apply (Scheme.ofArrows_mem_smallEtaleTopology_iff
      (Z := pairFunction U V) (fun k => WalkingPair.casesOn k f g)).mpr
    apply Set.eq_univ_of_forall
    intro w
    rcases hc w with ⟨u, hu⟩ | ⟨v, hv⟩
    · exact Set.mem_iUnion.mpr ⟨WalkingPair.left, u, hu⟩
    · exact Set.mem_iUnion.mpr ⟨WalkingPair.right, v, hv⟩
  exact GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback sq hp hcover

/-- Classes on the original two pieces with equal restrictions to their
actual overlap come from a class on their target, in every degree. -/
theorem exists_etale_cohomology_gluing
    (hc : ∀ w : W.left, (∃ u, f.left u = w) ∨ (∃ v, g.left v = w))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ)
    (a : Sheaf.H'.{u} F n U) (b : Sheaf.H'.{u} F n V)
    (hab : (F.cohomologyPresheaf n).map (pullback.fst f g).op a =
      (F.cohomologyPresheaf n).map (pullback.snd f g).op b) :
    ∃ c : Sheaf.H'.{u} F n W,
      (F.cohomologyPresheaf n).map f.op c = a ∧
        (F.cohomologyPresheaf n).map g.op c = b := by
  let S := twoMonoEtaleMayerVietoris f g hc
  let x : ↑(F.H' n S.X₂ ⊞ F.H' n S.X₃) :=
    (AddCommGrpCat.biprodIsoProd _ _).inv ⟨a, b⟩
  have hx : S.fromBiprod F n x = 0 :=
    (S.fromBiprod_biprodIsoProd_inv_apply F
      (show F.H' n S.X₂ from a) (show F.H' n S.X₃ from b)).trans (sub_eq_zero.mpr hab)
  have hex := (S.sequence_exact F n (n + 1) rfl).exact 0
  obtain ⟨c, hcx⟩ := (ShortComplex.ab_exact_iff _).mp hex x hx
  change S.toBiprod F n c = x at hcx
  have hpair := congrArg (fun z => (AddCommGrpCat.biprodIsoProd _ _).hom z) hcx
  dsimp only [x] at hpair
  rw [S.toBiprod_apply, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply] at hpair
  exact ⟨c, congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

end EtaleCohomology
