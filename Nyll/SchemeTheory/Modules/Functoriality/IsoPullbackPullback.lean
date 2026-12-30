/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Descent.FlatBaseChange

/-! Module pullbacks along a factorization and across Cartesian squares. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The pullback along a factorization is the iterated pullback. -/
def pullbackAlongFactorizationIso {X Y Z : Scheme.{u}}
    (p : X ⟶ Z) (i : X ⟶ Y) (q : Y ⟶ Z) (h : i ≫ q = p) (M : Z.Modules) :
    (pullback p).obj M ≅ (pullback i).obj ((pullback q).obj M) :=
  (pullback p).mapIso ((pullbackId Z).symm.app M) ≪≫
    (Stacks.Modules.pullbackSquareIso q p (𝟙 Z) i (h.trans (Category.comp_id p).symm)).app M

theorem exists_iso_pullback_of_isPullback
    {X T X' W' Z : Scheme.{u}} (π : X ⟶ T) (π' : X' ⟶ W') (g' : X' ⟶ X) (j : W' ⟶ T)
    (hcart : IsPullback g' π' π j) (s : Z ⟶ W') :
    ∃ φ : Limits.pullback π (s ≫ j) ≅ Limits.pullback π' s,
      φ.hom ≫ Limits.pullback.snd π' s = Limits.pullback.snd π (s ≫ j) ∧
      φ.hom ≫ Limits.pullback.fst π' s ≫ g' = Limits.pullback.fst π (s ≫ j) ∧
      ∀ G : X.Modules, Nonempty ((Scheme.Modules.pullback (Limits.pullback.fst π (s ≫ j))).obj G ≅
        (Scheme.Modules.pullback φ.hom).obj
          ((Scheme.Modules.pullback (Limits.pullback.fst π' s)).obj ((Scheme.Modules.pullback
              g').obj G))) := by
  let pasted := (IsPullback.of_hasPullback π' s).paste_horiz hcart
  let original := IsPullback.of_hasPullback π (s ≫ j)
  let φ := original.isoIsPullback _ _ pasted
  have hf : φ.hom ≫ Limits.pullback.fst π' s ≫ g' = Limits.pullback.fst π (s ≫ j) :=
    original.isoIsPullback_hom_fst _ _ pasted
  refine ⟨φ, original.isoIsPullback_hom_snd _ _ pasted, hf, fun G => ⟨?_⟩⟩
  exact pullbackAlongFactorizationIso _ φ.hom _ hf G ≪≫
    (pullback φ.hom).mapIso ((pullbackComp (Limits.pullback.fst π' s) g').symm.app G)

/-- Reverse a module comparison over a scheme isomorphism. -/
def isoPullbackInvOfIso {X Y : Scheme.{u}} (φ : X ≅ Y) {M : X.Modules} {N : Y.Modules}
    (e : M ≅ (Scheme.Modules.pullback φ.hom).obj N) : N ≅ (Scheme.Modules.pullback φ.inv).obj M :=
  (pullbackId Y).symm.app N ≪≫
    pullbackAlongFactorizationIso (𝟙 Y) φ.inv φ.hom φ.inv_hom_id N ≪≫
    (pullback φ.inv).mapIso e.symm

end AlgebraicGeometry.Scheme.Modules
