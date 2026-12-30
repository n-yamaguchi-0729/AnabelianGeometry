/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Divisors.ArithmeticBoundaryEtale
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.IdealSheafStalkSupport
import Nyll.SchemeTheory.Affine.ClosedBaseChangeSections
import StacksFrontier.AlgebraicGeometry.Flatness.StalkIdealSheaf

/-!
# The local rings of a closed subscheme

The kernel of the stalk map of a closed immersion is the stalk ideal of
its defining ideal sheaf. Thus the actual local ring of a closed subscheme
is the quotient of the ambient local ring by its stalk ideal.

The comparison is obtained by localizing the surjective map on sections
over an affine neighbourhood. In particular, the Stacks equivalence `subschemeStalkRingEquiv` is
induced by the actual stalk map of the closed immersion.

After base change along a surjection, this kernel extends the kernel of the original
coefficient map.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The ideal of a closed immersion localizes to the kernel of its stalk map. -/
theorem ker_stalkMap_eq_stalkIdeal {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] (x : X) :
    RingHom.ker (f.stalkMap x).hom = f.ker.stalkIdeal (f x) := by
  obtain ⟨U, hU, hxU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := Y) (U := ⊤) (x := f x)
      (show f x ∈ (⊤ : Y.Opens) from trivial)
  have hsurj : Function.Surjective (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom := by
    rw [Scheme.Hom.appLE_eq_app]
    exact f.app_surjective U hU
  rw [f.ker.stalkIdeal_eq_map_ideal (f x) ⟨U, hU⟩ hxU, f.ker_apply]
  simpa only [Scheme.Hom.appLE_eq_app] using
    Stacks.Flatness.ker_stalkMap_eq_map_germ f hU (hU.preimage f) le_rfl hxU hxU hsurj

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

/-- The stalk map in a closed base change is surjective and its kernel is the
extension of the original coefficient kernel. -/
theorem stalkMap_surjective_and_ker_stalkMap_eq_map_ker_of_isPullback_of_surjective
    {O κ : Type u} [CommRing O] [CommRing κ] (q : O →+* κ) (hq : Function.Surjective q)
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of O)) (g : Y ⟶ X) (t : Y ⟶ Spec (CommRingCat.of
      κ))
    (H : IsPullback g t f (Spec.map (CommRingCat.ofHom q))) (y : Y) :
    Function.Surjective (g.stalkMap y).hom ∧
      RingHom.ker (g.stalkMap y).hom =
        Ideal.map ((X.presheaf.germ ⊤ (g.base y) trivial).hom.comp
          ((f.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom)) (RingHom.ker q) := by
  have hqClosed : IsClosedImmersion (Spec.map (CommRingCat.ofHom q)) :=
    IsClosedImmersion.spec_of_surjective _ hq
  have : IsClosedImmersion g :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) H.flip hqClosed
  refine ⟨g.stalkMap_surjective y, ?_⟩
  obtain ⟨U, hU, hxU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (x := g.base y) (U := ⊤) trivial
  have hcoeff : (X.presheaf.germ U (g.base y) hxU).hom.comp
      (f.constToPresheaf.app (op U)).hom =
      (X.presheaf.germ ⊤ (g.base y) trivial).hom.comp
        (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom) := by
    apply RingHom.ext
    intro a
    exact TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (le_top : U ≤ ⊤))
      (g.base y) hxU (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom a))
  rw [g.ker_stalkMap_eq_stalkIdeal y, g.ker.stalkIdeal_eq_map_ideal (g y) ⟨U, hU⟩ hxU,
    g.ker_apply,
    f.ker_app_of_closed_baseChange t g (CommRingCat.ofHom q) H hq U hU, Ideal.map_map, hcoeff]
  rfl

end AlgebraicGeometry
