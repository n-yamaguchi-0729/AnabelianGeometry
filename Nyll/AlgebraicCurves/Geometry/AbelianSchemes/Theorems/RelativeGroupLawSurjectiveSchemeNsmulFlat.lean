/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.GroupLaw.RelativeGroupLawGrpObj

import StacksFrontier.AlgebraicGeometry.GroupScheme.OverFieldProperties.OpenImage

/-! # Flat multiplication on irreducible group schemes -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace GoodReductionJacobian.RelativeGroupLaw

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (.of R)}
  (G : RelativeGroupLaw R f)

theorem nsmul_mul (hc : G.IsCommutative) {T : Scheme.{u}} (t : T ⟶ Spec (.of R))
    (n : ℕ) (x y : SchemeHomOver t f) :
    G.nsmul t n (G.mul t x y) = G.mul t (G.nsmul t n x) (G.nsmul t n y) := by
  let := G.pointGroup t
  have comm : Commute x y := hc t x y
  exact comm.mul_pow n

/-- Evaluate the actual multiplication morphism, then check that it preserves
the universal product and the unit. -/
private theorem isMonHom_multiplication (hc : G.IsCommutative) (n : ℕ) :
    let := G.grpObjOverMk
    IsMonHom (Over.homMk (G.schemeNsmul n) (G.schemeNsmul_over n) :
      Over.mk f ⟶ Over.mk f) := by
  intro _inst
  let m : Over.mk f ⟶ Over.mk f := Over.homMk (G.schemeNsmul n) (G.schemeNsmul_over n)
  have ev (T : Over (Spec (.of R))) (a : T ⟶ Over.mk f) :
      overHomEquivSchemeHomOver T f (a ≫ m) =
        G.nsmul T.hom n (overHomEquivSchemeHomOver T f a) :=
    Subtype.ext (G.nsmul_point_coe n (overHomEquivSchemeHomOver T f a)).symm
  have unit (T : Over (Spec (.of R))) : (1 : T ⟶ Over.mk f) ≫ m = 1 := by
    apply (overHomEquivSchemeHomOver T f).injective
    rw [ev, G.overHomEquivSchemeHomOver_one, G.nsmul_unit]
  have prod (T : Over (Spec (.of R))) (a b : T ⟶ Over.mk f) :
      (a * b) ≫ m = (a ≫ m) * (b ≫ m) := by
    apply (overHomEquivSchemeHomOver T f).injective
    rw [ev, G.overHomEquivSchemeHomOver_mul, G.overHomEquivSchemeHomOver_mul, ev, ev]
    exact G.nsmul_mul hc T.hom n _ _
  constructor
  · simpa only [Hom.one_def, toUnit_unit, Category.id_comp] using
      unit (𝟙_ (Over (Spec (.of R))))
  · simpa only [Hom.mul_def, lift_fst_snd, Category.id_comp, lift_fst_comp_snd_comp] using
      prod (Over.mk f ⊗ Over.mk f) (fst (Over.mk f) (Over.mk f)) (snd (Over.mk f) (Over.mk f))

theorem surjective_schemeNsmul_of_flat_of_field
    {k : Type u} [Field k] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType f] [IrreducibleSpace A]
    (G : RelativeGroupLaw k f)
    (hc : G.IsCommutative)
    (n : ℕ) [Flat (G.schemeNsmul n)] :
    Surjective (G.schemeNsmul n) := by
  have : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian f
  have : LocallyOfFiniteType (G.schemeNsmul n ≫ f) := by
    rw [G.schemeNsmul_over]
    infer_instance
  have : LocallyOfFiniteType (G.schemeNsmul n) :=
    locallyOfFiniteType_of_comp _ f
  let := G.grpObjOverMk
  let m : Over.mk f ⟶ Over.mk f := Over.homMk (G.schemeNsmul n) (G.schemeNsmul_over n)
  have : IsMonHom m := G.isMonHom_multiplication hc n
  let endo : Grp.mk (Over.mk f) ⟶ Grp.mk (Over.mk f) := Grp.homMk m
  have op : IsOpen (Set.range (G.schemeNsmul n).base) :=
    (G.schemeNsmul n).isOpenMap.isOpen_range
  have cl : IsClopen (Set.range (G.schemeNsmul n).base) :=
    ⟨isClosed_range_of_isOpen endo op, op⟩
  exact ⟨Set.range_eq_univ.mp (cl.eq_univ (Set.range_nonempty _))⟩

end GoodReductionJacobian.RelativeGroupLaw

namespace AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace RelativeGroupLaw_surjective_schemeNsmul_of_flat_of_field
namespace GoodReductionJacobian.RelativeGroupLaw

export _root_.GoodReductionJacobian.RelativeGroupLaw (nsmul_mul)

end GoodReductionJacobian.RelativeGroupLaw
end RelativeGroupLaw_surjective_schemeNsmul_of_flat_of_field
end AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
