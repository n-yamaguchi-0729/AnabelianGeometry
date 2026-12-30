/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticExactSequence
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
import Nyll.SchemeTheory.CategoryTheory.MorphismPropertyPullbackIso

/-!
# The geometric kernel for any Cartesian presentation of a constant extension
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

universe u

variable {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  {k L : Type u} [Field k] [Field L] [Algebra k L] [IsSepClosure k L]

attribute [local instance] finiteEtaleOverCategory finiteEtaleHasPullbacksAlong
  finiteEtaleIsStableUnderBaseChangeAlong

private theorem pointed_exact [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k))
    [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
    (w : Spec (.of Ω) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)
    (z : Spec (.of Ω) ⟶ X) (hz : w ≫ Limits.pullback.snd _ f = z) :
    let j := pointedFundamentalGroupHom (Limits.pullback.snd _ f) w z hz
    Function.Injective j ∧ (arithmeticFundamentalGroupHom k L f z).toMonoidHom.ker =
      j.toMonoidHom.range := by
  subst z
  have h := arithmetic_exactSequence_of_isSepClosure k L X f w
  exact ⟨h.1, h.2.2⟩

/-- Both the inclusion and its image in the arithmetic exact sequence,
without replacing the source point by an unspecified geometric point. -/
theorem exact_of_pullback [CompactSpace X] [QuasiSeparatedSpace X] [ConnectedSpace Y]
    (f : X ⟶ Spec (.of k)) (p : Y ⟶ X) (q : Y ⟶ Spec (.of L))
    (s : IsPullback q p (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)
    (x : Spec (.of Ω) ⟶ Y) :
    Function.Injective (fundamentalGroupHom p x) ∧
      (arithmeticFundamentalGroupHom k L f (x ≫ p)).toMonoidHom.ker =
        (fundamentalGroupHom p x).toMonoidHom.range := by
  let e := s.isoPullback
  let r := Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k L))) f
  have hr : e.hom ≫ r = p := s.isoPullback_hom_snd
  have : ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f) :=
    e.hom.homeomorph.connectedSpace_iff.mp inferInstance
  let w := x ≫ e.hom
  have hz : w ≫ r = x ≫ p := (Category.assoc x e.hom r).trans (congrArg (x ≫ ·) hr)
  let j := pointedFundamentalGroupHom r w (x ≫ p) hz
  let m := fundamentalGroupHom e.hom x
  let E : FiniteEtale (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f) ≌
      FiniteEtale Y := MorphismProperty.Over.pullbackIso
        (@IsFiniteEtale : MorphismProperty Scheme.{u}) ⊤ e.symm
  have : (pullback e.hom).IsEquivalence := E.isEquivalence_functor
  have hm : Function.Bijective m := fundamentalGroupHom_bijective_of_pullback_isEquivalence _ _
  have hj : Function.Injective j ∧
      (arithmeticFundamentalGroupHom k L f (x ≫ p)).toMonoidHom.ker = j.toMonoidHom.range :=
    pointed_exact f w (x ≫ p) hz
  have he : j.comp m = fundamentalGroupHom p x := by
    have hc := pointedFundamentalGroupHom_comp e.hom r x w (x ≫ p) rfl hz
    simp only [hr] at hc
    exact hc
  rw [← he, hj.2]
  refine ⟨hj.1.comp hm.1, ?_⟩
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨c, rfl⟩ := hm.2 b
    exact ⟨c, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨m b, rfl⟩

end Nyll.ModuliOfCurves.Belyi
