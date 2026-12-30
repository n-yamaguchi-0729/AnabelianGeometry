/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.Absolute.FullComparison
public import Nyll.AnabelianGeometry.GrothendieckConjecture.Absolute.FullBaseUniqueness
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.FullOuterOverBase

/-! # Absolute full Isom from relative reconstruction -/

@[expose] public section

universe u

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.PreGaloisCategory AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.Absolute

variable {k l : Type u} [Field k] [Field l] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of l))

/-- A contravariant field isomorphism together with an isomorphism of
schemes lying over it. The underlying schemes do not change. -/
abbrev SemilinearIso :=
  {i : (l ≃+* k) × (X ≅ Y) // i.2.hom ≫ changeField i.1 g = f}

variable {f g} in
/-- Equivalently, the original structure maps commute over the morphism
of spectra induced by the recovered field isomorphism. -/
theorem SemilinearIso.commutes (i : SemilinearIso f g) :
    i.val.2.hom ≫ g = f ≫ Spec.map (CommRingCat.ofHom i.val.1.toRingHom) := by
  let a := Scheme.Spec.mapIso i.val.1.symm.toCommRingCatIso.op
  have h : i.val.2.hom ≫ g ≫ a.hom = f := i.property
  exact (a.eq_comp_inv).mpr ((Category.assoc _ _ _).trans h)

variable [CharZero k] [CharZero l] [Field.FG k] [Field.FG l]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    [ConnectedSpace X] [ConnectedSpace Y]
    [SmoothOfRelativeDimension 1 f] [SmoothOfRelativeDimension 1 g]
    [GeometricallyConnected f] [GeometricallyConnected g]
    {Ω Λ : Type u} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)

/-- It suffices to have relative Isom after each possible identification
of the two fields, at any one pair of geometric points. These points can
depend on the field map. The resulting bijection is valid at arbitrary
points and the target is the entire unmarked outer isomorphism set. -/
theorem fullSemilinear_bijective
    (hrel : ∀ r : l ≃+* k,
      ∃ (g' : Y ⟶ Spec (.of k)) (_ : GeometricallyConnected g')
        (Ω' Λ' : Type u) (_ : Field Ω') (_ : Field Λ') (_ : IsSepClosed Ω') (_ : IsSepClosed Λ')
        (x' : Spec (.of Ω') ⟶ X) (y' : Spec (.of Λ') ⟶ Y),
        g' = changeField r g ∧
        Function.Bijective (fun I : Over.mk f ≅ Over.mk g' ↦
          geometricOuterOfSchemeIso k f g' x' y' ((Over.forget _).mapIso I) I.hom.w)) :
    Function.Bijective (fun i : SemilinearIso f g ↦ FullOuterEquiv.ofSchemeIso x y i.val.2) := by
  apply (Function.bijective_iff_existsUnique _).mpr
  intro o
  obtain ⟨e, rfl⟩ := FullOuterEquiv.mk_surjective o
  let A := AlgebraicClosure k
  let B := AlgebraicClosure l
  obtain ⟨φ, ⟨hφ, hcmp⟩, -⟩ := fullComparison k A l B f g x y e
  let r := base φ
  obtain ⟨g', _, Ω', Λ', _, _, _, _, x', y', hg, hbij⟩ := hrel r
  obtain ⟨s, hs⟩ := exists_arithmetic_preserving_fiberIso k A f x' x
  obtain ⟨t, ht⟩ := hcmp g' hg y'
  let p := arithmeticFundamentalGroupHom k A f x'
  let q := arithmeticFundamentalGroupHom k A g' y'
  let e' : OverQuotientEquiv p.toMonoidHom q.toMonoidHom :=
    ⟨((continuousConjAut s).trans e).trans (continuousConjAut t),
      fun z ↦ (ht (continuousConjAut s z)).trans (hs z)⟩
  have hchange (I : X ≅ Y) :
      FullOuterEquiv.ofSchemeIso x' y' I = FullOuterEquiv.mk e'.val ↔
        FullOuterEquiv.ofSchemeIso x y I = FullOuterEquiv.mk e :=
    FullOuterEquiv.ofSchemeIso_eq_repoint_iff x y I s t e
  obtain ⟨I, ⟨hI, hclass⟩, hu⟩ :=
    existsUnique_fullOuter_of_relative_bijective k f g' x' y' hbij e'
  refine ⟨⟨⟨r, I⟩, by change I.hom ≫ changeField r g = f; rwa [← hg]⟩,
    (hchange I).mp hclass, ?_⟩
  rintro ⟨⟨r', J⟩, hJ⟩ hclass'
  have hr : r' = r := (base_eq_of_fullOuter f g x y e φ hφ r' J hJ hclass').symm
  subst r'
  have hJI : J = I := hu J ⟨by rw [hg]; exact hJ, (hchange J).mpr hclass'⟩
  subst J
  rfl

end AnabelianGeometry.Absolute
