/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.FullOuterPath
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.GeometricOuterOfSchemeIso

/-! # Passing from a relative Isom theorem to the unmarked outer class -/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.PreGaloisCategory

namespace AnabelianGeometry.ArithmeticIsomorphisms

variable (k : Type u) [Field k] [CharZero k] [Field.FG k]
    {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k)) [GeometricallyConnected g]
    {Ω Λ : Type u} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)

local notation "p" => arithmeticFundamentalGroupHom k (AlgebraicClosure k) f x
local notation "q" => arithmeticFundamentalGroupHom k (AlgebraicClosure k) g y

/-- When both representatives preserve the arithmetic projection, the
full class of a scheme isomorphism detects its geometric outer class. -/
theorem fullOuterOfSchemeIso_eq_iff_geometric (I : X ≅ Y) (hI : I.hom ≫ g = f)
    (e : OverQuotientEquiv (p).toMonoidHom (q).toMonoidHom) :
    FullOuterEquiv.ofSchemeIso x y I = FullOuterEquiv.mk e.val ↔
      geometricOuterOfSchemeIso k f g x y I hI = OuterEquiv.mk e := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := (FullOuterEquiv.ofSchemeIso_eq_mk_iff_exists_path x y I e.val).mp h
    exact geometricOuterOfSchemeIso_eq_mk k f g x y inferInstance I hI e t ht
  · intro h
    obtain ⟨u, ⟨t, ht⟩, hu⟩ :=
      exists_arithmetic_groupEquiv_of_schemeIso k (AlgebraicClosure k) f g I hI x y
    let e₀ : OverQuotientEquiv (p).toMonoidHom (q).toMonoidHom := ⟨u, hu⟩
    have h₀ := geometricOuterOfSchemeIso_eq_mk k f g x y inferInstance I hI e₀ t ht
    obtain ⟨c, -, hc⟩ := (OuterEquiv.mk_eq_mk_iff e₀ e).mp (h₀.symm.trans h)
    exact ((FullOuterEquiv.ofSchemeIso_eq_mk_iff_exists_path x y I u).mpr ⟨t, ht⟩).trans
      ((FullOuterEquiv.mk_eq_mk_iff u e.val).mpr ⟨c, hc⟩)

/-- A bijection over the ground field gives a unique underlying scheme
isomorphism in the full outer class of each marked representative. -/
theorem existsUnique_fullOuter_of_relative_bijective
    (h : Function.Bijective (fun I : Over.mk f ≅ Over.mk g ↦
      geometricOuterOfSchemeIso k f g x y ((Over.forget _).mapIso I) I.hom.w))
    (e : OverQuotientEquiv (p).toMonoidHom (q).toMonoidHom) :
    ∃! I : X ≅ Y, I.hom ≫ g = f ∧ FullOuterEquiv.ofSchemeIso x y I = FullOuterEquiv.mk e.val := by
  obtain ⟨I, hI⟩ := h.2 (OuterEquiv.mk e)
  let F := Over.forget (Spec (.of k))
  refine ⟨F.mapIso I, ⟨I.hom.w,
    (fullOuterOfSchemeIso_eq_iff_geometric k f g x y (F.mapIso I) I.hom.w e).mpr hI⟩, ?_⟩
  rintro J ⟨hJ, he⟩
  have h' := (fullOuterOfSchemeIso_eq_iff_geometric k f g x y J hJ e).mp he
  let J' : Over.mk f ≅ Over.mk g := Over.isoMk J hJ
  have hEq : J' = I := h.1 (h'.trans hI.symm)
  exact congrArg F.mapIso hEq

end AnabelianGeometry.ArithmeticIsomorphisms
