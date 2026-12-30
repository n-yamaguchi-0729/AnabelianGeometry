/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCover
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverImage
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso

/-! # Stabilizers of the actual covering points under change of fibre functor -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- A change of geometric fibre functor pulls back the pointed stabilizer
through the same continuous conjugation equivalence. -/
theorem stabilizer_of_fiberIso_inv
    {S : Scheme.{u}} [ConnectedSpace S] (A : FiniteEtale S)
    {Ω Λ : Type u} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ S) (y : Spec (.of Λ) ⟶ S)
    (s : fiber x ≅ fiber y) (w : (fiber y).obj A) :
    MulAction.stabilizer π₁ᵉᵗ(x) ((s.app A).inv w) =
      (MulAction.stabilizer π₁ᵉᵗ(y) w).comap
        (continuousConjAut s).toMulEquiv.toMonoidHom := by
  let e := (s.app A).hom
  let w' := (s.app A).inv w
  have hw : e w' = w := FintypeCat.inv_hom_id_apply (s.app A) w
  ext z
  change z • w' = w' ↔ continuousConjAut s z • w = w
  have hComm : e (z • w') = continuousConjAut s z • e w' := by
    have h : z.asIso.hom ≫ s.hom = s.hom ≫ (s.conjAut z).asIso.hom := by
      rw [Iso.conjAut_hom, Iso.conj_apply_asHom, Iso.hom_inv_id_assoc]
      rfl
    exact ConcreteCategory.congr_hom
      (congrArg (fun n : fiber x ⟶ fiber y => n.app A) h) w'
  rw [← hw]
  constructor
  · intro hz
    exact hComm.symm.trans (congrArg e hz)
  · intro hz
    exact (ConcreteCategory.bijective_of_isIso e).injective (hComm.trans hz)

/-- The stabilizer of the transported covering point is the range of the
literal covering homomorphism followed by the given fibre comparison. -/
theorem stabilizer_range_of_cover_path
    {S : Scheme.{u}} [ConnectedSpace S] (A : FiniteEtale S)
    {Ω Λ : Type u} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (a : Spec (.of Ω) ⟶ A.left) (x : Spec (.of Λ) ⟶ S)
    (s : fiber (a ≫ A.hom) ≅ fiber x) :
    MulAction.stabilizer π₁ᵉᵗ(x) (s.hom.app A (liftedFiberPointOverComposite A a)) =
      ((continuousConjAut s).toMonoidHom.comp (fundamentalGroupHom A.hom a).toMonoidHom).range := by
  let e := continuousConjAut s
  let g := (fundamentalGroupHom A.hom a).toMonoidHom
  let w := liftedFiberPointOverComposite A a
  have h : MulAction.stabilizer π₁ᵉᵗ(x) (s.hom.app A w) =
      (MulAction.stabilizer π₁ᵉᵗ(a ≫ A.hom) w).comap e.symm.toMonoidHom :=
    stabilizer_of_fiberIso_inv A x (a ≫ A.hom) s.symm w
  have hr : g.range = MulAction.stabilizer π₁ᵉᵗ(a ≫ A.hom) w :=
    pointedFundamentalGroupHom_range_eq_stabilizer A a (a ≫ A.hom) rfl
  exact h.trans ((congrArg (Subgroup.comap e.symm.toMonoidHom) hr.symm).trans
    ((Subgroup.map_equiv_eq_comap_symm e.toMulEquiv g.range).symm.trans
      (MonoidHom.range_comp e.toMonoidHom g).symm))

end AlgebraicGeometry.FiniteEtale
