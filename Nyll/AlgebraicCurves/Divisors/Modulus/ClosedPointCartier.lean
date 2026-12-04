/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Modulus.ModulusResidue
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealComapOpenImmersion
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-! # Cartier ideals of closed points over the ground field -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicCurve.Modulus

/-- The reduced ideal of a closed point is the kernel of its residue point,
over its actual residue field. -/
theorem fromSpecResidueField_ker_eq_closedPointIdeal {X : Scheme.{u}} (x : X)
    (hx : IsClosed ({x} : Set X)) :
    (X.fromSpecResidueField x).ker = closedPointIdeal x hx := by
  rw [closedPointIdeal, ← Scheme.IdealSheafData.map_bot,
    ← Scheme.nilradical_eq_bot (X := Spec (X.residueField x)),
    ← Scheme.IdealSheafData.vanishingIdeal_top,
    Scheme.IdealSheafData.map_vanishingIdeal]
  congr 1
  apply TopologicalSpace.Closeds.ext
  change closure ((X.fromSpecResidueField x) '' Set.univ) = {x}
  rw [Set.image_univ, X.range_fromSpecResidueField, hx.closure_eq]

/-- The closed-point ideal agrees with the original rational-point kernel
when the base field is algebraically closed. -/
theorem pointOfClosedPoint_ker_eq_closedPointIdeal
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    (c : X ⟶ Spec (.of K)) [LocallyOfFiniteType c]
    (x : X) (hx : IsClosed ({x} : Set X)) :
    (pointOfClosedPoint c x hx).ker = closedPointIdeal x hx := by
  rw [pointOfClosedPoint, Scheme.Hom.ker_comp_of_isIso,
    fromSpecResidueField_ker_eq_closedPointIdeal]

variable {K : Type u} [Field K] {X : Scheme.{u}} (c : X ⟶ Spec (.of K))
  [IsProper c] [SmoothOfRelativeDimension 1 c]

include c in
/-- Any ideal of finite support on a smooth proper curve is Cartier. -/
theorem isInvertible_of_finite_support (I : X.IdealSheafData)
    (hI : (I.support : Set X).Finite) : I.IsInvertible := by
  let p := pullback.fst c (𝟙 (Spec (.of K)))
  have hpfin : ((I.comap p).support : Set ↥(pullback c (𝟙 (Spec (.of K))))).Finite := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hI.preimage p.isOpenEmbedding.injective.injOn
  obtain ⟨_, E, hE⟩ := RelEffCartierDiv.exists_I_eq_of_isProper_of_support_finite
    (𝟙 (Spec (.of K))) (I.comap p) hpfin
  have hinv : (I.comap p).IsInvertible := hE ▸ E.isInvertible_I
  have h := hinv.comap_of_isOpenImmersion (inv p)
  rwa [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id] at h

include c in
/-- Closed points define Cartier ideals without a rationality assumption. -/
theorem closedPointIdeal_isInvertible (x : X) (hx : IsClosed ({x} : Set X)) :
    (closedPointIdeal x hx).IsInvertible := by
  apply isInvertible_of_finite_support c
  rw [closedPointIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact Set.finite_singleton x

omit [IsProper c] [SmoothOfRelativeDimension 1 c] in
/-- The closed-point subscheme is finite over the ground field and has rank
equal to the degree of its actual residue field. -/
theorem closedPointIdeal_finite_and_finrank [LocallyOfFiniteType c]
    (x : X) (hx : IsClosed ({x} : Set X)) :
    let _ : Algebra K (X.residueField x) := (residueBase c x).toAlgebra
    let g := (closedPointIdeal x hx).subschemeι ≫ c
    IsFinite g ∧ ∀ t : Spec (.of K), g.finrank t = Module.finrank K (X.residueField x) := by
  intro coefficient g
  let p := X.fromSpecResidueField x
  let I := closedPointIdeal x hx
  have : IsClosedImmersion p := isClosed_singleton_iff_isClosedImmersion.mp hx
  have hk : I.subschemeι.ker = p.ker :=
    I.ker_subschemeι.trans (fromSpecResidueField_ker_eq_closedPointIdeal x hx).symm
  let e := IsClosedImmersion.lift I.subschemeι p hk.le
  have : IsIso e := IsClosedImmersion.isIso_lift I.subschemeι p hk
  have he : e ≫ I.subschemeι = p := IsClosedImmersion.lift_fac I.subschemeι p hk.le
  have hc : e ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K (X.residueField x))) := by
    change e ≫ I.subschemeι ≫ c = _
    rw [← Category.assoc, he, fromSpecResidueField_comp_residueBase]
  have : Module.Finite K (X.residueField x) := residueBase_finite c x hx
  have : IsFinite (e ≫ g) := by
    rw [hc]
    exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsFinite g := by
    have hf : IsFinite (inv e ≫ e ≫ g) := inferInstance
    rwa [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] at hf
  refine ⟨inferInstance, fun t => ?_⟩
  rw [← Scheme.Hom.finrank_comp_left_of_isIso e g, hc,
    Scheme.Hom.finrank_SpecMap_algebraMap K (X.residueField x) t,
    Module.rankAtStalk_eq_finrank_of_free]
  rfl

end AlgebraicCurve.Modulus
