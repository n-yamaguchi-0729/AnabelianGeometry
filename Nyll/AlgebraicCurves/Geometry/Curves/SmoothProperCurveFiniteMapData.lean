/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.PolynomialAlgebra
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-! # A pair of reciprocal functions on an ordered affine cover

Chart zero contains the marked section. Chart one is its complement, where
the finite coordinate is evaluated to form each level algebra.
-/

@[expose] public noncomputable section

open CategoryTheory NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.SmoothProperCurve

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))

open Polynomial in
theorem polynomialFinite {A : Type u} [CommRing A] [Algebra R A]
    (L : Type u) [CommRing L] [Algebra R L] (a : A)
      (h : (aeval a : R[X] →ₐ[R] A).toRingHom.Finite) :
    (aeval ((1 : L) ⊗ₜ[R] a) : L[X] →ₐ[L] L ⊗[R] A).toRingHom.Finite := by
  let p : R[X] →ₐ[R] A := aeval a
  let e := polyEquivTensor' R L
  let t := Algebra.TensorProduct.map (AlgHom.id L L) p
  have eq : (aeval ((1 : L) ⊗ₜ[R] a) : L[X] →ₐ[L] L ⊗[R] A) = t.comp e.toAlgHom := by
    apply Polynomial.algHom_ext
    change (aeval ((1 : L) ⊗ₜ[R] a) : L[X] →ₐ[L] L ⊗[R] A) X = t (polyEquivTensor R L X)
    simp only [p, t, polyEquivTensor_apply, eval₂_X, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, aeval_X]
  rw [eq]
  have ht : t.toRingHom.Finite :=
    RingHom.Finite.tensorProductMap (f := AlgHom.id R L) (g := p) (RingHom.Finite.id L) h
  exact ht.comp e.toRingEquiv.finite

/-- Level of a coordinate after extending the base. -/
abbrev coordinateLevel {U : C.Opens} (x : Γ(C, U))
    {S : Type u} [CommRing S] [Algebra R S] (s : S) :=
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U
  S ⊗[R] Γ(C, U) ⧸ Ideal.span {(1 : S) ⊗ₜ[R] x - s ⊗ₜ[R] (1 : Γ(C, U))}

/-- Finiteness condition for a coordinate. -/
abbrev finiteCoordinate {U : C.Opens} (x : Γ(C, U)) : Prop :=
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U
  (Polynomial.aeval x : Polynomial R →ₐ[R] Γ(C, U)).toRingHom.Finite

/-- Constant rank of the coordinate levels. -/
abbrev constantLevelRank {U : C.Opens} (x : Γ(C, U)) (m : ℕ) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalRing S] (s : S),
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U
    Module.Finite S (coordinateLevel c x s) ∧ Module.Free S (coordinateLevel c x s) ∧
      Module.finrank S (coordinateLevel c x s) = m

/-- Two affine charts with reciprocal finite coordinates. -/
structure FiniteMapData (ε : SchemeHomOver (𝟙 _) c) where
  /-- Affine charts of the curve. -/
  atlas : C.TwoAffineOpenCover
  /-- The second chart omits exactly the marked section. -/
  outside : (atlas.U1 : Set C) = (Set.range ε.val.base)ᶜ
  /-- Coordinate away from the marked section. -/
  f : Γ(C, atlas.U1)
  /-- Reciprocal coordinate on the first chart. -/
  g : Γ(C, atlas.U0)
  /-- The common open is principal in both charts. -/
  overlap : atlas.U1 ⊓ atlas.U0 = C.basicOpen f ∧ C.basicOpen f = C.basicOpen g
  /-- The restricted coordinates multiply to one. -/
  res_f_mul_res_g :
    (C.presheaf.map (homOfLE (inf_le_left : atlas.U1 ⊓ atlas.U0 ≤ atlas.U1)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : atlas.U1 ⊓ atlas.U0 ≤ atlas.U0)).op).hom g = 1
  /-- Finiteness of both coordinates. -/
  finitePair : finiteCoordinate c f ∧ finiteCoordinate c g
  /-- Rank of the coordinate levels. -/
  m : ℕ
  /-- The first coordinate has the prescribed constant rank. -/
  rank : constantLevelRank c f m

namespace FiniteMapData

variable {c} {ε : SchemeHomOver (𝟙 _) c} (F : FiniteMapData c ε)

/-- First open of the chosen atlas. -/
abbrev U := F.atlas.U1
/-- Second open of the chosen atlas. -/
abbrev V := F.atlas.U0
/-- Affine cover associated to the finite map. -/
def twoAffineOpenCover := F.atlas

@[simp] theorem twoAffineOpenCover_U0 : F.twoAffineOpenCover.U0 = F.V := rfl
@[simp] theorem twoAffineOpenCover_U1 : F.twoAffineOpenCover.U1 = F.U := rfl
theorem isAffineOpen_U : IsAffineOpen F.U := F.atlas.isAffineOpen_U1
theorem isAffineOpen_V : IsAffineOpen F.V := F.atlas.isAffineOpen_U0
theorem sup_eq_top : F.U ⊔ F.V = ⊤ := (sup_comm _ _).trans F.atlas.sup_eq_top
theorem isAffineOpen_inf : IsAffineOpen (F.U ⊓ F.V) :=
  by rw [inf_comm]; exact F.atlas.isAffineOpen_inf

theorem coe_U_eq_compl : (F.U : Set C) = (Set.range ε.val.base)ᶜ := F.outside

theorem mem_U_iff (x : C) : x ∈ F.U ↔ x ∉ Set.range ε.val.base :=
  Set.ext_iff.mp F.outside x

theorem range_subset_V : Set.range ε.val.base ⊆ (F.V : Set C) := by
  intro x hx
  have both : x ∈ F.V ⊔ F.U := by
    rw [show F.V ⊔ F.U = ⊤ from F.atlas.sup_eq_top]
    trivial
  exact (TopologicalSpace.Opens.mem_sup.mp both).resolve_right
    (fun hu => (F.mem_U_iff x).mp hu hx)

theorem range_subset_twoAffineOpenCover_U0 :
    Set.range ε.val.base ⊆ (F.twoAffineOpenCover.U0 : Set C) := F.range_subset_V

theorem twoAffineOpenCover_U1_eq_compl :
    (F.twoAffineOpenCover.U1 : Set C) = (Set.range ε.val.base)ᶜ := F.outside

theorem inf_eq_basicOpen : F.U ⊓ F.V = C.basicOpen F.f := F.overlap.1
theorem basicOpen_f_eq_basicOpen_g : C.basicOpen F.f = C.basicOpen F.g := F.overlap.2
theorem inf_eq_basicOpen_g : F.U ⊓ F.V = C.basicOpen F.g := F.overlap.1.trans F.overlap.2

theorem finite_f : finiteCoordinate c F.f := F.finitePair.1
theorem finite_g : finiteCoordinate c F.g := F.finitePair.2

theorem moduleFinite_U :
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom c F.U
    let _ := (Polynomial.aeval F.f : Polynomial R →ₐ[R] Γ(C, F.U)).toRingHom.toAlgebra
    Module.Finite (Polynomial R) Γ(C, F.U) := F.finite_f

theorem moduleFinite_V :
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom c F.V
    let _ := (Polynomial.aeval F.g : Polynomial R →ₐ[R] Γ(C, F.V)).toRingHom.toAlgebra
    Module.Finite (Polynomial R) Γ(C, F.V) := F.finite_g

variable (S : Type u) [CommRing S] [Algebra R S] [IsLocalRing S] (s : S)

theorem levelSet_free :
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom c F.U
    Module.Finite S (coordinateLevel c F.f s) ∧ Module.Free S (coordinateLevel c F.f s) ∧
      Module.finrank S (coordinateLevel c F.f s) = F.m := F.rank S s

theorem levelSet_finite :
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom c F.U
    Module.Finite S (coordinateLevel c F.f s) := (F.levelSet_free S s).1

theorem levelSet_finrank_eq :
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom c F.U
    Module.finrank S (coordinateLevel c F.f s) = F.m := (F.levelSet_free S s).2.2

/-- Generic étaleness of the coordinate levels. -/
def LevelSetsGenericallyEtale : Prop :=
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom c F.U
  ∃ d : Polynomial R, (∃ j, IsUnit (d.coeff j)) ∧
    ∀ (A : Type u) [CommRing A] [Algebra R A] [IsLocalRing A] [IsLocalHom (algebraMap R A)]
      (a : A), IsUnit (Polynomial.aeval a d) → Algebra.Etale A (coordinateLevel c F.f a)

end FiniteMapData

end AlgebraicGeometry.SmoothProperCurve
