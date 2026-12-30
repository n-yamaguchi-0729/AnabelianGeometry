/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.MumfordTruncation
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.Algebra.Module.Projective
public import Nyll.SchemeTheory.Cohomology.Sheaves.CoherentBaseChange

/-!
# A finite free model over a local ring

The scalar extension of the relation module surjects onto every compatible
pair. This proves surjectivity on cycles and identifies the inverse image of
the boundaries. Flatness of the target supplies uniqueness on cycles.
-/

@[expose] public section

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace TwoChartCech_GrothendieckComplex_nonempty_of_isLocalRing

noncomputable section

open scoped TensorProduct

universe u

namespace TwoChartCech
open _root_.TwoChartCech
open _root_.TwoChartCech.Mumford

namespace Truncation

variable {R : Type u} [CommRing R]

variable {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
variable (d : C0 →ₗ[R] C1) [Module.Finite R (C1 ⧸ LinearMap.range d)]

theorem free_K0 [IsNoetherianRing R] [IsLocalRing R] [Module.Flat R C0] [Module.Flat R C1]
    [Module.Finite R (LinearMap.ker d)] : Module.Free R (K0 d) := by
  have : Module.Finite R (K0 d) := finite_K0 d
  have : Module.Projective R (K0 d) := projective_K0 d
  exact Module.free_of_flat_of_isLocalRing

/-- Use the relation module and its generator coordinates as the two terms. -/
def model [IsNoetherianRing R] [IsLocalRing R] [Module.Flat R C0] [Module.Flat R C1]
    [Module.Finite R (LinearMap.ker d)] : CoherentBaseChange.TwoTermComplex.{u, u} R := by
  have : Module.Finite R (K0 d) := finite_K0 d
  have : Module.Free R (K0 d) := free_K0 d
  exact { C0 := K0 d, C1 := Fin (rank d) → R, d := dK d }

section BaseChange

variable (A : Type u) [CommRing A] [Algebra R A]

theorem d_baseChange_comp_iota0_baseChange :
    (d.baseChange A) ∘ₗ ((ι0 d).baseChange A)
      = -(((lift d).baseChange A) ∘ₗ ((dK d).baseChange A)) := by
  have square := congrArg (fun f => LinearMap.baseChange A f) (Mumford.comm d)
  simpa only [LinearMap.baseChange_comp, Mumford.ι1_eq, LinearMap.baseChange_neg,
    LinearMap.neg_comp] using square

theorem mem_range_subtype_baseChange (w : A ⊗[R] (C0 × (Fin (rank d) → R))) :
    ((d.coprod (lift d)).baseChange A) w = 0 ↔ ∃ z, ((K0 d).subtype.baseChange A) z = w := by
  simp only [LinearMap.baseChange_eq_lTensor]
  exact lTensor_exact A (LinearMap.exact_subtype_ker_map (d.coprod (lift d)))
    (surjective_coprod d) w

theorem prodRight_apply_eq_baseChange {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (w : A ⊗[R] (M × N)) :
    (TensorProduct.prodRight R A A M N) w
      = (((LinearMap.fst R M N).baseChange A) w, ((LinearMap.snd R M N).baseChange A) w) := by
  induction w using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; rfl

theorem prodRight_subtype_baseChange (z : A ⊗[R] K0 d) :
    (TensorProduct.prodRight R A A C0 (Fin (rank d) → R)) (((K0 d).subtype.baseChange A) z)
      = (((ι0 d).baseChange A) z, ((dK d).baseChange A) z) := by
  rw [prodRight_apply_eq_baseChange]
  simp only [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]; rfl

theorem coprod_baseChange_apply (w : A ⊗[R] (C0 × (Fin (rank d) → R))) :
    ((d.coprod (lift d)).baseChange A) w
      = (d.baseChange A) ((TensorProduct.prodRight R A A C0 (Fin (rank d) → R)) w).1
        + ((lift d).baseChange A) ((TensorProduct.prodRight R A A C0 (Fin (rank d) → R)) w).2 := by
  have sum : d.coprod (lift d) = d.comp (LinearMap.fst R _ _) +
      (lift d).comp (LinearMap.snd R _ _) := rfl
  rw [prodRight_apply_eq_baseChange, sum, LinearMap.baseChange_add,
    LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.add_apply]; rfl

/-- Every compatible pair after scalar extension comes from a relation. -/
theorem liftPair (x : A ⊗[R] C0) (v : A ⊗[R] (Fin (rank d) → R))
    (compat : d.baseChange A x = (-lift d).baseChange A v) :
    ∃ z : A ⊗[R] K0 d, (ι0 d).baseChange A z = x ∧ (dK d).baseChange A z = v := by
  let e := TensorProduct.prodRight R A A C0 (Fin (rank d) → R)
  obtain ⟨p, hp⟩ := e.surjective (x,v)
  have killed : (d.coprod (lift d)).baseChange A p = 0 := by
    rw [coprod_baseChange_apply]
    change d.baseChange A (e p).1 + (lift d).baseChange A (e p).2 = 0
    rw [hp, compat, LinearMap.baseChange_neg, LinearMap.neg_apply, neg_add_cancel]
  obtain ⟨z, rfl⟩ := (mem_range_subtype_baseChange d A p).mp killed
  exact ⟨z, Prod.ext_iff.mp ((prodRight_subtype_baseChange d A z).symm.trans hp)⟩

theorem kerMap_surjective :
    Function.Surjective (kerMapBaseChange (dK d) d (ι0 d) (-(lift d)) (Mumford.comm d) A) := by
  intro x
  have compat : d.baseChange A x = (-lift d).baseChange A 0 :=
    (LinearMap.mem_ker.mp x.property).trans (map_zero _).symm
  obtain ⟨z, hx, hz⟩ := liftPair d A x 0 compat
  exact ⟨⟨z,hz⟩, Subtype.ext hx⟩

section Flat

variable [Module.Flat R C1]

theorem subtype_baseChange_injective :
    Function.Injective ((K0 d).subtype.baseChange A) := by
  have faithful := LinearMap.lTensor_injective_of_exact_of_flat (d.coprod (lift d))
    (surjective_coprod d) (K0 d).subtype Subtype.val_injective
    (LinearMap.exact_subtype_ker_map _) A
  simpa only [LinearMap.baseChange_eq_lTensor] using faithful

theorem kerMap_injective :
    Function.Injective (kerMapBaseChange (dK d) d (ι0 d) (-(lift d)) (Mumford.comm d) A) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have cycle : (dK d).baseChange A z = 0 := z.property
  have projection : (ι0 d).baseChange A z = 0 := congrArg Subtype.val hz
  apply Subtype.ext
  apply subtype_baseChange_injective d A
  apply (TensorProduct.prodRight R A A C0 (Fin (rank d) → R)).injective
  change _ = TensorProduct.prodRight R A A C0 (Fin (rank d) → R)
    ((K0 d).subtype.baseChange A 0)
  rw [prodRight_subtype_baseChange, projection, cycle, map_zero, map_zero]; rfl

end Flat

theorem cokerMap_surjective :
    Function.Surjective
      (cokerMapBaseChange (dK d) d (ι0 d) (-(lift d)) (Mumford.comm d) A) := by
  rw [← LinearMap.range_eq_top]
  unfold cokerMapBaseChange cokerMap
  rw [Submodule.range_mapQ]
  apply top_unique
  intro q _
  let D := LinearMap.range (d.baseChange A)
  obtain ⟨y, rfl⟩ := D.mkQ_surjective q
  obtain ⟨p, rfl⟩ := LinearMap.baseChange_surjective A (surjective_coprod d) y
  let a := TensorProduct.prodRight R A A C0 (Fin (rank d) → R) p
  refine ⟨(lift d).baseChange A a.2, ⟨-a.2, ?_⟩, ?_⟩
  · change (-lift d).baseChange A (-a.2) = _
    rw [LinearMap.baseChange_neg, LinearMap.neg_apply, map_neg, neg_neg]
  · have boundary : D.mkQ (d.baseChange A a.1) = 0 :=
      (Submodule.Quotient.mk_eq_zero D).mpr ⟨a.1, rfl⟩
    rw [coprod_baseChange_apply]
    change D.mkQ _ = D.mkQ (d.baseChange A a.1 + (lift d).baseChange A a.2)
    rw [map_add, boundary, zero_add]

theorem cokerMap_injective :
    Function.Injective
      (cokerMapBaseChange (dK d) d (ι0 d) (-(lift d)) (Mumford.comm d) A) := by
  rw [← LinearMap.ker_eq_bot]
  unfold cokerMapBaseChange cokerMap
  rw [Submodule.ker_mapQ]
  apply bot_unique
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨x, hx⟩ := (Submodule.mem_comap.mp hv)
  obtain ⟨z, _, hz⟩ := liftPair d A x v hx
  exact (Submodule.mem_bot _).mpr ((Submodule.Quotient.mk_eq_zero _).mpr ⟨z, hz⟩)

end BaseChange

/-- Assemble the comparison using the cycle and boundary calculations. -/
def grothendieckComplex [IsNoetherianRing R] [IsLocalRing R] [Module.Flat R C0] [Module.Flat R C1]
    [Module.Finite R (LinearMap.ker d)] : GrothendieckComplex d where
  G := model d
  ι0 := ι0 d
  ι1 := -(lift d)
  comm := Mumford.comm d
  bijective_kerMap A _ _ := ⟨kerMap_injective d A, kerMap_surjective d A⟩
  bijective_cokerMap A _ _ := ⟨cokerMap_injective d A, cokerMap_surjective d A⟩

end Truncation

theorem nonempty_of_isLocalRing' {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    [Module.Flat R C0] [Module.Flat R C1] (d : C0 →ₗ[R] C1)
    [Module.Finite R (LinearMap.ker d)] [Module.Finite R (C1 ⧸ LinearMap.range d)] :
    Nonempty (_root_.TwoChartCech.GrothendieckComplex d) :=
  ⟨Truncation.grothendieckComplex d⟩

end TwoChartCech

theorem _root_.TwoChartCech.GrothendieckComplex.nonempty_of_isLocalRing {R : Type u} [CommRing
    R] [IsNoetherianRing R]
    [IsLocalRing R] {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    [Module.Flat R C0] [Module.Flat R C1] (d : C0 →ₗ[R] C1)
    [Module.Finite R (LinearMap.ker d)] [Module.Finite R (C1 ⧸ LinearMap.range d)] :
    Nonempty (_root_.TwoChartCech.GrothendieckComplex d) :=
  TwoChartCech.nonempty_of_isLocalRing' d

end
end TwoChartCech_GrothendieckComplex_nonempty_of_isLocalRing
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
