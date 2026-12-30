/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Ramification.PullbackOfPointModuleIsoFoldrPowRamificationIndex
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SignedProduct

/-! # Signed point divisors under finite maps of curves

The two lists can contain repeated points and cancelling contributions.
Compare their products by clearing the two denominators before applying
any identification of modules.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

universe u v

namespace AlgebraicCurve.CurveModel

open Scheme.IdealSheafData Scheme.Modules.TwistComparison

open Classical in
private theorem expandFibres {A : Type*} [CommMonoid A] {ι W V : Type*} [Fintype ι]
    (r : W → V) (q : ι → V) (e : W → ℕ) (P : W → A) (S : Finset W) (m : ι → ℕ) :
    (∏ i, (∏ w ∈ S.filter (fun w => q i = r w), P w ^ e w) ^ m i) =
      ∏ w ∈ S, P w ^ (e w * ∑ i ∈ Finset.univ.filter (fun i => q i = r w), m i) := by
  simp only [Finset.prod_filter, Finset.sum_filter, pow_mul, ← Finset.prod_pow,
    ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun w _ => Finset.prod_congr rfl fun i _ => ?_
  by_cases eq : q i = r w
  · rw [ite_eq_left eq, ite_eq_left eq]
  · rw [ite_eq_right eq, ite_eq_right eq, one_pow, pow_zero]

open Classical in
private theorem signedFibres {A : Type*} [CommMonoid A] {n : ℕ} {W V : Type*}
    (r : W → V) (q : Fin n → V) (e : W → ℕ) (P : W → A) (Q : Fin n → A)
    (fib : Fin n → Finset W) (mem : ∀ i w, w ∈ fib i ↔ q i = r w)
    (image : ∀ i, Q i = ∏ w ∈ fib i, P w ^ e w)
    (p m : Fin n → ℕ) (D : W →₀ ℤ)
    (coeff : ∀ w, D w = (e w : ℤ) * ∑ i, if q i = r w then (p i : ℤ) - m i else 0) :
    ((List.finRange n).map fun i => Q i ^ p i).prod *
        (D.support.toList.map fun w => P w ^ (-D w).toNat).prod =
      (D.support.toList.map fun w => P w ^ (D w).toNat).prod *
        ((List.finRange n).map fun i => Q i ^ m i).prod := by
  let S := D.support ∪ Finset.univ.biUnion fib
  have grouped (i) : Q i = ∏ w ∈ S.filter (fun w => q i = r w), P w ^ e w := by
    have filter : S.filter (fun w => q i = r w) = fib i := by
      ext w
      rw [Finset.mem_filter, ← mem]
      exact ⟨And.right, fun h =>
        ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩), h⟩⟩
    rw [filter, image i]
  have pad (a : ℤ → ℕ) (zero : a 0 = 0) :
      (D.support.toList.map fun w => P w ^ a (D w)).prod = ∏ w ∈ S, P w ^ a (D w) := by
    rw [Finset.prod_map_toList]
    refine Finset.prod_subset Finset.subset_union_left fun w _ hw => ?_
    rw [Finsupp.notMem_support_iff.mp hw, zero, pow_zero]
  rw [pad (fun z => (-z).toNat) rfl, pad Int.toNat rfl,
    ← Fin.prod_univ_def, ← Fin.prod_univ_def]
  simp_rw [grouped]
  rw [expandFibres r q e P S p, expandFibres r q e P S m, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  have h := coeff w
  rw [← Finset.sum_filter, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
    mul_sub, ← Nat.cast_mul, ← Nat.cast_mul] at h
  have difference := Int.toNat_sub_toNat_neg (D w)
  rw [← pow_add, ← pow_add]
  exact congrArg (fun a : ℕ => P w ^ a) (by omega)

open Classical in
theorem pullback_pointDivisor_foldr_iso_of_pointEquivPlace_comp_eq_restrictAlong
    {k : Type u} [Field k] [IsAlgClosed k]
    {F : Type v} [Field F] [Algebra k F] [HasPrincipalDivisors k F] {F' : Type v} [Field F']
      [Algebra k F'] [HasPrincipalDivisors k F']
    (M : CurveModel k F) (M' : CurveModel k F')
    (φ : F →ₐ[k] F') (hφ : φ.toRingHom.IsIntegral)
    (g : M'.C ⟶ M.C) (hg : g ≫ M.toBase = M'.toBase)
    (hgφ : ∀ x' : {q : Spec (CommRingCat.of k) ⟶ M'.C // q ≫ M'.toBase = 𝟙 _},
      M.pointEquivPlace ⟨x'.val ≫ g,
        by rw [Category.assoc, hg]; exact x'.property⟩ = (M'.pointEquivPlace
        x').restrictAlong φ hφ)
    (gk : pullback M'.toBase (𝟙 (Spec (CommRingCat.of k))) ⟶ pullback M.toBase (𝟙 (Spec
      (CommRingCat.of k))))
    (hgk₁ : gk ≫ pullback.fst _ _ = pullback.fst _ _ ≫ g) (_hgk₂ : gk ≫ pullback.snd _ _ =
      pullback.snd _ _)
    {n : ℕ} (x : Fin n → {q : Spec (CommRingCat.of k) ⟶ M.C // q ≫ M.toBase = 𝟙 _}) (pos neg : Fin
      n → ℕ)
    (Dbar : Divisor k F')
    (hDbar : ∀ W : Place k F', Dbar W = (Place.ramificationIndexAlong φ W : ℤ) *
      ∑ i, (if M.pointEquivPlace (x i) = W.restrictAlong φ hφ then ((pos i : ℤ) - (neg i : ℤ)) else
        0)) :
    Nonempty ((Scheme.Modules.pullback gk).obj
        ((List.finRange n).foldr (fun i N =>
            ((RelEffCartierDiv.ofPoint M.toBase (x i).val (x i).property).I ^ pos i).invModule ⊗
              ((RelEffCartierDiv.ofPoint M.toBase (x i).val (x i).property).I ^ neg i).module ⊗ N)
          (𝟙_ (pullback M.toBase (𝟙 (Spec (CommRingCat.of k)))).Modules)) ≅
      (Dbar.support.toList).foldr (fun W N =>
          ((RelEffCartierDiv.ofPoint M'.toBase (M'.pointEquivPlace.symm W).val
            (M'.pointEquivPlace.symm W).property).I ^ (Dbar W).toNat).invModule ⊗
            ((RelEffCartierDiv.ofPoint M'.toBase (M'.pointEquivPlace.symm W).val
              (M'.pointEquivPlace.symm W).property).I ^ (-(Dbar W)).toNat).module ⊗ N)
        (𝟙_ (pullback M'.toBase (𝟙 (Spec (CommRingCat.of k)))).Modules)) := by
  let K i := (RelEffCartierDiv.ofPoint M.toBase (x i).val (x i).property).I
  let Q i := (K i).comap gk
  let P (w : Place k F') := (RelEffCartierDiv.ofPoint M'.toBase
    (M'.pointEquivPlace.symm w).val (M'.pointEquivPlace.symm w).property).I
  let fib i := Place.fiberAlong φ hφ (M.pointEquivPlace (x i))
  have image (i) : Q i = ∏ w ∈ fib i, P w ^ Place.ramificationIndexAlong φ w :=
    pullback_pointIdeal_eq_ramification_of_pointEquivPlace_comp_eq_restrictAlong
      M M' φ hφ g hg hgφ gk hgk₁ (x i)
  have point (w) : (P w).IsInvertible := RelEffCartierDiv.isInvertible_I _
  have line (i) : (Q i).IsInvertible := by
    rw [image i]
    exact (invertibleSubmonoid _).prod_mem fun w _ => (point w).pow _
  have atPower (i) (a : ℕ) := both gk
    (I := K i ^ a) (J := Q i ^ a)
    ((RelEffCartierDiv.isInvertible_I _).pow a) ((line i).pow a)
    (Stacks.IdealSheaf.comap_pow (K i) gk a)
  obtain ⟨pull⟩ := foldCorrespond gk (List.finRange n)
    (fun i N => (K i ^ pos i).invModule ⊗ (K i ^ neg i).module ⊗ N)
    (fun i N => (Q i ^ pos i).invModule ⊗ (Q i ^ neg i).module ⊗ N)
    (A := 𝟙_ _) (B := 𝟙_ _) ⟨Scheme.Modules.pullbackTensorUnitObjIso gk⟩
    (fun i _ _ tail => pair gk (atPower i (pos i)).1 (pair gk (atPower i (neg i)).2 tail))
  obtain ⟨a, b, ⟨source⟩⟩ := signedProductIso (fun i => Q i ^ pos i) (fun i => Q i ^ neg i)
    (fun i N => (Q i ^ pos i).invModule ⊗ (Q i ^ neg i).module ⊗ N)
    (fun _ _ => (α_ _ _ _).symm) (List.finRange n) (fun i _ => ⟨(line i).pow _, (line i).pow _⟩)
  obtain ⟨c, d, ⟨target⟩⟩ := signedProductIso (fun w => P w ^ (Dbar w).toNat)
    (fun w => P w ^ (-Dbar w).toNat)
    (fun w N => (P w ^ (Dbar w).toNat).invModule ⊗ (P w ^ (-Dbar w).toNat).module ⊗ N)
    (fun _ _ => (α_ _ _ _).symm) Dbar.support.toList
    (fun w _ => ⟨(point w).pow _, (point w).pow _⟩)
  have eq := signedFibres (fun w : Place k F' => w.restrictAlong φ hφ) (fun i => M.pointEquivPlace
    (x i))
    (Place.ramificationIndexAlong φ) P Q fib (fun _ _ => Place.mem_fiberAlong.trans eq_comm)
    image pos neg Dbar hDbar
  obtain ⟨cancel⟩ := signedProductIsoOfBalance a b c d eq
  exact ⟨pull ≪≫ source ≪≫ cancel ≪≫ target.symm⟩

end AlgebraicCurve.CurveModel
