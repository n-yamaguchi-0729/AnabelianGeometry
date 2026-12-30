/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.Tensor
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.Ring
public import StacksFrontier.RingTheory.Flat.TowerLTensor
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import StacksFrontier.RingTheory.Flat.DirectLimit

/-!
# Faithfully flat descent for subalgebras and scalar extensions
-/

@[expose] public section

section
namespace AbelianVarieties
namespace NOSProofs
namespace DirectedFlatDescent
open scoped TensorProduct

universe u v w

theorem _root_.Subalgebra.faithfullyFlat_of_directed_of_forall_faithfullyFlat
    {k : Type u} [Field k] {H : Type v} [CommRing H] [Algebra k H] (K : Subalgebra k H)
    {ι : Type w} [Nonempty ι] (F : ι → Subalgebra k H) (hdir : Directed (· ≤ ·) F)
    (hle : ∀ i, F i ≤ K) (hcov : ∀ x ∈ K, ∃ i, x ∈ F i)
    (hff : ∀ i, Module.FaithfullyFlat ↥(F i) H) :
    Module.FaithfullyFlat ↥K H := by
  classical
  rw [Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top]
  refine ⟨?_, ?_⟩
  · let J := Set.range F
    let C : J → Subalgebra k H := Subtype.val
    have : Nonempty J := (Set.range_nonempty F).to_subtype
    have : IsDirectedOrder J := by
      constructor
      rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
      obtain ⟨l, hil, hjl⟩ := hdir i j
      exact ⟨⟨F l, Set.mem_range_self l⟩, hil, hjl⟩
    let G (i : J) := ↥(C i)
    let φ (i j : J) (h : i ≤ j) : G i →+* G j :=
      (Subalgebra.inclusion (show C i ≤ C j from h)).toRingHom
    have : DirectedSystem G (fun i j h => φ i j h) :=
      ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
    have hleK (i : J) : C i ≤ K := by
      obtain ⟨j, hj⟩ := i.property
      change (i : Subalgebra k H) ≤ K
      rw [← hj]
      exact hle j
    let incl (i : J) : G i →+* ↥K := (Subalgebra.inclusion (hleK i)).toRingHom
    have hIncl (i j : J) (h : i ≤ j) (x : G i) : incl j (φ i j h x) = incl i x := rfl
    let L := StacksColimitRingsFlat.ColimitRing G φ
    let toK : L →+* ↥K := Ring.DirectLimit.lift G (fun i j h => φ i j h) ↥K incl hIncl
    have htoK (i : J) (x : G i) :
        toK (StacksColimitRingsFlat.structHom G φ i x) = incl i x :=
      Ring.DirectLimit.lift_of ↥K incl hIncl i x
    have hinj : Function.Injective toK := by
      refine Ring.DirectLimit.lift_injective ↥K incl hIncl ?_
      intro i a b hab
      exact Subtype.ext (congrArg (fun x : ↥K => (x : H)) hab)
    have hsurj : Function.Surjective toK := by
      intro x
      obtain ⟨i, hi⟩ := hcov x x.property
      let j : J := ⟨F i, Set.mem_range_self i⟩
      let y : G j := ⟨(x : H), hi⟩
      exact ⟨StacksColimitRingsFlat.structHom G φ j y, (htoK j y).trans (Subtype.ext rfl)⟩
    let e : L ≃+* ↥K := RingEquiv.ofBijective toK ⟨hinj, hsurj⟩
    let : Algebra L H := ((algebraMap ↥K H).comp toK).toAlgebra
    have hFlatL : Module.Flat L H := by
      refine StacksColimitRingsFlat.flat_of_forall_flat G φ H ?_
      intro i
      have hModule : Module.compHom H (StacksColimitRingsFlat.structHom G φ i) =
          (inferInstance : Module (G i) H) := by
        apply Module.ext'
        intro x y
        change (StacksColimitRingsFlat.structHom G φ i x) • y = x • y
        simp only [Algebra.smul_def]
        change ((toK (StacksColimitRingsFlat.structHom G φ i x) : ↥K) : H) * y = (x : H) * y
        exact congrArg (fun a : ↥K => (a : H) * y) (htoK i x)
      rw [hModule]
      obtain ⟨j, hj⟩ := i.property
      change Module.Flat ↥(i : Subalgebra k H) H
      exact hj ▸ (hff j).toFlat
    have hcomp : (algebraMap L H).comp e.symm.toRingHom = algebraMap ↥K H :=
      RingHom.ext fun x => by
        change algebraMap ↥K H (e (e.symm x)) = algebraMap ↥K H x
        rw [e.apply_symm_apply]
    apply RingHom.flat_algebraMap_iff.mp
    rw [← hcomp]
    exact (RingHom.Flat.of_bijective (f := e.symm.toRingHom) e.symm.bijective).comp
      (RingHom.flat_algebraMap_iff.mpr hFlatL)
  · intro I hI
    let incl (i : ι) : F i →+* K := (Subalgebra.inclusion (hle i)).toRingHom
    let J (i : ι) : Ideal H := (I.comap (incl i)).map (algebraMap (F i) H)
    have hmono (i j : ι) (hij : F i ≤ F j) : J i ≤ J j := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      let y : F j := Subalgebra.inclusion hij x
      exact Ideal.mem_map_of_mem (algebraMap (F j) H) (show y ∈ I.comap (incl j) from hx)
    have hdirJ : Directed (· ≤ ·) J := fun i j => by
      obtain ⟨t, hit, hjt⟩ := hdir i j
      exact ⟨t, hmono i t hit, hmono j t hjt⟩
    have hcover : I.map (algebraMap K H) ≤ ⨆ i, J i := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      obtain ⟨i, hi⟩ := hcov x x.property
      let y : F i := ⟨x, hi⟩
      exact le_iSup J i (Ideal.mem_map_of_mem (algebraMap (F i) H)
        (show y ∈ I.comap (incl i) from hx))
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff] at hI
    have hOne : (1 : H) ∈ ⨆ i, J i := hcover ((Ideal.eq_top_iff_one _).mp hI)
    obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed J hdirJ).mp hOne
    have hStage : I.comap (incl i) • (⊤ : Submodule (F i) H) = ⊤ := by
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff]
      exact (Ideal.eq_top_iff_one _).mpr hi
    have hiTop := ((Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top _ _).mp (hff i)).2 _ hStage
    have hOneI := (Ideal.eq_top_iff_one _).mp hiTop
    exact (Ideal.eq_top_iff_one _).mpr (by simpa only [Ideal.mem_comap, map_one] using hOneI)

end DirectedFlatDescent
end NOSProofs
end AbelianVarieties
end

section
namespace AbelianVarieties
namespace NOSProofs
namespace BaseChangeFlatDescent
open scoped TensorProduct

universe u v w

namespace S17Ta

universe u₁ u₂ u₃

theorem faithfullyFlat_of_faithfullyFlat_baseChange
    (R : Type u₁) [CommRing R] (S : Type u₂) [CommRing S] [Algebra R S]
    (M : Type u₃) [AddCommGroup M] [Module R M]
    [Module.FaithfullyFlat R S] [Module.FaithfullyFlat S (S ⊗[R] M)] :
    Module.FaithfullyFlat R M := by
  have : Module.FaithfullyFlat R (S ⊗[R] M) := Module.FaithfullyFlat.trans R S _
  refine (Module.FaithfullyFlat.iff_flat_and_lTensor_reflects_triviality R M).2
    ⟨Module.Flat.of_flat_tensorProduct R M S, ?_⟩
  intro N _ _ hN
  have hT : Subsingleton (S ⊗[R] (M ⊗[R] N)) := inferInstance
  have hAssoc : Subsingleton ((S ⊗[R] M) ⊗[R] N) :=
    (TensorProduct.assoc R S M N).toEquiv.subsingleton_congr.mpr hT
  exact (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right R (S ⊗[R] M)).mp hAssoc

end S17Ta

theorem _root_.Subalgebra.faithfullyFlat_of_faithfullyFlat_range_baseChange
    {k : Type u} [Field k] {H : Type v} [CommRing H] [Algebra k H] (K : Subalgebra k H)
    (k' : Type w) [Field k'] [Algebra k k']
    (hff : Module.FaithfullyFlat
      ↥((Algebra.TensorProduct.map (AlgHom.id k' k') K.val).range) (k' ⊗[k] H)) :
    Module.FaithfullyFlat ↥K H := by
  let f : k' ⊗[k] ↥K →ₐ[k'] k' ⊗[k] H :=
    Algebra.TensorProduct.map (AlgHom.id k' k') K.val
  have hf : Function.Injective f := by
    change Function.Injective (f.toLinearMap.restrictScalars k)
    have hlinear : f.toLinearMap.restrictScalars k = K.val.toLinearMap.lTensor k' :=
      TensorProduct.ext' fun _ _ => rfl
    rw [hlinear]
    exact Module.Flat.lTensor_preserves_injective_linearMap K.val.toLinearMap Subtype.val_injective
  let imageIso := (AlgEquiv.ofInjective f hf).toRingEquiv
  have hmapRange : (algebraMap ↥f.range (k' ⊗[k] H)).comp imageIso.toRingHom = f.toRingHom :=
    RingHom.ext fun x => AlgEquiv.ofInjective_apply f hf x
  have hfFaithfullyFlat : f.toRingHom.FaithfullyFlat := by
    rw [← hmapRange]
    exact RingHom.FaithfullyFlat.respectsIso.2 _ imageIso
      (RingHom.faithfullyFlat_algebraMap_iff.2 hff)
  let swap := (Algebra.TensorProduct.comm k ↥K k').toRingEquiv
  let e :=
    (Algebra.TensorProduct.comm ↥K (↥K ⊗[k] k') H).toRingEquiv.trans
      ((Algebra.TensorProduct.cancelBaseChange k ↥K ↥K H k').toRingEquiv.trans
        (Algebra.TensorProduct.comm k H k').toRingEquiv)
  have hmap : e.toRingHom.comp (algebraMap (↥K ⊗[k] k') ((↥K ⊗[k] k') ⊗[↥K] H)) =
    f.toRingHom.comp swap.toRingHom := by
    apply RingHom.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul x c =>
      change e ((x ⊗ₜ[k] c) ⊗ₜ[↥K] (1 : H)) = f (c ⊗ₜ[k] x)
      simp only [e, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
        Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.cancelBaseChange_tmul, f,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hcomp : (e.toRingHom.comp (algebraMap (↥K ⊗[k] k')
    ((↥K ⊗[k] k') ⊗[↥K] H))).FaithfullyFlat := by
    rw [hmap]
    exact RingHom.FaithfullyFlat.respectsIso.2 _ swap hfFaithfullyFlat
  have hcancel :
      e.symm.toRingHom.comp (e.toRingHom.comp (algebraMap (↥K ⊗[k] k') ((↥K ⊗[k] k') ⊗[↥K] H))) =
        algebraMap (↥K ⊗[k] k') ((↥K ⊗[k] k') ⊗[↥K] H) :=
    RingHom.ext fun _ => e.symm_apply_apply _
  have : Module.FaithfullyFlat (↥K ⊗[k] k') ((↥K ⊗[k] k') ⊗[↥K] H) := by
    have heff : RingHom.FaithfullyFlat (R := k' ⊗[k] H)
        (S := (↥K ⊗[k] k') ⊗[↥K] H) e.symm.toRingHom := by
      refine RingHom.FaithfullyFlat.of_bijective ⟨?_, ?_⟩
      · intro x y h
        apply e.symm.injective
        exact h
      · intro y
        exact ⟨e y, e.symm_apply_apply y⟩
    have hS := RingHom.FaithfullyFlat.stableUnderComposition _ _ hcomp heff
    rw [hcancel, RingHom.faithfullyFlat_algebraMap_iff] at hS
    exact hS
  exact S17Ta.faithfullyFlat_of_faithfullyFlat_baseChange ↥K (↥K ⊗[k] k') H

end BaseChangeFlatDescent
end NOSProofs
end AbelianVarieties
end

open scoped TensorProduct in
/-- Flatness descends through the last faithfully flat map of a tower of algebras. -/
theorem Module.Flat.of_flat_of_faithfullyFlat_right (R S T : Type*) [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Module.FaithfullyFlat S T] [Module.Flat R T] : Module.Flat R S := by
  have : Module.Flat R (T ⊗[S] S) :=
    Module.Flat.of_linearEquiv ((TensorProduct.rid S T).restrictScalars R)
  exact Module.Flat.of_tensorProduct_of_faithfullyFlat (A := R) (C := S) (D := T) (P := S)
