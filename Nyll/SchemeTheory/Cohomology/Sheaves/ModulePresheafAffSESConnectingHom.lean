/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Noetherian.Basic
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech

public import Nyll.SchemeTheory.Cohomology.Cech.LinearConnectingMap
import StacksFrontier.RingTheory.Ext.DerivedHomFiniteness

/-! # The exact cohomology sequence of affine sections -/

@[expose] public noncomputable section

namespace AlgebraicGeometry.OModulePresheaf

open CategoryTheory

universe u

section

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} [IsSeparated π]
  (K : V.OrderedAffineCover) {F₁ F₂ F₃ : OModulePresheaf π} (S : AffSES F₁ F₂ F₃)

namespace LES

/-- Sequence of Čech complexes associated to the given short exact sequence. -/
def sequence : LinearCech.Sequence (F₁.d K) (F₂.d K) (F₃.d K) where
  inc := S.inc.cochainMap K
  proj := S.proj.cochainMap K
  inc_comm := S.inc.cochainMap_comp_d K
  proj_comm := S.proj.cochainMap_comp_d K
  injective i := Function.Injective.piMap
    (f := fun s : K.Idx i => ⇑(S.inc.app (K.affineInter π s)))
    (fun s => S.injective (K.affineInter π s))
  surjective i := Function.Surjective.piMap
    (f := fun s : K.Idx i => ⇑(S.proj.app (K.affineInter π s)))
    (fun s => S.surjective (K.affineInter π s))
  row i := Stacks.CechKunneth.exact_pi (fun s : K.Idx i => S.inc.app (K.affineInter π s))
    (fun s => S.proj.app (K.affineInter π s))
    (fun s => LinearMap.exact_iff.mpr (S.exact (K.affineInter π s)).symm)
  left_sq := F₁.d_comp_d K
  mid_sq := F₂.d_comp_d K
  right_sq := F₃.d_comp_d K

theorem cochain_ses (i : ℕ) :
    Function.Injective (S.inc.cochainMap K i) ∧ Function.Surjective (S.proj.cochainMap K i) ∧
      LinearMap.range (S.inc.cochainMap K i) = LinearMap.ker (S.proj.cochainMap K i) :=
  ⟨(sequence K S).injective i, (sequence K S).surjective i,
    ((sequence K S).row i).linearMap_ker_eq.symm⟩

theorem ker_kerMap_le_range (i : ℕ) :
    LinearMap.ker (S.proj.kerMap K i) ≤ LinearMap.range (S.inc.kerMap K i) :=
  ((sequence K S).exactZ i).linearMap_ker_eq.le

theorem ker_HSuccMap_le_range (i : ℕ) :
    LinearMap.ker (S.proj.HSuccMap K i) ≤ LinearMap.range (S.inc.HSuccMap K i) :=
  (sequence K S).middle i

end LES

end

theorem AffSES.exists_connectingHom {R : Type u}
    [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} [IsSeparated π]
    {F₁ F₂ F₃ : OModulePresheaf π} (S : AffSES F₁ F₂ F₃) (K : V.OrderedAffineCover) :
    ∃ (δ₀ : F₃.H0 K →ₗ[R] F₁.HSucc K 0) (δ : ∀ i : ℕ, F₃.HSucc K i →ₗ[R] F₁.HSucc K (i + 1)),
      LinearMap.ker δ₀ ≤ LinearMap.range (S.proj.H0Map K) ∧
      (∀ i, LinearMap.ker (δ i) ≤ LinearMap.range (S.proj.HSuccMap K i)) ∧
      LinearMap.ker (S.inc.HSuccMap K 0) ≤ LinearMap.range δ₀ ∧
      (∀ i, LinearMap.ker (S.inc.HSuccMap K (i + 1)) ≤ LinearMap.range (δ i)) := by
  let T := LES.sequence K S
  exact ⟨T.deltaZ 0, T.delta, (T.before 0).linearMap_ker_eq.le, T.before_delta,
    (T.after 0).linearMap_ker_eq.le, T.after_delta⟩

open StacksDraft.DerivedHomFiniteness (module_finite_of_exact)
open LES (cochain_ses ker_kerMap_le_range ker_HSuccMap_le_range)

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}}
  {π : V ⟶ Spec (.of R)} [IsSeparated π] {F₁ F₂ F₃ : OModulePresheaf π}
  (S : AffSES F₁ F₂ F₃) (K : V.OrderedAffineCover)

include S

/-- In an affine short exact sequence, finiteness for the last two terms gives finiteness
for the first. -/
theorem cechFinite_of_affSES_left (h₂ : F₂.CechFinite K) (h₃ : F₃.CechFinite K) :
    F₁.CechFinite K := by
  obtain ⟨δ₀, δ, -, -, h0, hs⟩ := S.exists_connectingHom K
  refine ⟨?_, fun i => ?_⟩
  · have : IsNoetherian R (F₂.H0 K) := by
      have := h₂.1
      exact isNoetherian_of_isNoetherianRing_of_finite R _
    exact Module.Finite.of_injective (S.inc.kerMap K 0)
      (fun _ _ h => Subtype.ext ((cochain_ses K S 0).1 (congrArg Subtype.val h)))
  · cases i with
    | zero =>
      have := h₃.1
      have := h₂.2 0
      exact module_finite_of_exact δ₀ (S.inc.HSuccMap K 0) (fun _ hx => h0 hx)
    | succ i =>
      have := h₃.2 i
      have := h₂.2 (i + 1)
      exact module_finite_of_exact (δ i) (S.inc.HSuccMap K (i + 1)) (fun _ hx => hs i hx)

include S

/-- In an affine short exact sequence, finiteness for the outer terms gives finiteness
for the middle term. -/
theorem cechFinite_of_affSES_mid (h₁ : F₁.CechFinite K) (h₃ : F₃.CechFinite K) :
    F₂.CechFinite K := by
  refine ⟨?_, fun i => ?_⟩
  · have := h₁.1
    have := h₃.1
    exact module_finite_of_exact (S.inc.kerMap K 0) (S.proj.kerMap K 0)
      (fun _ hx => ker_kerMap_le_range K S 0 hx)
  · have := h₁.2 i
    have := h₃.2 i
    exact module_finite_of_exact (S.inc.HSuccMap K i) (S.proj.HSuccMap K i)
      (fun _ hx => ker_HSuccMap_le_range K S i hx)

include S

/-- In an affine short exact sequence, finiteness for the first two terms gives finiteness
for the last. -/
theorem cechFinite_of_affSES_right (h₁ : F₁.CechFinite K) (h₂ : F₂.CechFinite K) :
    F₃.CechFinite K := by
  obtain ⟨δ₀, δ, h0, hs, -, -⟩ := S.exists_connectingHom K
  refine ⟨?_, fun i => ?_⟩
  · have := h₂.1
    have := h₁.2 0
    exact module_finite_of_exact (S.proj.H0Map K) δ₀ (fun _ hx => h0 hx)
  · have := h₂.2 i
    have := h₁.2 (i + 1)
    exact module_finite_of_exact (S.proj.HSuccMap K i) (δ i) (fun _ hx => hs i hx)

end AlgebraicGeometry.OModulePresheaf
