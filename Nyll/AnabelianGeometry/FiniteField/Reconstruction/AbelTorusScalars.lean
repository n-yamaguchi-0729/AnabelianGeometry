/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTorusAxes
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.GroupWithZero.WithZero

/-! # Common multiplicative coordinates from matching torus axes -/

public section

namespace AlgebraicCurve.Modulus

variable {K I J A : Type*} [Field K] [CommGroup A] [DecidableEq I] [DecidableEq J]
  (q : (I → Kˣ) →* A) (p : (J → Kˣ) →* A)
  (hq : ∀ z, q z = 1 ↔ ∃ c : Kˣ, ∀ i, z i = c)
  (hp : ∀ z, p z = 1 ↔ ∃ c : Kˣ, ∀ i, z i = c)

private theorem torus_prod [Fintype I] (z : I → Kˣ) :
    (∏ i, torusAxis q i (z i)) = q z := by
  change (∏ i, q (Pi.mulSingle i (z i))) = q z
  rw [← map_prod, Finset.univ_prod_mulSingle]

variable [Finite I] [Finite J]

private theorem eq_torus_of_axis (e : I ≃ J) (ρ : I → Kˣ ≃* Kˣ)
    (he : ∀ i a, torusAxis q i a = torusAxis p (e i) (ρ i a)) (z : I → Kˣ) :
    q z = p (fun j => ρ (e.symm j) (z (e.symm j))) := by
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype J := Fintype.ofFinite J
  rw [← torus_prod q z, ← torus_prod p, ← e.prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  simp only [he, e.symm_apply_apply]

variable [Nontrivial I] [Nontrivial J]

include hq hp

private theorem exists_common_scalar (e : I ≃ J)
    (he : ∀ i, (torusAxis q i).range = (torusAxis p (e i)).range) :
    ∃ σ : Kˣ ≃* Kˣ, ∀ z, q z = p (fun j => σ (z (e.symm j))) := by
  let ρ (i : I) : Kˣ ≃* Kˣ :=
    ((MonoidHom.ofInjective (torusAxis_injective q hq i)).trans
      (MulEquiv.subgroupCongr (he i))).trans
        (MonoidHom.ofInjective (torusAxis_injective p hp (e i))).symm
  have hρ (i : I) (a : Kˣ) : torusAxis q i a = torusAxis p (e i) (ρ i a) :=
    (MonoidHom.apply_ofInjective_symm (torusAxis_injective p hp (e i))
      (MulEquiv.subgroupCongr (he i)
        (MonoidHom.ofInjective (torusAxis_injective q hq i) a))).symm
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  have heq (a : Kˣ) (j : J) : ρ (e.symm j) a = ρ i a := by
    have hz := (hq (fun _ => a)).mpr ⟨a, fun _ => rfl⟩
    rw [eq_torus_of_axis q p e ρ hρ] at hz
    obtain ⟨c, hc⟩ := (hp _).mp hz
    have hi : ρ (e.symm (e i)) a = c := hc (e i)
    rw [e.symm_apply_apply] at hi
    exact (hc j).trans hi.symm
  refine ⟨ρ i, fun z => ?_⟩
  exact (eq_torus_of_axis q p e ρ hρ z).trans
    (congrArg p (funext fun j => heq (z (e.symm j)) j))

/-- Since common scalars give precisely the relations between the axes,
all axis isomorphisms coincide. In particular one multiplicative map
preserves every ratio of two coordinates. -/
theorem exists_scalar_of_torus_axes (e : I ≃ J)
    (he : ∀ i, (torusAxis q i).range = (torusAxis p (e i)).range) :
    ∃ ρ : K ≃* K, ∀ z y, q z = p y → ∀ i j,
      ρ ((z i : K) / (z j : K)) = (y (e i) : K) / (y (e j) : K) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_common_scalar q p hq hp e he
  let ρ := (WithZero.withZeroUnitsEquiv.symm.trans
    (MulEquiv.withZero σ)).trans WithZero.withZeroUnitsEquiv
  refine ⟨ρ, ?_⟩
  intro z y h i j
  rw [hσ] at h
  obtain ⟨c, hc⟩ := (torus_eq_iff p hp _ y).mp h
  have hi : σ (z (e.symm (e i))) = c * y (e i) := hc (e i)
  have hj : σ (z (e.symm (e j))) = c * y (e j) := hc (e j)
  rw [e.symm_apply_apply] at hi hj
  have hv : σ (z i / z j) = y (e i) / y (e j) := by
    rw [map_div, hi, hj, mul_div_mul_left_eq_div]
  unfold ρ
  rw [← Units.val_div_eq_div_val, ← Units.val_div_eq_div_val, MulEquiv.trans_apply,
    MulEquiv.trans_apply, WithZero.withZeroUnitsEquiv_symm_apply_coe]
  exact congrArg Units.val hv

end AlgebraicCurve.Modulus
