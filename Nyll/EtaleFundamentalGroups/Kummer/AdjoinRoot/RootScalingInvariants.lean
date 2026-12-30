/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RootScaling
public import Nyll.EtaleFundamentalGroups.Kummer.Radicals.Explicit
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import StacksFrontier.RingTheory.Nagata.PthRoot

/-! # The fixed algebra of a subgroup of the Kummer root scalings -/

@[expose] public section

noncomputable section

open Module Polynomial JacobianVarieties.Kummer

namespace EtaleFundamentalGroups.Kummer

universe u

variable {R : Type u} [CommRing R]

/-- The map of Kummer algebras given by taking the specified power of the
adjoined root. Both algebras use the same parameter. -/
def kummerRootPowerHom (a : R) (e m : ℕ) :
    AdjoinRoot (X ^ m - C a) →ₐ[R] AdjoinRoot (X ^ (e * m) - C a) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _)
    ((AdjoinRoot.root (X ^ (e * m) - C a)) ^ e) (by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, ← pow_mul,
        Stacks.Nagata.PthRootDescent.root_pow_eq]
      exact sub_self _)

@[simp] theorem kummerRootPowerHom_root (a : R) (e m : ℕ) :
    kummerRootPowerHom a e m (AdjoinRoot.root (X ^ m - C a)) =
      AdjoinRoot.root (X ^ (e * m) - C a) ^ e :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

variable [IsDomain R]

private def kummerPowerBasis (a : R) {n : ℕ} (hn : 0 < n) :
    Basis (Fin n) R (AdjoinRoot (X ^ n - C a)) :=
  (AdjoinRoot.powerBasis' (monic_X_pow_sub_C a hn.ne')).basis.reindex
    (finCongr (natDegree_X_pow_sub_C a))

private theorem kummerPowerBasis_apply (a : R) {n : ℕ} (hn : 0 < n) (i : Fin n) :
    kummerPowerBasis a hn i = AdjoinRoot.root (X ^ n - C a) ^ (i : ℕ) := by
  rw [kummerPowerBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

/-- The fixed algebra for scaling a root of degree `e * m` by a primitive
`e`-th root of unity is the Kummer algebra of degree `m`, embedded by
sending its root to the `e`-th power. -/
theorem kummerRootPowerHom_injective_and_range (a : R) {e m : ℕ}
    (he : 0 < e) (hm : 0 < m) (ζ : rootsOfUnity (e * m) R)
    (hζ : IsPrimitiveRoot (ζ.val : R) e) :
    let f := kummerRootPowerHom a e m
    let θ := kummerRootScale (e * m) a ζ
    Function.Injective f ∧ f.range = AlgHom.equalizer θ (AlgHom.id R _) := by
  classical
  intro f θ
  let S := AdjoinRoot (X ^ m - C a)
  let T := AdjoinRoot (X ^ (e * m) - C a)
  let b := kummerPowerBasis a (Nat.mul_pos he hm)
  let c := kummerPowerBasis a hm
  let index (j : Fin m) : Fin (e * m) := ⟨e * (j : ℕ), Nat.mul_lt_mul_of_pos_left j.isLt he⟩
  have hindex : Function.Injective index := by
    intro i j hij
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left he (congrArg Fin.val hij))
  have hbasis (j : Fin m) : f (c j) = b (index j) := by
    change kummerRootPowerHom a e m (kummerPowerBasis a hm j) = _
    rw [kummerPowerBasis_apply a hm j, map_pow, kummerRootPowerHom_root, ← pow_mul]
    exact (kummerPowerBasis_apply a (Nat.mul_pos he hm) (index j)).symm
  have hcoord (j : Fin m) (y : S) : b.repr (f y) (index j) = c.repr y j := by
    have hmap : (b.coord (index j)).comp f.toLinearMap = c.coord j := by
      apply c.ext
      intro k
      change b.repr (f (c k)) (index j) = c.repr (c k) j
      simp only [hbasis, b.repr_self_apply, c.repr_self_apply, hindex.eq_iff]
    exact LinearMap.congr_fun hmap y
  have hcoord_zero (i : Fin (e * m)) (hi : ¬ e ∣ (i : ℕ)) (y : S) :
      b.repr (f y) i = 0 := by
    have hmap : (b.coord i).comp f.toLinearMap = 0 := by
      apply c.ext
      intro k
      change b.repr (f (c k)) i = 0
      rw [hbasis, b.repr_self_apply, ite_eq_right]
      intro hki
      exact hi ⟨k, (congrArg Fin.val hki).symm⟩
    exact LinearMap.congr_fun hmap y
  have hscale_basis (j : Fin (e * m)) : θ (b j) = ((ζ.val : R) ^ (j : ℕ)) • b j := by
    change kummerRootScale (e * m) a ζ (kummerPowerBasis a _ j) = _
    rw [kummerPowerBasis_apply a (Nat.mul_pos he hm) j, map_pow, kummerRootScale_root,
      mul_pow, ← map_pow]
    rw [Algebra.smul_def]
  have hscale_coord (i : Fin (e * m)) (x : T) :
      b.repr (θ x) i = (ζ.val : R) ^ (i : ℕ) * b.repr x i := by
    have hmap : (b.coord i).comp θ.toLinearMap = ((ζ.val : R) ^ (i : ℕ)) • b.coord i := by
      apply b.ext
      intro j
      change b.coord i (θ (b j)) = _
      rw [hscale_basis, map_smul]
      change (ζ.val : R) ^ (j : ℕ) * b.repr (b j) i = (ζ.val : R) ^ (i : ℕ) * b.repr (b j) i
      by_cases hji : j = i
      · rw [hji]
      · rw [b.repr_self_apply, ite_eq_right hji, mul_zero, mul_zero]
    exact LinearMap.congr_fun hmap x
  refine ⟨?_, ?_⟩
  · intro x y hxy
    apply c.ext_elem_iff.mpr
    intro j
    rw [← hcoord j x, ← hcoord j y, hxy]
  · ext x
    rw [AlgHom.mem_equalizer]
    change (∃ y, f y = x) ↔ θ x = x
    constructor
    · rintro ⟨y, rfl⟩
      apply b.ext_elem_iff.mpr
      intro i
      rw [hscale_coord]
      by_cases hi : e ∣ (i : ℕ)
      · rw [(hζ.pow_eq_one_iff_dvd (i : ℕ)).mpr hi, one_mul]
      · rw [hcoord_zero i hi, mul_zero]
    · intro hx
      let y : S := c.repr.symm (Finsupp.equivFunOnFinite.symm (fun j ↦ b.repr x (index j)))
      refine ⟨y, b.ext_elem_iff.mpr ?_⟩
      intro i
      by_cases hi : e ∣ (i : ℕ)
      · obtain ⟨j, hj⟩ := hi
        have hjlt : j < m := Nat.lt_of_mul_lt_mul_left (hj ▸ i.isLt)
        let j' : Fin m := ⟨j, hjlt⟩
        have hji : index j' = i := Fin.ext hj.symm
        rw [← hji, hcoord]
        change c.repr (c.repr.symm (Finsupp.equivFunOnFinite.symm
          (fun j ↦ b.repr x (index j)))) j' = _
        rw [LinearEquiv.apply_symm_apply]
        rfl
      · rw [hcoord_zero i hi]
        by_contra hne
        have hh : (ζ.val : R) ^ (i : ℕ) * b.repr x i = 1 * b.repr x i := by
          rw [one_mul, ← hscale_coord, hx]
        exact hi ((hζ.pow_eq_one_iff_dvd (i : ℕ)).mp
          (mul_right_cancel₀ (Ne.symm hne) hh))

/-- This isomorphism to the fixed algebra has underlying map
`kummerRootPowerHom`. -/
def kummerRootScaleFixedAlgEquiv (a : R) {e m : ℕ}
    (he : 0 < e) (hm : 0 < m) (ζ : rootsOfUnity (e * m) R)
    (hζ : IsPrimitiveRoot (ζ.val : R) e) :
    AdjoinRoot (X ^ m - C a) ≃ₐ[R]
      AlgHom.equalizer (kummerRootScale (e * m) a ζ) (AlgHom.id R _) :=
  let h := kummerRootPowerHom_injective_and_range a he hm ζ hζ
  (AlgEquiv.ofInjective _ h.1).trans (Subalgebra.equivOfEq _ _ h.2)

end EtaleFundamentalGroups.Kummer
