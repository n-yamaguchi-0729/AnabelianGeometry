module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Nyll.AnabelianGeometry.CuspidalInertia.BoundaryRetraction
public import Nyll.AnabelianGeometry.CuspidalInertia.InvariantCuspCoefficients

/-! # Constructing the coefficients of the original cusp

The coefficient calculation used in Proposition 5.4 of Naganori Yamaguchi,
*Metabelian geometry over hyperbolic curves*.
-/

@[expose] public section

open ProCGroups.InverseSystems
open scoped BigOperators

namespace AnabelianGeometry.CuspidalInertia

/-- The cusp coordinates in a proper subset of the boundary support
independent coefficients, including when each coordinate is rescaled by
a nonzero scalar. Evaluate against a boundary coordinate outside the subset. -/
theorem boundaryClass_linearCombination_injective
    {R : Type*} [CommRing R] [IsDomain R]
    {ι A : Type*} [DecidableEq ι] (f : A ↪ ι) (j : ι) (hj : j ∉ Set.range f)
    (a : A → R) (ha : ∀ t, a t ≠ 0) :
    Function.Injective (Finsupp.linearCombination R (fun t => boundaryClass (f t) (a t))) := by
  classical
  let B := Finsupp.linearCombination R (fun t => boundaryClass (f t) (a t))
  have hcoord (s : A) :
      (boundaryDifference (R := R) (f s) j).comp B =
        (FunLike.evalLinearMap R (A →₀ R) s).smulRight (a s) := by
    apply Finsupp.lhom_ext
    intro t c
    rw [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul,
      LinearMap.smulRight_apply, FunLike.evalLinearMap_apply]
    by_cases h : t = s
    · subst t
      rw [Finsupp.single_eq_same, boundaryDifference_boundaryClass (f s) j]
      exact fun he => hj ⟨s, he.symm⟩
    · rw [Finsupp.single_eq_of_ne (fun he => h he.symm)]
      have h₁ : f s ≠ f t := fun he => h (f.injective he).symm
      have h₂ : j ≠ f t := fun he => hj ⟨t, he.symm⟩
      change c • ((if f s = f t then a t else 0) - (if j = f t then a t else 0)) = 0 • a s
      rw [ite_eq_right h₁, ite_eq_right h₂, sub_self, smul_zero, zero_smul]
  intro v w he
  apply Finsupp.ext
  intro s
  apply smul_left_injective R (ha s)
  have hv := DFunLike.congr_fun (hcoord s) v
  have hw := DFunLike.congr_fun (hcoord s) w
  exact hv.symm.trans
    ((congrArg (boundaryDifference (R := R) (f s) j) he).trans hw)

/-- Two periodic lifts of an affine automorphism differ by a periodic
vector for the linear part. If no positive power fixes a nonzero vector,
the two lifts coincide. -/
theorem eq_of_affine_periodic_of_no_linear_fixed_vectors
    {R V T : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddTorsor V T]
    (f : T ≃ᵃ[R] T)
    (hlinear : ∀ (n : ℕ), 0 < n → ∀ v : V, (f.linear ^ n) v = v → v = 0)
    {x y : T} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hx : (f ^ m) x = x) (hy : (f ^ n) y = y) : x = y := by
  have hpow (g : T ≃ᵃ[R] T) (t : T) (ht : g t = t) (j : ℕ) : (g ^ j) t = t := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ]
      change (g ^ j) (g t) = t
      rw [ht, ih]
  have hx' : (f ^ (m * n)) x = x := by
    rw [pow_mul]
    exact hpow (f ^ m) x hx n
  have hy' : (f ^ (m * n)) y = y := by
    rw [Nat.mul_comm, pow_mul]
    exact hpow (f ^ n) y hy m
  have hL : (f ^ (m * n)).linear = f.linear ^ (m * n) :=
    map_pow AffineEquiv.linearHom f (m * n)
  apply vsub_eq_zero_iff_eq.mp
  apply hlinear (m * n) (Nat.mul_pos hm hn)
  rw [← hL]
  change (f ^ (m * n)).toAffineMap.linear (x -ᵥ y) = _
  rw [AffineMap.linear_apply_vsub]
  change (f ^ (m * n)) x -ᵥ (f ^ (m * n)) y = x -ᵥ y
  rw [hx', hy']

/-- A finite orbit of a group action is periodic for any chosen element. -/
theorem exists_pos_pow_smul_eq_of_finite_orbit
    {P T : Type*} [Group P] [MulAction P T] (g : P) (t : T)
    (ht : (MulAction.orbit P t).Finite) : ∃ m : ℕ, 0 < m ∧ g ^ m • t = t := by
  let : Finite (MulAction.orbit P t) := ht.to_subtype
  let u (n : ℕ) : MulAction.orbit P t := ⟨g ^ n • t, ⟨g ^ n, rfl⟩⟩
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite u
  have h' := congrArg Subtype.val h
  change g ^ i • t = g ^ j • t at h'
  have hpositive (i j : ℕ) (hij : i < j) (h : g ^ i • t = g ^ j • t) :
      ∃ m : ℕ, 0 < m ∧ g ^ m • t = t := by
    have he : g ^ j = g ^ i * g ^ (j - i) := by
      rw [← pow_add, Nat.add_sub_of_le hij.le]
    rw [he, mul_smul] at h
    exact ⟨j - i, Nat.sub_pos_of_lt hij, ((MulAction.injective (g ^ i)) h).symm⟩
  exact (lt_or_gt_of_ne hij).elim (fun h => hpositive i j h h')
    (fun h => hpositive j i h h'.symm)

/-- The affine criterion for a single group element ensures that two
points of finite orbit on the cusp inverse limit coincide. -/
theorem eq_of_finite_orbits_of_affine_intertwining
    {R V T P S : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddTorsor V T]
    [Group P] [MulAction P S] (f : T ≃ᵃ[R] T) (g : P) (e : T ≃ S)
    (he : ∀ t, e (f t) = g • e t)
    (hlinear : ∀ (n : ℕ), 0 < n → ∀ v : V, (f.linear ^ n) v = v → v = 0)
    {a b : S} (ha : (MulAction.orbit P a).Finite) (hb : (MulAction.orbit P b).Finite) : a = b := by
  have hpow (n : ℕ) (t : T) : e ((f ^ n) t) = g ^ n • e t := by
    induction n generalizing t with
    | zero => rw [pow_zero, pow_zero, one_smul]; rfl
    | succ n ih =>
      rw [pow_succ f n, pow_succ g n, mul_smul]
      change e ((f ^ n) (f t)) = _
      rw [ih, he]
  obtain ⟨m, hm, hma⟩ := exists_pos_pow_smul_eq_of_finite_orbit g a ha
  obtain ⟨n, hn, hnb⟩ := exists_pos_pow_smul_eq_of_finite_orbit g b hb
  have hx : (f ^ m) (e.symm a) = e.symm a := e.injective (by
    rw [hpow, e.apply_symm_apply, hma])
  have hy : (f ^ n) (e.symm b) = e.symm b := e.injective (by
    rw [hpow, e.apply_symm_apply, hnb])
  exact e.symm.injective (eq_of_affine_periodic_of_no_linear_fixed_vectors f hlinear hm hn hx hy)

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Group P]
variable (S : InverseSystem (I := ℕ))
variable [∀ n, Fintype (S.X n)] [∀ n, MulAction P (S.X n)]

/-- Coefficients obtained in the cusp span are compatible and invariant
when the cover transition maps preserve the cusp classes and the action
scales both the original class and all cusp generators by the same unit. -/
theorem exists_invariantCuspCoefficients_of_generating_cyclotomic_classes
    {M : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module ℤ_[p] (M n)]
    {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]
    (c : V) (hc : Function.Injective fun a : ℤ_[p] => a • c) (x : ∀ n, M n) (v : ∀ n, S.X n → M n)
    (hinj : ∀ n, Function.Injective (Finsupp.linearCombination ℤ_[p] (v n)))
    (hspan : ∀ n, x n ∈ Submodule.span ℤ_[p] (Set.range (v n)))
    (projection : ∀ n, M n →ₗ[ℤ_[p]] V)
    (hproj : ∀ n, projection n (x n) = c)
    (hproj_v : ∀ n t, projection n (v n t) = c)
    (transition : ∀ i j, i ≤ j → M j →ₗ[ℤ_[p]] M i)
    (htrans : ∀ i j (hij : i ≤ j), transition i j hij (x j) = x i)
    (htrans_v : ∀ i j (hij : i ≤ j) (t : S.X j),
      transition i j hij (v j t) = v i (S.map hij t))
    (J : Set P) (hJ : Subgroup.closure J = ⊤)
    (action : ∀ n, J → M n →ₗ[ℤ_[p]] M n) (χ : J → ℤ_[p]ˣ)
    (hact : ∀ n g, action n g (x n) = (χ g : ℤ_[p]) • x n)
    (hact_v : ∀ n (g : J) (t : S.X n),
      action n g (v n t) = (χ g : ℤ_[p]) • v n (g.val • t)) :
    ∃ w, IsInvariantCuspCoefficientFamily (p := p) (P := P) S w ∧
      ∀ n, Finsupp.linearCombination ℤ_[p] (v n) (w n) = x n := by
  classical
  let B (n : ℕ) := Finsupp.linearCombination ℤ_[p] (v n)
  have hsurj (n : ℕ) : x n ∈ (B n).range := by
    rw [Finsupp.range_linearCombination]
    exact hspan n
  choose w hw using hsurj
  refine ⟨w, ⟨?_, ?_, ?_⟩, hw⟩
  · intro n
    have ha : projection n (B n (w n)) = (∑ t, w n t) • c := by
      have hs : (w n).sum (fun i (d : ℤ_[p]) => d • v n i) = ∑ i, w n i • v n i :=
        Finsupp.sum_fintype (w n) (fun i (d : ℤ_[p]) => d • v n i)
          (fun i => zero_smul ℤ_[p] (v n i))
      change projection n (Finsupp.linearCombination ℤ_[p] (v n) (w n)) = _
      rw [Finsupp.linearCombination_apply, hs, map_sum]
      simp only [map_smul, hproj_v]
      rw [Finset.sum_smul]
    apply hc
    change (∑ t, w n t) • c = (1 : ℤ_[p]) • c
    rw [← ha, hw n, hproj, one_smul]
  · intro i j hij
    have hmap := Finsupp.lmapDomain_linearCombination ℤ_[p] (S.map hij)
      (transition i j hij) (htrans_v i j hij)
    have heq : B i (Finsupp.mapDomain (S.map hij) (w j)) = transition i j hij (B j (w j)) :=
      DFunLike.congr_fun hmap (w j)
    apply hinj i
    exact heq.trans ((congrArg (transition i j hij) (hw j)).trans
      ((htrans i j hij).trans (hw i).symm))
  · intro n
    let L : Subgroup P :=
      { carrier := {g | ∀ t, w n (g • t) = w n t}
        one_mem' := fun t => congrArg (w n) (one_smul P t)
        mul_mem' := fun {a b} ha hb t => by
          rw [mul_smul, ha (b • t), hb t]
        inv_mem' := fun {a} ha t => by
          have h := (ha (a⁻¹ • t)).symm
          rwa [smul_inv_smul] at h }
    have hle : Subgroup.closure J ≤ L := by
      rw [Subgroup.closure_le]
      intro g hg t
      let a : J := ⟨g, hg⟩
      let τ : S.X n → S.X n := fun u => g • u
      have hmap : (action n a).comp (B n) =
          (χ a : ℤ_[p]) • ((B n).comp (Finsupp.lmapDomain ℤ_[p] ℤ_[p] τ)) := by
        apply Finsupp.lhom_ext
        intro u d
        change action n a (Finsupp.linearCombination ℤ_[p] (v n) (Finsupp.single u d)) =
          (χ a : ℤ_[p]) •
            Finsupp.linearCombination ℤ_[p] (v n) (Finsupp.mapDomain τ (Finsupp.single u d))
        rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, map_smul, hact_v n a u]
        exact smul_comm d (χ a : ℤ_[p]) (v n (τ u))
      have heq : Finsupp.mapDomain τ (w n) = w n := by
        apply hinj n
        have hcχ : IsUnit (χ a : ℤ_[p]) := (χ a).isUnit
        have he' : (χ a : ℤ_[p]) • B n (w n) =
            (χ a : ℤ_[p]) • B n (Finsupp.mapDomain τ (w n)) := by
          rw [hw n, ← hact n a, ← hw n]
          exact DFunLike.congr_fun hmap (w n)
        exact (hcχ.smul_bijective (β := M n)).injective he'.symm
      have hvalue := Finsupp.mapDomain_apply_of_injective
        (show Function.Injective τ from MulAction.injective g) (w n) t
      rw [heq] at hvalue
      exact hvalue
    rw [hJ] at hle
    exact fun g => hle (Subgroup.mem_top g)

/-- If the scaling identity holds for the whole group, the coefficient
construction applies with the whole group as a generating set. -/
theorem exists_invariantCuspCoefficients_of_cyclotomic_classes_of_injective_scalar
    {M : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module ℤ_[p] (M n)]
    {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]
    (c : V) (hc : Function.Injective fun a : ℤ_[p] => a • c) (x : ∀ n, M n) (v : ∀ n, S.X n → M n)
    (hinj : ∀ n, Function.Injective (Finsupp.linearCombination ℤ_[p] (v n)))
    (hspan : ∀ n, x n ∈ Submodule.span ℤ_[p] (Set.range (v n)))
    (projection : ∀ n, M n →ₗ[ℤ_[p]] V)
    (hproj : ∀ n, projection n (x n) = c)
    (hproj_v : ∀ n t, projection n (v n t) = c)
    (transition : ∀ i j, i ≤ j → M j →ₗ[ℤ_[p]] M i)
    (htrans : ∀ i j (hij : i ≤ j), transition i j hij (x j) = x i)
    (htrans_v : ∀ i j (hij : i ≤ j) (t : S.X j),
      transition i j hij (v j t) = v i (S.map hij t))
    (action : ∀ n, P → M n →ₗ[ℤ_[p]] M n) (χ : P → ℤ_[p]ˣ)
    (hact : ∀ n g, action n g (x n) = (χ g : ℤ_[p]) • x n)
    (hact_v : ∀ n (g : P) (t : S.X n),
      action n g (v n t) = (χ g : ℤ_[p]) • v n (g • t)) :
    ∃ w, IsInvariantCuspCoefficientFamily (p := p) (P := P) S w ∧
      ∀ n, Finsupp.linearCombination ℤ_[p] (v n) (w n) = x n :=
  exists_invariantCuspCoefficients_of_generating_cyclotomic_classes S c hc x v hinj hspan projection
    hproj hproj_v transition htrans htrans_v Set.univ Subgroup.closure_univ
    (fun n g => action n g.val) (fun g => χ g.val)
    (fun n g => hact n g.val) (fun n g => hact_v n g.val)

/-- Coefficients obtained in the cusp span are compatible and invariant
when the cover transition maps preserve the cusp classes and the action
scales both the original class and all cusp generators by the same unit. -/
theorem exists_invariantCuspCoefficients_of_cyclotomic_classes
    {M : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module ℤ_[p] (M n)]
    {V : Type*} [AddCommGroup V] [Module ℤ_[p] V] [Module.IsTorsionFree ℤ_[p] V]
    (c : V) (hc : c ≠ 0) (x : ∀ n, M n) (v : ∀ n, S.X n → M n)
    (hinj : ∀ n, Function.Injective (Finsupp.linearCombination ℤ_[p] (v n)))
    (hspan : ∀ n, x n ∈ Submodule.span ℤ_[p] (Set.range (v n)))
    (projection : ∀ n, M n →ₗ[ℤ_[p]] V)
    (hproj : ∀ n, projection n (x n) = c)
    (hproj_v : ∀ n t, projection n (v n t) = c)
    (transition : ∀ i j, i ≤ j → M j →ₗ[ℤ_[p]] M i)
    (htrans : ∀ i j (hij : i ≤ j), transition i j hij (x j) = x i)
    (htrans_v : ∀ i j (hij : i ≤ j) (t : S.X j),
      transition i j hij (v j t) = v i (S.map hij t))
    (action : ∀ n, P → M n →ₗ[ℤ_[p]] M n) (χ : P → ℤ_[p]ˣ)
    (hact : ∀ n g, action n g (x n) = (χ g : ℤ_[p]) • x n)
    (hact_v : ∀ n (g : P) (t : S.X n),
      action n g (v n t) = (χ g : ℤ_[p]) • v n (g • t)) :
    ∃ w, IsInvariantCuspCoefficientFamily (p := p) (P := P) S w ∧
      ∀ n, Finsupp.linearCombination ℤ_[p] (v n) (w n) = x n :=
  exists_invariantCuspCoefficients_of_cyclotomic_classes_of_injective_scalar S
    c (smul_left_injective ℤ_[p] hc) x v hinj hspan projection hproj hproj_v transition
    htrans htrans_v action χ hact hact_v

end AnabelianGeometry.CuspidalInertia
