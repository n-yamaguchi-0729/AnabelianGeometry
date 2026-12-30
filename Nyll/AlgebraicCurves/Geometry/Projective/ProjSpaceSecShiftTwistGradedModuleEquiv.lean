/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafLocalization
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafCoherence
import Mathlib.Tactic.Choose

/-! # Shifted homogeneous fractions and twist sections

Compute fractions simultaneously in every frame. For a chart intersection
the product of its coordinates gives one localizing element on each standard
affine. A common power extends all the components. A second common power
kills the differences on all pairwise overlaps.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO rO_refl rO_rO rO_bijective_of_le_le)

universe u

namespace AlgebraicGeometry.ProjSpace

open CategoryTheory Filter ProjSpaceCech ProjSpaceCech.GradedModule

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TwistLocalization

variable {A : Type u} [CommRing A] {n : ℕ} {X : Scheme.{u}}
    (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))
    (π : X ⟶ Spec (.of A)) (m : ℕ)

local notation "Idx" => Fin (n + 1)
local notation "T" => twistGradedModule φ π
local notation "D" => ProjSpaceCech.GradedModule.shift (twistGradedModule φ π) (m : ℤ)
local notation "C" => pullbackChart φ

/-- Intersection of the charts indexed by a finite set. -/
abbrev domain (I : Finset Idx) : X.Opens := ⨅ j ∈ I, C j

/-- The standard chart inside the whole space. -/
abbrev chart (i : Idx) : X.Opens := (⊤ : X.Opens) ⊓ C i

/-- Part of the chosen intersection lying in one chart. -/
abbrev part (I : Finset Idx) (i : Idx) : X.Opens := domain φ I ⊓ C i

theorem smaller (I : Finset Idx) (i : Idx) : part φ I i ≤ chart φ i :=
  inf_le_inf_right _ le_top

private theorem transition {V : X.Opens} {i j : Idx} (hi : V ≤ C i) (hj : V ≤ C j) (k : Idx) :
    rO hi (frameUnit φ i k) =
      rO hi (frameUnit φ i j) * rO hj (frameUnit φ j k) := by
  have h := (le_inf hi hj).trans (pullbackOverlap_eq_inf φ i j).ge
  simpa only [map_mul, rO_rO] using
    congrArg (rO h) (frameUnit_cocycle φ i j k).symm

private theorem agrees {g : ∀ i, Γ(X, chart φ i)} {e : ℕ} (hg : TwistCompat φ e ⊤ g)
    {V : X.Opens} {i j : Idx} (hi : V ≤ chart φ i) (hj : V ≤ chart φ j) :
    rO hi (g i) = rO (hi.trans inf_le_right) (frameUnit φ i j) ^ e *
      rO hj (g j) := by
  simpa only [map_mul, map_pow, rO_rO] using
    congrArg (rO (le_inf hi (hj.trans inf_le_right))) (hg i j)

private def factor {V : X.Opens} {i : Idx} (hi : V ≤ C i) (a : Idx → ℕ) : Γ(X, V) :=
  ∏ j, rO hi (frameUnit φ i j) ^ a j

private theorem factor_res {U V : X.Opens} {i : Idx} (h : U ≤ V) (hi : V ≤ C i) (a : Idx → ℕ) :
    rO h (factor φ hi a) = factor φ (h.trans hi) a := by
  simp only [factor, map_prod, map_pow, rO_rO]

private theorem factor_add {V : X.Opens} {i : Idx} (hi : V ≤ C i) (a b : Idx → ℕ) :
    factor φ hi (a + b) = factor φ hi a * factor φ hi b := by
  simp only [factor, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private theorem factor_change {V : X.Opens} {i j : Idx} (hi : V ≤ C i) (hj : V ≤ C j)
    (a : Idx → ℕ) : factor φ hi a =
      rO hi (frameUnit φ i j) ^ (∑ k, a k) * factor φ hj a := by
  unfold factor
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ =>
    (congrArg (· ^ a k) (transition φ hi hj k)).trans (mul_pow _ _ _)

private theorem invertible {I : Finset Idx} {a : Idx → ℕ} (ha : ∀ j ∉ I, a j = 0)
    {V : X.Opens} (h : V ≤ domain φ I) {i : Idx} (hi : V ≤ C i) :
    IsUnit (factor φ hi a) := by
  apply IsUnit.prod_univ_iff.mpr
  intro j
  by_cases hj : j ∈ I
  · have inc := h.trans ((iInf_le (fun k => ⨅ _ : k ∈ I, C k) j).trans (iInf_le _ hj))
    apply IsUnit.pow
    exact IsUnit.of_mul_eq_one _ ((transition φ hi inc i).symm.trans
      (by rw [frameUnit_self, map_one]))
  rw [ha j hj, pow_zero]
  exact isUnit_one

private def uniform (I : Finset Idx) (k : ℕ) : Idx → ℕ := fun j => if j ∈ I then k else 0

private theorem uniform_off (I : Finset Idx) (k : ℕ) : ∀ j ∉ I, uniform I k j = 0 :=
  fun _ h => ite_eq_right h

private theorem weight (I : Finset Idx) (k : ℕ) : ∑ j, uniform I k j = I.card * k := by
  simp only [uniform, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]

private def product (I : Finset Idx) (i : Idx) : Γ(X, chart φ i) :=
  ∏ j ∈ I, rO inf_le_right (frameUnit φ i j)

private theorem powers (I : Finset Idx) (i : Idx) (k : ℕ) :
    factor φ (inf_le_right : chart φ i ≤ C i) (uniform I k) = product φ I i ^ k := by
  unfold factor product
  rw [← Finset.prod_pow]
  rw [← Finset.prod_subset (Finset.subset_univ I)
    (f := fun j => rO (inf_le_right : chart φ i ≤ C i) (frameUnit φ i j) ^ uniform I k j)
    (fun j _ hj => by rw [uniform_off I k j hj, pow_zero])]
  exact Finset.prod_congr rfl fun j hj => by rw [uniform, ite_eq_left hj]

private theorem product_change (I : Finset Idx) {i j : Idx} {V : X.Opens}
    (hi : V ≤ chart φ i) (hj : V ≤ chart φ j) (k : ℕ) :
    rO hi (product φ I i) ^ k =
      rO (hi.trans inf_le_right) (frameUnit φ i j) ^ (I.card * k) *
      rO hj (product φ I j) ^ k := by
  rw [← map_pow, ← map_pow (rO hj), ← powers, ← powers, factor_res, factor_res,
    factor_change φ _ (hj.trans inf_le_right), weight]

private theorem product_open (I : Finset Idx) (i : Idx) :
    X.basicOpen (product φ I i) = part φ I i := by
  have one (j : Idx) : X.basicOpen (rO (inf_le_right : chart φ i ≤ C i)
      (frameUnit φ i j)) = C i ⊓ C j := by
    have frame : X.basicOpen (frameUnit φ i j) = C i ⊓ C j := by
      refine (Scheme.preimage_basicOpen φ (coordinateRatioSection A n i j)).symm.trans ?_
      rw [coordinateRatioSection_basicOpen, Scheme.Hom.preimage_inf]
      rfl
    rw [Scheme.basicOpen_res, frame]
    simp only [top_inf_eq, ← inf_assoc, inf_idem]
  unfold product part domain
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, X.basicOpen_of_isUnit isUnit_one]
    simp only [Finset.notMem_empty, iInf_false, iInf_top, top_inf_eq, chart]
  | insert j I hj ih =>
    rw [Finset.prod_insert hj, Scheme.basicOpen_mul, one, ih, Finset.iInf_insert]
    exact le_antisymm
      (le_inf (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_left))
        (inf_le_left.trans inf_le_left))
      (le_inf (le_inf inf_le_right (inf_le_left.trans inf_le_left))
        (le_inf (inf_le_left.trans inf_le_right) inf_le_right))

private theorem affine [IsAffineHom φ] (i : Idx) : IsAffineOpen (chart φ i) := by
  rw [chart, top_inf_eq]
  exact isAffineOpen_pullbackChart φ i

include π in
private theorem kill {V W : X.Opens} (hV : IsAffineOpen V) (f : Γ(X, V)) (inc : W ≤ V)
    (h : X.basicOpen f ≤ W) (s : Γ(X, V)) (vanish : rO inc s = 0) :
    ∀ᶠ k : ℕ in atTop, f ^ k * s = 0 := by
  have vanish' := congrArg (rO h) vanish
  rw [rO_rO, map_zero] at vanish'
  exact OModulePresheaf.eventually_killed (OModulePresheaf.isQuasicoherent_unit π)
    ⟨V, hV⟩ f s vanish'

include π in
private theorem liftPart [IsAffineHom φ] (I : Finset Idx) (i : Idx) (s : Γ(X, part φ I i)) :
    ∀ᶠ k : ℕ in atTop, ∃ t : Γ(X, chart φ i), rO (smaller φ I i) t =
      rO (smaller φ I i) (product φ I i) ^ k * s := by
  let U : X.affineOpens := ⟨_, affine φ i⟩
  let h := product_open φ I i
  refine (OModulePresheaf.eventually_lifts (OModulePresheaf.isQuasicoherent_unit π)
    U (product φ I i) (rO h.le s)).mono ?_
  rintro k ⟨t, ht⟩
  refine ⟨t, ?_⟩
  let inc := X.basicOpen_le (product φ I i)
  change rO inc t = rO inc (product φ I i ^ k) * rO h.le s at ht
  have res := congrArg (rO h.ge) ht
  erw [rO_rO, map_mul, rO_rO, rO_rO, rO_refl, map_pow] at res
  exact res

private theorem liftComponents [IsAffineHom φ] (I : Finset Idx) (s : twistObj π φ m (domain φ I)) :
    ∃ k : ℕ, ∃ t : ∀ i, Γ(X, chart φ i), TwistCompat φ (I.card * k + m) ⊤ t ∧
      ∀ i, rO (smaller φ I i) (t i) =
        rO (smaller φ I i) (product φ I i) ^ k * s.val i := by
  obtain ⟨N, hN⟩ := (eventually_all.mpr fun i => liftPart φ π I i (s.val i)).exists
  choose t ht using hN
  let e := I.card * N + m
  have glue (i j : Idx) : ∀ᶠ r : ℕ in atTop,
      rO (inf_le_left : chart φ i ⊓ C j ≤ chart φ i) (product φ I i ^ r * t i) =
        rO (inf_le_left.trans inf_le_right) (frameUnit φ i j) ^ (I.card * r + e) *
        rO (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
          (product φ I j ^ r * t j) := by
    let V := chart φ i ⊓ C j
    let W := part φ I i ⊓ C j
    have L : V ≤ chart φ i := inf_le_left
    have R : V ≤ chart φ j := le_inf le_top inf_le_right
    have inc : W ≤ V := inf_le_inf_right _ (smaller φ I i)
    have hV : IsAffineOpen V := by
      unfold V chart
      rw [top_inf_eq, ← pullbackOverlap_eq_inf]
      exact isAffineOpen_pullbackOverlap φ i j
    let g := rO L (product φ I i)
    have domainG : X.basicOpen g ≤ W := by
      unfold g
      rw [Scheme.basicOpen_res, product_open]
      exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
    let u := rO (L.trans inf_le_right) (frameUnit φ i j)
    let diff := rO L (t i) - u ^ e * rO R (t j)
    have hd : rO inc diff = 0 := by
      have li := congrArg (rO (inf_le_left : W ≤ part φ I i)) (ht i)
      have rj := congrArg (rO (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        W ≤ part φ I j)) (ht j)
      simp only [diff, u, e, map_mul, map_pow, map_sub, rO_rO,
        sub_eq_zero] at li rj ⊢
      rw [li, rj, product_change φ I (inc.trans L) (inc.trans R) N, s.compat i j, pow_add]
      ring
    refine (kill π hV g inc domainG diff hd).mono fun r hr => ?_
    change rO L (product φ I i ^ r * t i) =
      u ^ (I.card * r + e) * rO R (product φ I j ^ r * t j)
    change rO L (product φ I i) ^ r *
      (rO L (t i) - u ^ e * rO R (t j)) = 0 at hr
    rw [mul_sub, sub_eq_zero] at hr
    rw [map_mul, map_pow, hr, product_change φ I L R, map_mul, map_pow, pow_add]
    unfold u e
    simp only [pow_add]
    ring
  obtain ⟨r, hr⟩ := (eventually_all.mpr fun i => eventually_all.mpr (glue i)).exists
  refine ⟨r + N, fun i => product φ I i ^ r * t i, ?_, fun i => ?_⟩
  · rw [Nat.mul_add, Nat.add_assoc]
    exact hr
  rw [map_mul, map_pow, ht, pow_add, mul_assoc]

private theorem monomialAction (a : Idx → ℕ) (x : twistFam π φ) (e : ℤ) (i : Idx) :
    monMul T a x e i =
      factor φ (inf_le_right : chart φ i ≤ C i) a * x (e - ∑ k, (a k : ℤ)) i := by
  have reduce (S : Finset Idx) (b : ℤ) :
      monMul T (∑ j ∈ S, Pi.single j (a j)) x b i =
        (∏ j ∈ S, rO (inf_le_right : chart φ i ≤ C i) (frameUnit φ i j) ^ a j) *
          x (b - ∑ j ∈ S, (a j : ℤ)) i := by
    induction S using Finset.induction_on generalizing b with
    | empty =>
      simp only [Finset.sum_empty, Finset.prod_empty, monMul_zero, one_mul, sub_zero]
      rfl
    | insert j S hj ih =>
      erw [Finset.sum_insert hj, monMul_add_apply, monMul_single]
      -- Compute the last factor before evaluating the remaining factors.
      have general (y : twistFam π φ) (k : ℕ) (b : ℤ) :
          (((T).xMul j ^ k) y) b i =
            rO inf_le_right (frameUnit φ i j) ^ k * y (b - k) i := by
        induction k generalizing b with
        | zero =>
          rw [pow_zero, Nat.cast_zero, sub_zero, pow_zero, one_mul]; rfl
        | succ k ih =>
          erw [pow_succ', mul_apply_eq_comp, twistXMul_apply, ih]
          rw [pow_succ', mul_assoc, Nat.cast_succ, ← sub_sub, sub_right_comm]
      erw [general, ih, Finset.sum_insert hj, Finset.prod_insert hj, mul_assoc, ← sub_sub]
  have h := reduce Finset.univ e
  rw [Finset.univ_sum_single] at h
  exact h

private theorem killComponents [IsAffineHom φ] (I : Finset Idx) (e : ℤ)
    (x : twistFam π φ) (hx : x ∈ (T).grade e)
    (h : ∀ i, rO (smaller φ I i) (x e i) = 0) :
    ∃ c : Idx → ℕ, (∀ j ∉ I, c j = 0) ∧ monMul T c x = 0 := by
  obtain ⟨k, hk⟩ := (eventually_all.mpr fun i =>
    kill π (affine φ i) (product φ I i) (smaller φ I i)
      (product_open φ I i).le (x e i) (h i)).exists
  refine ⟨uniform I k, uniform_off I k, ?_⟩
  funext d i
  rw [monomialAction, powers]
  by_cases hd : d - ∑ j, (uniform I k j : ℤ) = e
  · rw [hd]
    exact hk i
  rw [hx.1 _ hd]
  exact mul_zero _



private def degree (a : Idx → ℕ) : ℤ := (∑ j, (a j : ℤ)) + m

private theorem degree_add (a b : Idx → ℕ) :
    degree m (a + b) = degree m a + ∑ j, (b j : ℤ) := by
  simp only [degree, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
  exact add_right_comm _ _ _

private def value (I : Finset Idx) (i : Idx) (x : twistFam π φ) (d : ℤ) :
    Γ(X, part φ I i) := rO (smaller φ I i) (x d i)

private theorem scaled (I : Finset Idx) (i : Idx) (x : twistFam π φ) (a b : Idx → ℕ) :
    value φ π I i (monMul T b x) (degree m (a + b)) =
      factor φ (inf_le_right : part φ I i ≤ C i) b * value φ π I i x (degree m a) := by
  erw [degree_add, value, monomialAction, add_sub_cancel_right, map_mul, factor_res]; rfl

private theorem existsReading {I : Finset Idx} (x : Frac D I) :
    ∃ g : twistObj π φ m (domain φ I), ∀ i,
      factor φ (inf_le_right : part φ I i ≤ C i) x.denExp * g.val i =
        value φ π I i x.num (degree m x.denExp) := by
  have chartwise (i : Idx) : ∃ y : Γ(X, part φ I i),
      factor φ (inf_le_right : part φ I i ≤ C i) x.denExp * y =
        value φ π I i x.num (degree m x.denExp) := by
    obtain ⟨u, hu⟩ := invertible φ x.hden (inf_le_left : part φ I i ≤ domain φ I) inf_le_right
    rw [← hu]
    exact ⟨↑(u⁻¹) * value φ π I i x.num (degree m x.denExp),
      by rw [← mul_assoc, Units.mul_inv, one_mul]⟩
  choose y hy using chartwise
  refine ⟨⟨y, ?_⟩, hy⟩
  have hx : x.num ∈ (T).grade (degree m x.denExp) := x.hnum
  have pos : 0 ≤ degree m x.denExp :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have compat : TwistCompat φ ((∑ j, x.denExp j) + m) ⊤ (x.num (degree m x.denExp)) := by
    have eq : (degree m x.denExp).toNat = (∑ j, x.denExp j) + m := by
      unfold degree
      rw [← Nat.cast_sum, ← Nat.cast_add, Int.toNat_natCast]
    rw [← eq]
    exact hx.2.2 pos
  intro i j
  let W := part φ I i ⊓ C j
  have L : W ≤ part φ I i := inf_le_left
  have R : W ≤ part φ I j := le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have eq := agrees φ compat (L.trans (smaller φ I i)) (R.trans (smaller φ I j))
  have ei := congrArg (rO L) (hy i)
  have ej := congrArg (rO R) (hy j)
  simp only [value, map_mul, factor_res, rO_rO] at ei ej
  apply (invertible φ x.hden (L.trans inf_le_left) (L.trans inf_le_right)).mul_left_cancel
  rw [ei, eq, ← ej, factor_change φ (L.trans inf_le_right) (R.trans inf_le_right), pow_add]
  ring

private def read {I : Finset Idx} (x : Frac D I) : twistObj π φ m (domain φ I) :=
  (existsReading φ π m x).choose

private theorem read_eq {I : Finset Idx} (x : Frac D I) (i : Idx) :
    value φ π I i x.num (degree m x.denExp) =
      factor φ (inf_le_right : part φ I i ≤ C i) x.denExp * (read φ π m x).val i :=
  ((existsReading φ π m x).choose_spec i).symm

private theorem equivalent {I : Finset Idx} {x y : Frac D I} (h : Frac.Rel D I x y) :
    read φ π m x = read φ π m y := by
  obtain ⟨c, hc, cross⟩ := h
  apply twistObj.ext
  funext i
  let a := x.denExp + (c + y.denExp)
  have ha : ∀ j ∉ I, a j = 0 := Frac.supp_add I x.hden (Frac.supp_add I hc y.hden)
  apply (invertible φ ha (inf_le_left : part φ I i ≤ domain φ I) inf_le_right).mul_left_cancel
  have eq := congrArg (fun z : twistFam π φ => value φ π I i z (degree m a)) cross
  change value φ π I i (monMul T (c + y.denExp) x.num) (degree m a) =
    value φ π I i (monMul T (c + x.denExp) y.num) (degree m a) at eq
  unfold a at eq ⊢
  erw [scaled, read_eq, show x.denExp + (c + y.denExp) = y.denExp + (c + x.denExp) by
    ac_rfl, scaled, read_eq] at eq
  simp only [factor_add] at eq ⊢
  refine Eq.trans ?_ (Eq.trans eq ?_) <;> ac_rfl

private theorem read_add {I : Finset Idx} (x y : Frac D I) :
    read φ π m (Frac.addRep D I x y) = read φ π m x + read φ π m y := by
  apply twistObj.ext
  funext i
  apply (invertible φ (Frac.addRep D I x y).hden
    (inf_le_left : part φ I i ≤ domain φ I) inf_le_right).mul_left_cancel
  rw [← read_eq]
  change value φ π I i (monMul T y.denExp x.num + monMul T x.denExp y.num)
    (degree m (x.denExp + y.denExp)) =
    factor φ (inf_le_right : part φ I i ≤ C i) (x.denExp + y.denExp) *
      ((read φ π m x).val i + (read φ π m y).val i)
  have add (p q : twistFam π φ) (b : ℤ) : value φ π I i (p + q) b =
      value φ π I i p b + value φ π I i q b :=
    map_add (rO (smaller φ I i)) (p b i) (q b i)
  erw [add, scaled, read_eq, add_comm x.denExp, scaled, read_eq, factor_add, mul_add]
  congr 1 <;> ac_rfl

private theorem read_smul (a : A) {I : Finset Idx} (x : Frac D I) :
    read φ π m (I := I) ⟨x.denExp, x.hden, a • x.num, Submodule.smul_mem _ a x.hnum⟩ =
      a • read φ π m x := by
  apply twistObj.ext
  funext i
  apply (invertible φ x.hden (inf_le_left : part φ I i ≤ domain φ I) inf_le_right).mul_left_cancel
  erw [← read_eq φ π m (I := I) ⟨x.denExp, x.hden, a • x.num, Submodule.smul_mem _ a x.hnum⟩ i]
  change value φ π I i (a • x.num) (degree m x.denExp) =
    factor φ (inf_le_right : part φ I i ≤ C i) x.denExp *
      (rO inf_le_left ((Scheme.TwoAffineOpenCover.algebraOfHom π (domain φ I)).algebraMap a) *
        (read φ π m x).val i)
  unfold value
  erw [twistFam.smul_apply, map_mul, restrictFun_algebraMap', restrictFun_algebraMap']
  have eq := read_eq φ π m x i
  unfold value at eq
  rw [eq]
  ac_rfl

private def localize (I : Finset Idx) : sec D I →ₗ[A] twistObj π φ m (domain φ I) where
  toFun := Quotient.lift (read φ π m) (fun _ _ h => equivalent φ π m h)
  map_add' := by
    rintro ⟨x⟩ ⟨y⟩
    exact read_add φ π m x y
  map_smul' := by
    rintro a ⟨x⟩
    exact read_smul φ π m a x

private theorem faithful [IsAffineHom φ] (I : Finset Idx) :
    Function.Injective (localize φ π m I) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x⟩ hx
  change read φ π m x = 0 at hx
  have van (i : Idx) : value φ π I i x.num (degree m x.denExp) = 0 := by
    rw [read_eq, hx, twistObj.zero_val, Pi.zero_apply, mul_zero]
  obtain ⟨a, ha, eq⟩ := killComponents φ π I (degree m x.denExp) x.num x.hnum van
  refine (sec_mk_eq D I).mpr ⟨a, ha, ?_⟩
  change monMul T (a + 0) x.num = monMul T (a + x.denExp) 0
  rw [add_zero, eq, map_zero]

private theorem full [IsAffineHom φ] (I : Finset Idx) :
    Function.Surjective (localize φ π m I) := by
  intro g
  obtain ⟨k, t, ht, values⟩ := liftComponents φ π m I g
  let e := I.card * k + m
  let z := objToTwistFam φ π e ⟨t, ht⟩
  have degreeEq : degree m (uniform I k) = (e : ℤ) := by
    rw [degree, ← Nat.cast_sum, weight, ← Nat.cast_add]
  have mem : z ∈ (D).grade (∑ j, (uniform I k j : ℤ)) := by
    change z ∈ (T).grade (degree m (uniform I k))
    rw [degreeEq]
    exact objToTwistFam_mem φ π e _
  let x : Frac D I := ⟨uniform I k, uniform_off I k, z, mem⟩
  refine ⟨sec.mk _ _ x, twistObj.ext ?_⟩
  funext i
  change (read φ π m x).val i = g.val i
  apply (invertible φ x.hden (inf_le_left : part φ I i ≤ domain φ I) inf_le_right).mul_left_cancel
  rw [← read_eq]
  change value φ π I i z (degree m (uniform I k)) =
    factor φ (inf_le_right : part φ I i ≤ C i) (uniform I k) * g.val i
  have eq := congrArg (rO (smaller φ I i)) (powers φ I i k)
  rw [factor_res, map_pow] at eq
  rw [eq, degreeEq, value]
  have ze : z e = t := ite_eq_left rfl
  rw [ze, values]

private theorem restrict {I J : Finset Idx} (h : I ⊆ J) (x : sec D I) :
    localize φ π m J (secIncl D h x) =
      twistRes π φ m (le_iInf fun i => le_iInf fun hi =>
        (iInf_le _ i).trans (iInf_le _ (h hi)) : domain φ J ≤ domain φ I)
        (localize φ π m I x) := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  let b : Frac D J := ⟨a.denExp, fun k hk => a.hden k (fun l => hk (h l)), a.num, a.hnum⟩
  apply twistObj.ext
  funext i
  have inc : part φ J i ≤ part φ I i := inf_le_inf_right _
    (le_iInf fun k => le_iInf fun hk => (iInf_le _ k).trans (iInf_le _ (h hk)))
  change (read φ π m b).val i = rO inc ((read φ π m a).val i)
  apply (invertible φ b.hden (inf_le_left : part φ J i ≤ domain φ J) inf_le_right).mul_left_cancel
  rw [← read_eq]
  have eq := congrArg (rO inc) (read_eq φ π m a i)
  simpa only [b, value, rO_rO, map_mul, factor_res] using eq

/-- A chart function is the value of a global homogeneous numerator in that frame. -/
theorem liftChart [IsAffineHom φ] (j : Idx) (s : Γ(X, C j)) :
    ∃ e : ℤ, ∃ x ∈ (T).grade e, x e j = rO inf_le_right s := by
  have inc : domain φ {j} ≤ C j := (iInf_le _ j).trans (iInf_le _ (Finset.mem_singleton_self _))
  let g : twistObj π φ 0 (domain φ {j}) :=
    ⟨fun i => rO (inf_le_left.trans inc) s, by
      intro i l
      rw [pow_zero, one_mul, rO_rO, rO_rO]⟩
  obtain ⟨k, t, ht, hv⟩ := liftComponents φ π 0 {j} g
  let e := ({j} : Finset Idx).card * k + 0
  let x := objToTwistFam φ π e ⟨t, ht⟩
  refine ⟨e, x, objToTwistFam_mem φ π e _, ?_⟩
  have back : chart φ j ≤ part φ {j} j := by
    refine le_inf (le_iInf fun l => le_iInf fun hl => ?_) inf_le_right
    obtain rfl := Finset.mem_singleton.mp hl
    exact inf_le_right
  have atj := hv j
  have unit : product φ {j} j = 1 := by
    rw [product, Finset.prod_singleton, frameUnit_self, map_one]
  rw [unit, map_one, one_pow, one_mul] at atj
  have eq : x e = t := ite_eq_left rfl
  rw [eq]
  apply (rO_bijective_of_le_le (smaller φ {j} j) back).injective
  rw [atj, rO_rO]

/-- A homogeneous family vanishing in one frame is killed by a power of that coordinate. -/
theorem killChart [IsAffineHom φ] (j : Idx) (e : ℤ) (he : 0 ≤ e)
    (x : twistFam π φ) (hx : x ∈ (T).grade e) (h : x e j = 0) :
    ∃ k : ℕ, ((T).xMul j ^ k) x = 0 := by
  have van (i : Idx) : rO (smaller φ {j} i) (x e i) = 0 := by
    have inc : part φ {j} i ≤ chart φ j :=
      le_inf le_top (inf_le_left.trans ((iInf_le _ j).trans (iInf_le _
        (Finset.mem_singleton_self _))))
    rw [agrees φ (hx.2.2 he) (smaller φ {j} i) inc, h, map_zero, mul_zero]
  obtain ⟨c, hc, kill⟩ := killComponents φ π {j} e x hx van
  have eq : c = Pi.single j (c j) := by
    funext i
    by_cases hij : i = j
    · subst i
      rw [Pi.single_eq_same]
    rw [Pi.single_eq_of_ne hij]
    exact hc i (mt Finset.mem_singleton.mp hij)
  rw [eq, monMul_single] at kill
  exact ⟨c j, kill⟩

end TwistLocalization

open TwistLocalization in
theorem exists_sec_shift_twistGradedModule_equiv
    {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
    (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) [IsAffineHom φ]
    (π : X ⟶ Spec (.of A)) (m : ℕ) :
    ∃ e : ∀ (I : Finset (Fin (N + 1))), I.Nonempty →
        (ProjSpaceCech.GradedModule.sec ((ProjSpace.twistGradedModule φ π).shift (m : ℤ)) I
          ≃ₗ[A] ProjSpace.twistObj π φ m (⨅ i ∈ I, ProjSpace.pullbackChart φ i)),
      ∀ (I J : Finset (Fin (N + 1))) (hI : I.Nonempty) (hIJ : I ⊆ J)
        (x : ProjSpaceCech.GradedModule.sec ((ProjSpace.twistGradedModule φ π).shift (m : ℤ)) I),
        e J (hI.mono hIJ) (ProjSpaceCech.GradedModule.secIncl _ hIJ x)
          = ProjSpace.twistRes π φ m
              (le_iInf fun i => le_iInf fun hi => (iInf_le _ i).trans (iInf_le _ (hIJ hi)) :
                (⨅ i ∈ J, ProjSpace.pullbackChart φ i) ≤ ⨅ i ∈ I, ProjSpace.pullbackChart φ i)
              (e I hI x) := by
  exact ⟨fun I _ => LinearEquiv.ofBijective (localize φ π m I)
    ⟨faithful φ π m I, full φ π m I⟩, fun _ _ _ h x => TwistLocalization.restrict φ π m h x⟩

end AlgebraicGeometry.ProjSpace
