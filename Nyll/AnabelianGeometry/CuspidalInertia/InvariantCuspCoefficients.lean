module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.NumberTheory.Padics.RingHoms
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.InverseSystems.CompatibilityAndSurjectivity
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ProCGroup

/-! # Fixed cusps from invariant coefficients

The fixed-point equivalence in Lemma 5.2 of Naganori Yamaguchi,
*Metabelian geometry over hyperbolic curves*.
-/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.InverseSystems
open scoped BigOperators

namespace AnabelianGeometry.CuspidalInertia

variable {p : ℕ} [Fact p.Prime]
variable {P : Type*} [Group P] [TopologicalSpace P]

private theorem card_orbit_eq_prime_pow
    (hP : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) P)
    {T : Type*} [TopologicalSpace T] [DiscreteTopology T] [MulAction P T]
    (t : T) (ht : Continuous (fun g : P => g • t)) :
    ∃ n : ℕ, Nat.card (MulAction.orbit P t) = p ^ n := by
  have hopen : IsOpen (MulAction.stabilizer P t : Set P) :=
    (isOpen_discrete ({t} : Set T)).preimage ht
  obtain ⟨U, hU⟩ := hP.exists_openNormalSubgroupInClass_sub_open_nhds_of_one
    hopen (Subgroup.one_mem (MulAction.stabilizer P t))
  let : Finite (P ⧸ (U.val : Subgroup P)) := U.property.1
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp U.property.2
  have hdiv := Subgroup.index_dvd_of_le (H := (U.val : Subgroup P))
    (K := MulAction.stabilizer P t) hU
  rw [Subgroup.index_eq_card (U.val : Subgroup P), hm] at hdiv
  obtain ⟨n, _, hn⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdiv
  refine ⟨n, ?_⟩
  exact (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer P t)).trans hn

omit [TopologicalSpace P] in
private theorem sum_eq_zero_of_orbit_sums
    {R T : Type*} [Semiring R] [Fintype T] [MulAction P T]
    (v : T → R) (hinv : ∀ (g : P) (t : T), v (g • t) = v t)
    (horbit : ∀ t : T, (Nat.card (MulAction.orbit P t) : R) * v t = 0) :
    (∑ t, v t) = 0 := by
  classical
  let O := MulAction.orbitRel.Quotient P T
  let : Fintype O := Fintype.ofFinite O
  let : ∀ o : O, Fintype (MulAction.orbit P o.out) := fun _ => Fintype.ofFinite _
  let e := MulAction.selfEquivSigmaOrbits P T
  have hsum (o : O) : (∑ t : MulAction.orbit P o.out, v t) = 0 := by
    have hw (t : MulAction.orbit P o.out) : v t = v o.out := by
      obtain ⟨g, hg⟩ := t.property
      rw [← hg, hinv]
    calc
      (∑ t : MulAction.orbit P o.out, v t) =
          ∑ _t : MulAction.orbit P o.out, v o.out := Finset.sum_congr rfl fun t _ => hw t
      _ = 0 := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
        exact horbit o.out
  have he : (∑ t : T, v t) = ∑ a : Σ o : O, MulAction.orbit P o.out, v a.2 :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [he, Fintype.sum_sigma]
  exact Finset.sum_eq_zero fun o _ => hsum o

omit [TopologicalSpace P] in
private theorem exists_fixed_of_invariant_sum_one
    {T : Type*} [Fintype T] [MulAction P T]
    (hcard : ∀ t : T, ∃ n : ℕ, Nat.card (MulAction.orbit P t) = p ^ n) (w : T → ℤ_[p])
    (haug : (∑ t, w t) = 1) (hinv : ∀ (g : P) (t : T), w (g • t) = w t) :
    Nonempty (MulAction.fixedPoints P T) := by
  classical
  by_contra hn
  let r : ℤ_[p] →+* ZMod p := PadicInt.toZMod
  have hzero := sum_eq_zero_of_orbit_sums (fun t => r (w t))
    (fun g t => congrArg r (hinv g t)) (by
      intro t
      obtain ⟨n, hcard⟩ := hcard t
      have hnpos : n ≠ 0 := by
        intro hzero
        have hone : Nat.card (MulAction.orbit P t) = 1 := by rw [hcard, hzero, pow_zero]
        have hsub : Subsingleton (MulAction.orbit P t) :=
          (Nat.card_eq_one_iff_unique.mp hone).1
        apply hn
        refine ⟨⟨t, MulAction.mem_fixedPoints'.mpr ?_⟩⟩
        intro x hx
        exact congrArg Subtype.val (hsub.elim ⟨x, hx⟩ ⟨t, MulAction.mem_orbit_self t⟩)
      rw [hcard, Nat.cast_pow, ZMod.natCast_self, zero_pow hnpos, zero_mul])
  rw [← map_sum, haug, map_one] at hzero
  exact one_ne_zero hzero

variable (S : InverseSystem (I := ℕ))
variable [∀ n, Fintype (S.X n)] [∀ n, DiscreteTopology (S.X n)] [∀ n, MulAction P (S.X n)]

/-- The compatible, invariant families of cusp coefficients of augmentation one. -/
def IsInvariantCuspCoefficientFamily (w : ∀ n, S.X n →₀ ℤ_[p]) : Prop :=
  (∀ n, ∑ t, w n t = 1) ∧
    (∀ i j (hij : i ≤ j), Finsupp.mapDomain (S.map hij) (w j) = w i) ∧
    ∀ n (g : P) (t : S.X n), w n (g • t) = w n t

omit [TopologicalSpace P] in
/-- The fixed-point equivalence in Lemma 5.2. Equivariance lets us take the
inverse limit of the finite fixed-point sets. Surjectivity of the transition
maps is not needed for this equivalence. -/
theorem exists_fixed_cusp_iff_exists_invariantCuspCoefficients_of_primePower_orbits
    (horbit : ∀ n (t : S.X n), ∃ r : ℕ, Nat.card (MulAction.orbit P t) = p ^ r)
    (hequiv : ∀ i j (hij : i ≤ j) (g : P) (t : S.X j), S.map hij (g • t) = g • S.map hij t) :
    (∃ t : S.inverseLimit, ∀ n (g : P), g • t.val n = t.val n) ↔
      ∃ w, IsInvariantCuspCoefficientFamily (p := p) (P := P) S w := by
  classical
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun n => Finsupp.single (t.val n) 1, ?_, ?_, ?_⟩
    · intro n
      rw [Finset.sum_eq_single (t.val n)]
      · exact Finsupp.single_eq_same
      · intro x _ hx
        exact Finsupp.single_eq_of_ne hx
      · intro h
        exact (h (Finset.mem_univ _)).elim
    · intro i j hij
      rw [Finsupp.mapDomain_single, t.property i j hij]
    · intro n g x
      have hsmul : g • t.val n = g • x ↔ t.val n = x := (MulAction.injective g).eq_iff
      have heq : t.val n = g • x ↔ t.val n = x := by
        rw [ht n g] at hsmul
        exact hsmul
      simp only [Finsupp.single_apply, eq_comm (a := g • x), heq, eq_comm (a := x)]
  · rintro ⟨w, haug, _, hinv⟩
    let F : InverseSystem (I := ℕ) :=
      { X := fun n => MulAction.fixedPoints P (S.X n)
        topologicalSpace := fun _ => inferInstance
        map := fun {i j} hij t => ⟨S.map hij t, by
          intro g
          rw [← hequiv i j hij g t, t.property g]⟩
        continuous_map := fun _ => continuous_of_discreteTopology
        map_id := fun i => funext fun t => Subtype.ext (S.map_id_apply i t)
        map_comp := fun hij hjk => funext fun t => Subtype.ext (S.map_comp_apply hij hjk t) }
    let : ∀ n, Finite (F.X n) := fun _ => Subtype.finite
    let : ∀ n, DiscreteTopology (F.X n) := fun n =>
      inferInstanceAs (DiscreteTopology (MulAction.fixedPoints P (S.X n)))
    let : ∀ n, Nonempty (F.X n) := fun n =>
      exists_fixed_of_invariant_sum_one (horbit n) (w n) (haug n) (hinv n)
    obtain ⟨t⟩ := F.nonempty_inverseLimit_of_finite
      (fun i j => ⟨max i j, le_max_left i j, le_max_right i j⟩)
    exact ⟨⟨fun n => t.val n, fun i j hij => congrArg Subtype.val (t.property i j hij)⟩,
      fun n g => (t.val n).property g⟩

/-- The fixed-point equivalence in Lemma 5.2. Equivariance lets us take the
inverse limit of the finite fixed-point sets. Surjectivity of the transition
maps is not needed for this equivalence. -/
theorem exists_fixed_cusp_iff_exists_invariantCuspCoefficients
    (hP : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) P)
    (hcont : ∀ n (t : S.X n), Continuous (fun g : P => g • t))
    (hequiv : ∀ i j (hij : i ≤ j) (g : P) (t : S.X j), S.map hij (g • t) = g • S.map hij t) :
    (∃ t : S.inverseLimit, ∀ n (g : P), g • t.val n = t.val n) ↔
      ∃ w, IsInvariantCuspCoefficientFamily (p := p) (P := P) S w :=
  exists_fixed_cusp_iff_exists_invariantCuspCoefficients_of_primePower_orbits S
    (fun n t => card_orbit_eq_prime_pow hP t (hcont n t)) hequiv

omit [∀ n, Fintype (S.X n)] [∀ n, DiscreteTopology (S.X n)] in
/-- The coordinatewise cusp action on the space of compatible lifts. -/
@[instance_reducible] def cuspInverseLimitAction
    (hequiv : ∀ i j (hij : i ≤ j) (g : P) (t : S.X j), S.map hij (g • t) = g • S.map hij t) :
    MulAction P S.inverseLimit where
  smul g t := ⟨fun n => g • t.val n, fun i j hij =>
    (hequiv i j hij g (t.val j)).trans (congrArg (g • ·) (t.property i j hij))⟩
  one_smul t := Subtype.ext (funext fun n => one_smul P (t.val n))
  mul_smul g h t := Subtype.ext (funext fun n => mul_smul g h (t.val n))

omit [∀ n, Fintype (S.X n)] [∀ n, DiscreteTopology (S.X n)] in
private def transitionOrbitMap
    (hequiv : ∀ i j (hij : i ≤ j) (g : P) (t : S.X j), S.map hij (g • t) = g • S.map hij t)
    (t : S.inverseLimit) {i j : ℕ} (hij : i ≤ j) :
    MulAction.orbit P (t.val j) → MulAction.orbit P (t.val i) :=
  fun x => ⟨S.map hij x, by
    obtain ⟨g, hg⟩ := x.property
    exact ⟨g, (congrArg (g • ·) (t.property i j hij)).symm.trans
      ((hequiv i j hij g (t.val j)).symm.trans (congrArg (S.map hij) hg))⟩⟩

omit [TopologicalSpace P] [∀ n, Fintype (S.X n)] [∀ n, DiscreteTopology (S.X n)] in
private theorem transitionOrbitMap_surjective
    (hequiv : ∀ i j (hij : i ≤ j) (g : P) (t : S.X j), S.map hij (g • t) = g • S.map hij t)
    (t : S.inverseLimit) {i j : ℕ} (hij : i ≤ j) :
    Function.Surjective (transitionOrbitMap S hequiv t hij) := by
  intro x
  obtain ⟨g, hg⟩ := x.property
  refine ⟨⟨g • t.val j, ⟨g, rfl⟩⟩, Subtype.ext ?_⟩
  exact (hequiv i j hij g (t.val j)).trans ((congrArg (g • ·) (t.property i j hij)).trans hg)

omit [TopologicalSpace P] [∀ n, Fintype (S.X n)] [∀ n, DiscreteTopology (S.X n)] in
/-- A lift whose finite-level orbits have uniformly bounded cardinality has a
finite orbit. At a stage of maximal cardinality, its orbit projects injectively. -/
theorem finite_cuspOrbit_of_bounded_stageOrbits
    [∀ n, Finite (S.X n)]
    (hequiv : ∀ i j (hij : i ≤ j) (g : P) (t : S.X j), S.map hij (g • t) = g • S.map hij t)
    (t : S.inverseLimit) (b : ℕ) (hb : ∀ j, Nat.card (MulAction.orbit P (t.val j)) ≤ b) :
    let : MulAction P S.inverseLimit := cuspInverseLimitAction S hequiv
    (MulAction.orbit P t).Finite := by
  classical
  intro action
  let f (n : ℕ) := Nat.card (MulAction.orbit P (t.val n))
  let q (m : ℕ) := ∃ n, f n = m
  let m := Nat.findGreatest q b
  obtain ⟨n, hn⟩ : q m := Nat.findGreatest_spec (hb 0) ⟨0, rfl⟩
  have hmax (j : ℕ) : f j ≤ f n := by
    rw [hn]
    by_contra! hlt
    exact Nat.findGreatest_is_greatest hlt (hb j) ⟨j, rfl⟩
  let pr : MulAction.orbit P t → MulAction.orbit P (t.val n) := fun x =>
    ⟨x.val.val n, by
      obtain ⟨g, hg⟩ := x.property
      exact ⟨g, congrArg (fun y : S.inverseLimit => y.val n) hg⟩⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective pr
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  funext j
  let k := max j n
  let prk (z : MulAction.orbit P t) : MulAction.orbit P (t.val k) :=
    ⟨z.val.val k, by
      obtain ⟨g, hg⟩ := z.property
      exact ⟨g, congrArg (fun a : S.inverseLimit => a.val k) hg⟩⟩
  let fn := transitionOrbitMap S hequiv t (le_max_right j n)
  have hs := transitionOrbitMap_surjective S hequiv t (le_max_right j n)
  have hcard : f k = f n := le_antisymm (hmax k) (Nat.card_le_card_of_surjective fn hs)
  have hinj : Function.Injective fn := (Nat.bijective_iff_surjective_and_card fn).mpr
    ⟨hs, hcard⟩ |>.injective
  have hkn (z : MulAction.orbit P t) : fn (prk z) = pr z :=
    Subtype.ext (z.val.property n k (le_max_right j n))
  have hk : x.val.val k = y.val.val k :=
    congrArg Subtype.val (hinj ((hkn x).trans (hxy.trans (hkn y).symm)))
  exact (x.val.property j k (le_max_left j n)).symm.trans
    ((congrArg (S.map (le_max_left j n)) hk).trans (y.val.property j k (le_max_left j n)))

private theorem sum_masked_mapDomain
    {A B R : Type*} [Fintype A] [Fintype B] [AddCommMonoid R]
    (f : A → B) (D : Set B) [DecidablePred (· ∈ D)] (w : A →₀ R) :
    (∑ b, if b ∈ D then Finsupp.mapDomain f w b else 0) =
      ∑ a, if f a ∈ D then w a else 0 := by
  let F (b : B) : R →+ R := if b ∈ D then AddMonoidHom.id R else 0
  have hF (b : B) (x : R) : F b x = if b ∈ D then x else 0 := by
    by_cases h : b ∈ D <;> simp only [F, h, ite_true, ite_false, AddMonoidHom.id_apply,
      AddMonoidHom.zero_apply]
  simp only [← hF]
  rw [← Finsupp.sum_fintype _ _ (fun b => map_zero (F b)),
    Finsupp.sum_mapDomain_index_addMonoidHom F,
    Finsupp.sum_fintype _ _ (fun a => map_zero (F (f a)))]

open scoped Classical in
omit [TopologicalSpace P] [∀ n, DiscreteTopology (S.X n)] in
private theorem exists_stage_point_small_orbit
    (horbit : ∀ n (t : S.X n), ∃ r : ℕ, Nat.card (MulAction.orbit P t) = p ^ r)
    (hequiv : ∀ i j (hij : i ≤ j) (g : P) (t : S.X j), S.map hij (g • t) = g • S.map hij t)
    {n m : ℕ} (hnm : n ≤ m) (a : S.X n)
    (w : ∀ n, S.X n →₀ ℤ_[p]) (hw : IsInvariantCuspCoefficientFamily (P := P) S w)
    (r : ℕ)
    (hnz : PadicInt.toZModPow r (∑ t : S.X n, if t ∈ MulAction.orbit P a then w n t else 0) ≠
      0) :
    ∃ t : S.X m, S.map hnm t ∈ MulAction.orbit P a ∧
      Nat.card (MulAction.orbit P t) ≤ p ^ r := by
  classical
  by_contra hnone
  let D := MulAction.orbit P a
  let R : ℤ_[p] →+* ZMod (p ^ r) := PadicInt.toZModPow r
  let v (t : S.X m) := R (if S.map hnm t ∈ D then w m t else 0)
  have hv (g : P) (t : S.X m) : v (g • t) = v t := by
    have hmem : g • S.map hnm t ∈ D ↔ S.map hnm t ∈ D := by
      constructor
      · rintro ⟨u, hu⟩
        change u • a = g • S.map hnm t at hu
        refine ⟨g⁻¹ * u, ?_⟩
        change (g⁻¹ * u) • a = S.map hnm t
        rw [mul_smul, hu, inv_smul_smul]
      · rintro ⟨u, hu⟩
        change u • a = S.map hnm t at hu
        refine ⟨g * u, ?_⟩
        change (g * u) • a = g • S.map hnm t
        rw [mul_smul, hu]
    change R (if S.map hnm (g • t) ∈ D then w m (g • t) else 0) = _
    rw [hequiv n m hnm g t, hmem, hw.2.2 m g t]
  have hz : (∑ t, v t) = 0 := by
    apply sum_eq_zero_of_orbit_sums v hv
    intro t
    by_cases ht : S.map hnm t ∈ D
    · obtain ⟨j, hj⟩ := horbit m t
      have hrj : r ≤ j := by
        by_contra! hlt
        apply hnone
        exact ⟨t, ht, hj.trans_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hlt.le)⟩
      have hzmod : (Nat.card (MulAction.orbit P t) : ZMod (p ^ r)) = 0 := by
        rw [ZMod.natCast_eq_zero_iff, hj]
        exact pow_dvd_pow p hrj
      rw [hzmod, zero_mul]
    · change _ * R (if S.map hnm t ∈ D then w m t else 0) = 0
      rw [ite_eq_right ht, map_zero, mul_zero]
  change (∑ t : S.X m, R (if S.map hnm t ∈ D then w m t else 0)) = 0 at hz
  rw [← map_sum, ← sum_masked_mapDomain (S.map hnm) D, hw.2.1 n m hnm] at hz
  exact hnz hz

omit [TopologicalSpace P] in
/-- The rigidity assertion in Lemma 5.2. If only one lift has finite orbit,
the compatible invariant coefficients of augmentation one are its point masses.
The proof uses finite-level orbit divisibility modulo every prime power. -/
theorem eq_single_of_unique_finite_cuspOrbit_of_primePower_orbits
    (horbit : ∀ n (t : S.X n), ∃ r : ℕ, Nat.card (MulAction.orbit P t) = p ^ r)
    (hequiv : ∀ i j (hij : i ≤ j) (g : P) (t : S.X j), S.map hij (g • t) = g • S.map hij t)
    (w : ∀ n, S.X n →₀ ℤ_[p]) (hw : IsInvariantCuspCoefficientFamily (P := P) S w) :
    let : MulAction P S.inverseLimit := cuspInverseLimitAction S hequiv
    (∀ x y : S.inverseLimit, (MulAction.orbit P x).Finite → (MulAction.orbit P y).Finite →
      x = y) →
      ∃ t : S.inverseLimit, (∀ n (g : P), g • t.val n = t.val n) ∧
        ∀ n, w n = Finsupp.single (t.val n) 1 := by
  classical
  intro action hunique
  obtain ⟨t, ht⟩ := (exists_fixed_cusp_iff_exists_invariantCuspCoefficients_of_primePower_orbits
    S horbit hequiv).mpr ⟨w, hw⟩
  refine ⟨t, ht, ?_⟩
  have htfix (g : P) : g • t = t := Subtype.ext (funext fun n => ht n g)
  have htfin : (MulAction.orbit P t).Finite := by
    apply (Set.finite_singleton t).subset
    rintro a ⟨g, hg⟩
    exact (hg.symm.trans (htfix g))
  have hzero (n : ℕ) (a : S.X n) (ha : a ≠ t.val n) : w n a = 0 := by
    by_contra hna
    let D := MulAction.orbit P a
    let s : ℤ_[p] := ∑ b : S.X n, if b ∈ D then w n b else 0
    have hs : s ≠ 0 := by
      let : Fintype D := Fintype.ofFinite D
      have hm : s = ∑ b : D, w n b := by
        change (∑ b, if b ∈ D then w n b else 0) = _
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype _ (fun b => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _
      have hm' : (∑ b : D, w n b) = ∑ _b : D, w n a := by
        apply Finset.sum_congr rfl
        rintro ⟨b, g, rfl⟩ _
        exact hw.2.2 n g a
      have hcard : (Fintype.card D : ℤ_[p]) ≠ 0 := by
        let : Nonempty D := ⟨⟨a, MulAction.mem_orbit_self a⟩⟩
        exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [hm, hm', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_ne_zero hcard hna
    have hex : ∃ r : ℕ, PadicInt.toZModPow r s ≠ 0 := by
      by_contra! h
      apply hs
      exact PadicInt.ext_of_toZModPow.mp fun r => (h r).trans (map_zero _).symm
    obtain ⟨r, hr⟩ := hex
    let F : InverseSystem (I := ℕ) :=
      { X := fun j => {b : S.X (n + j) //
          S.map (Nat.le_add_right n j) b ∈ D ∧ Nat.card (MulAction.orbit P b) ≤ p ^ r}
        topologicalSpace := fun _ => inferInstance
        map := fun {i j} hij b => ⟨S.map (Nat.add_le_add_left hij n) b.val, by
          constructor
          · rw [S.map_comp_apply]
            exact b.property.1
          · let h := Nat.add_le_add_left hij n
            let f : MulAction.orbit P b.val → MulAction.orbit P (S.map h b.val) :=
              fun x => ⟨S.map h x, by
                obtain ⟨g, hg⟩ := x.property
                exact ⟨g, (hequiv (n + i) (n + j) h g b.val).symm.trans
                  (congrArg (S.map h) hg)⟩⟩
            have hf : Function.Surjective f := by
              rintro ⟨x, g, hg⟩
              exact ⟨⟨g • b.val, ⟨g, rfl⟩⟩,
                Subtype.ext ((hequiv (n + i) (n + j) h g b.val).trans hg)⟩
            exact (Nat.card_le_card_of_surjective f hf).trans b.property.2⟩
        continuous_map := fun _ => continuous_of_discreteTopology
        map_id := fun i => funext fun b => Subtype.ext (S.map_id_apply (n + i) b.val)
        map_comp := fun hij hjk => funext fun b => Subtype.ext (S.map_comp_apply _ _ b.val) }
    let : ∀ j, Finite (F.X j) := fun _ => Subtype.finite
    let : ∀ j, DiscreteTopology (F.X j) := fun _ => inferInstanceAs (DiscreteTopology (Subtype _))
    let : ∀ j, Nonempty (F.X j) := fun j => by
      obtain ⟨b, hb⟩ := exists_stage_point_small_orbit S horbit hequiv (Nat.le_add_right n j)
        a w hw r hr
      exact ⟨⟨b, hb⟩⟩
    obtain ⟨z⟩ := F.nonempty_inverseLimit_of_finite
      (fun i j => ⟨max i j, le_max_left i j, le_max_right i j⟩)
    let y : S.inverseLimit := ⟨fun j => S.map (Nat.le_add_left j n) (z.val j).val, by
      intro i j hij
      have hz : S.map (Nat.add_le_add_left hij n) (z.val j).val = (z.val i).val :=
        congrArg Subtype.val (z.property i j hij)
      change S.map hij (S.map (Nat.le_add_left j n) (z.val j).val) =
        S.map (Nat.le_add_left i n) (z.val i).val
      rw [← hz, S.map_comp_apply, S.map_comp_apply]⟩
    have hstage (j : ℕ) : y.val (n + j) = (z.val j).val := by
      have hz : S.map (Nat.add_le_add_left (Nat.le_add_left j n) n)
          (z.val (n + j)).val = (z.val j).val :=
        congrArg Subtype.val (z.property j (n + j) (Nat.le_add_left j n))
      exact hz
    have hyfin : (MulAction.orbit P y).Finite := by
      apply finite_cuspOrbit_of_bounded_stageOrbits S hequiv y (p ^ r)
      intro j
      have h := Nat.le_add_left j n
      have hcard := Nat.card_le_card_of_surjective (transitionOrbitMap S hequiv y h)
        (transitionOrbitMap_surjective S hequiv y h)
      rw [hstage j] at hcard
      exact hcard.trans (z.val j).property.2
    have hyn : y.val n ∈ D := (z.val n).property.1
    rw [hunique y t hyfin htfin] at hyn
    obtain ⟨g, hg⟩ := hyn
    apply ha
    have he : g • a = g • t.val n := hg.trans (ht n g).symm
    exact (MulAction.injective g) he
  intro n
  apply Finsupp.ext
  intro a
  by_cases h : a = t.val n
  · subst a
    rw [Finsupp.single_eq_same]
    have hs := hw.1 n
    rw [Finset.sum_eq_single (t.val n) (fun j _ hj => hzero n j hj)
      (fun hn => (hn (Finset.mem_univ _)).elim)] at hs
    exact hs
  · rw [hzero n a h, Finsupp.single_eq_of_ne h]

/-- The rigidity assertion in Lemma 5.2. If only one lift has finite orbit,
the compatible invariant coefficients of augmentation one are its point masses.
The proof uses finite-level orbit divisibility modulo every prime power. -/
theorem eq_single_of_unique_finite_cuspOrbit
    (hP : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) P)
    (hcont : ∀ n (t : S.X n), Continuous (fun g : P => g • t))
    (hequiv : ∀ i j (hij : i ≤ j) (g : P) (t : S.X j), S.map hij (g • t) = g • S.map hij t)
    (w : ∀ n, S.X n →₀ ℤ_[p]) (hw : IsInvariantCuspCoefficientFamily (P := P) S w) :
    let : MulAction P S.inverseLimit := cuspInverseLimitAction S hequiv
    (∀ x y : S.inverseLimit, (MulAction.orbit P x).Finite → (MulAction.orbit P y).Finite →
      x = y) →
      ∃ t : S.inverseLimit, (∀ n (g : P), g • t.val n = t.val n) ∧
        ∀ n, w n = Finsupp.single (t.val n) 1 :=
  eq_single_of_unique_finite_cuspOrbit_of_primePower_orbits S
    (fun n t => card_orbit_eq_prime_pow hP t (hcont n t)) hequiv w hw

end AnabelianGeometry.CuspidalInertia
