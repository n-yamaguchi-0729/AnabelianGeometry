/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.RankCriterion

/-!
# Power classes evaluated in finite extensions of residue fields

A norm can be evaluated in a common overfield containing all the conjugates.
The prescribed target value need only agree with each class modulo its power.
Two such tests detect nonconstant directions of any given finite rank lattice.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Module Filter IsLocalRing KummerMap

variable {R E : Type*} [Field R] [Field E] [Algebra R E]
    (p : ∀ n : ℕ, n ≠ 0 → Classes n R)

/-- A prescribed nonzero residue is compatible with all unit representatives
of the power classes in the overfield. -/
def EvaluatesAt (V : ValuationSubring E) (z : ResidueField V) : Prop :=
  z ≠ 0 ∧ ∀ (n : ℕ) (hn : n ≠ 0) (y : Rˣ) (b : V),
    (b : E) = algebraMap R E y → IsUnit b → p n hn = classOf n y →
      ∃ t : ResidueField V, t ^ n = z / residue V b

variable {p} [CharZero R]

omit [CharZero R] in
theorem EvaluatesAt.eq {V : ValuationSubring E} [NumberField (ResidueField V)]
    {z : ResidueField V} (h : EvaluatesAt p V z) {y : Rˣ}
    (he : ∀ n hn, p n hn = classOf n y) {b : V}
    (hb : (b : E) = algebraMap R E y) (hu : IsUnit b) : z = residue V b := by
  have hv : residue V b ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr hu
  exact (div_eq_one_iff_eq hv).mp (eq_one_of_powers_numberField (div_ne_zero h.1 hv)
    fun n hn ↦ h.2 n hn y b hb hu (he n hn))

local notation "C" => algebraicClosure ℚ R
local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap C R))

/-- One evaluation descends a coherent family from a geometric lift to a true lift. -/
theorem EvaluatesAt.descend {V : ValuationSubring E} [NumberField (ResidueField V)]
    {z : ResidueField V} (h : EvaluatesAt p V z) {y : Rˣ}
    (hq : ∀ m n hm hn (d : m ∣ n), reduce d (p n hn) = p m hm)
    (he : ∀ n hn, ∃ c : Cˣ, p n hn = classOf n (ι c * y))
    {b : V} (hb : (b : E) = algebraMap R E y) (hu : IsUnit b) :
    ∃ y' : Rˣ, ∀ n hn, p n hn = classOf n y' := by
  let j := (algebraMap R E).comp (algebraMap C R)
  let f := j.codRestrict V (algebraic_mem j V)
  let : Algebra C (ResidueField V) := ((residue V).comp f).toAlgebra
  have : FiniteDimensional C (ResidueField V) := FiniteDimensional.right ℚ _ _
  let r (n : ℕ) (c : Cˣ) := ∀ hn, p n hn = classOf n (ι c * y)
  have hw := div_ne_zero h.1 ((residue_ne_zero_iff_isUnit _).mpr hu)
  suffices hrep : ∃ c, ∀ n, n ≠ 0 → r n c by
    obtain ⟨c, hc⟩ := hrep
    exact ⟨ι c * y, fun n hn ↦ hc _ hn hn⟩
  apply descend_powers r _ _ hw
  · intro n hn
    obtain ⟨c, hc⟩ := he n hn
    have hb' : ((f c * b : V) : E) = algebraMap R E (↑(ι c * y) : R) := by
      rw [Units.val_mul, map_mul, ← hb]
      rfl
    obtain ⟨t, ht⟩ := h.2 n hn _ _ hb' ((c.isUnit.map f).mul hu) hc
    refine ⟨c, fun _ ↦ hc, t, ?_⟩
    rw [ht, map_mul, div_mul_eq_div_div_swap]
    rfl
  · intro m n hm hn d c hc _
    rw [← hq _ _ hm hn d, hc hn, reduce_classOf]
  · intro n hn c t hc _
    have ht : classOf n ((ι t) ^ n) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨ι t, rfl⟩
    rw [hc hn, map_mul ι, map_pow, mul_assoc, map_mul (classOf n) ((ι t) ^ n), ht]
    exact (one_mul (classOf n (ι c * y))).symm

section

variable {M : Submodule ℤ (Additive Rˣ)}

private theorem order_at_sample [NumberField C] {V : ValuationSubring E}
    [NumberField (ResidueField V)] {z : ResidueField V} (h : EvaluatesAt p V z)
    (b : M → V) (hb : ∀ a, (b a : E) = algebraMap R E a.val.toMul)
    (hu : ∀ a, IsUnit (b a)) (y : M) (k : ℕ) (hk : residue V (b y) = 2 ^ k) :
    ∃ (f : M →ₗ[ℤ] ℤ) (w d : ℤ), d ≠ 0 ∧ f y = d * k ∧
      ∀ n hn (a : M) (c : Cˣ), p n hn = classOf n (ι c * a.val.toMul) →
        (n : ℤ) ∣ (finrank ℚ C : ℤ) * (w - f a) - d * normOrder (c : C) := by
  let l : M →ₗ[ℤ] ℤ := AddMonoidHom.toIntLinearMap
    { toFun a := normOrder (residue V (b a))
      map_zero' := by
        have h : b 0 = 1 := Subtype.ext ((hb 0).trans (map_one (algebraMap R E)))
        rw [h, map_one, normOrder, map_one, padicValRat.one]
      map_add' u v := by
        have h : b (u + v) = b u * b v := by
          apply Subtype.ext
          change (b (u + v) : E) = (b u : E) * (b v : E)
          rw [hb, hb, hb, ← map_mul]
          rfl
        rw [h, map_mul, normOrder_mul ((residue_ne_zero_iff_isUnit _).mpr (hu u))
          ((residue_ne_zero_iff_isUnit _).mpr (hu v))] }
  refine ⟨l, normOrder z, finrank ℚ (ResidueField V),
    Int.natCast_ne_zero.mpr finrank_pos.ne', ?_, ?_⟩
  · change normOrder (residue V (b y)) = _
    rw [hk, normOrder_two_pow]
  intro n hn a c he
  let j := (algebraMap R E).comp (algebraMap C R)
  let g := j.codRestrict V (algebraic_mem j V)
  have hb' : ((g c * b a : V) : E) = algebraMap R E (↑(ι c * a.val.toMul) : R) := by
    rw [Units.val_mul, map_mul, ← hb]
    rfl
  have hg := (c.isUnit.map g).mul (hu a)
  have hd := normOrder_congr h.1 ((residue_ne_zero_iff_isUnit _).mpr hg)
    (h.2 n hn _ _ hb' hg he)
  rw [map_mul, normOrder_mul ((residue_ne_zero_iff_isUnit _).mpr (c.isUnit.map g))
    ((residue_ne_zero_iff_isUnit _).mpr (hu a))] at hd
  have hc := normOrder_map ((residue V).comp g) (c : C)
  rw [← hc, ← mul_sub]
  exact dvd_mul_of_dvd_right (by rw [sub_sub, add_comm]; exact hd) _

end

/-- Specializations in the overfield testing every transcendental
parameter on a prescribed sequence of rational values. -/
def Sampled (E : Type*) [Field E] [Algebra R E]
    (p : ∀ n : ℕ, n ≠ 0 → Classes n R) : Prop :=
  ∀ t : R, Transcendental ℚ t → ∀ s : Set R, s.Finite →
    ∀ᶠ k : ℕ in atTop, ∃ V : ValuationSubring E, NumberField (ResidueField V) ∧
      algebraMap R E t - 2 ^ k ∈ V.nonunits ∧ (∀ a ∈ s, algebraMap R E a ∈ V) ∧
      ∃ z, EvaluatesAt p V z

variable [Algebra.EssFiniteType ℚ R] {M : Submodule ℤ (Additive Rˣ)}

omit [Algebra.EssFiniteType ℚ R] in
private theorem sampled_order [NumberField C] (h : Sampled E p)
    (hM : M.FG) (y : M) (hy : Transcendental ℚ (y.val.toMul : R)) :
    ∀ᶠ k : ℕ in atTop, ∃ (f : M →ₗ[ℤ] ℤ) (w d : ℤ), d ≠ 0 ∧ f y = d * k ∧
      ∀ n hn (a : M) (c : Cˣ), p n hn = classOf n (ι c * a.val.toMul) →
        (n : ℤ) ∣ (finrank ℚ C : ℤ) * (w - f a) - d * normOrder (c : C) := by
  obtain ⟨s, hs⟩ := hM
  let f (x : Additive Rˣ) := (x.toMul : R)
  have hset := (s.finite_toSet.image f).union (s.finite_toSet.image fun a ↦ (f a)⁻¹)
  filter_upwards [h _ hy _ hset] with k hk
  obtain ⟨V, _, ht, hv, z, hz⟩ := hk
  have hunit (a : M) : V.valuation (algebraMap R E a.val.toMul) = 1 := by
    exact (V.valuation_comap_isEquiv (algebraMap R E)).eq_one_iff_eq_one.mpr (by
      refine integral_span (V.comap (algebraMap R E)) s ?_ a.val (by rw [hs]; exact a.property)
      intro u hu
      exact ⟨hv _ (.inl ⟨_, hu, rfl⟩), hv _ (.inr ⟨_, hu, rfl⟩)⟩)
  let b (a : M) : V :=
    ⟨algebraMap R E a.val.toMul, (V.valuation_le_one_iff _).mp (hunit a).le⟩
  refine order_at_sample hz b (fun _ ↦ rfl) (fun a ↦ (V.valuation_eq_one_iff (b a)).mpr
    (hunit a)) y k ?_
  rw [← sub_eq_zero, ← map_ofNat (residue V), ← map_pow, ← map_sub, residue_eq_zero_iff,
    ← ValuationSubring.coe_mem_nonunits_iff]
  change V.subtype (b y - 2 ^ k) ∈ V.nonunits
  rw [map_sub, map_pow, map_ofNat]
  exact ht

private theorem detects_sample (h : Sampled E p) (hM : M.FG)
    (y : M) (hy : Transcendental ℚ (y.val.toMul : R)) :
    ∃ (f : M →ₗ[ℤ] ℤ) (w : ℤ), f y ≠ 0 ∧
      ∀ n hn (a : M) (c : Cˣ), p n hn = classOf n (ι c * a.val.toMul) →
        (n : ℤ) ∣ w - f a := by
  have : NumberField C :=
    { to_finiteDimensional := FieldTheory.finite_algebraic_subextension ℚ C R }
  have ht := sampled_order h hM y hy
  obtain ⟨k, f, w, d, hd, hfy, hf⟩ := ht.exists
  obtain ⟨l, hkl, g, v, e, he, hgy, hg⟩ := ((eventually_gt_atTop k).and ht).exists
  let r : ℤ := finrank ℚ C
  refine ⟨r • (e • f - d • g), r * (e * w - d * v), ?_, ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, hfy, hgy]
    rw [show e * (d * (k : ℤ)) - d * (e * (l : ℤ)) = e * d * ((k : ℤ) - l) by ring]
    exact mul_ne_zero (Int.natCast_ne_zero.mpr finrank_pos.ne')
      (mul_ne_zero (mul_ne_zero he hd) (sub_ne_zero.mpr (Int.ofNat_lt.mpr hkl).ne))
  intro n hn a c hc
  have hdvd := dvd_sub (dvd_mul_of_dvd_right (hf n hn a c hc) e)
    (dvd_mul_of_dvd_right (hg n hn a c hc) d)
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, r]
  convert hdvd using 1
  ring

private theorem Sampled.geometric (ht : Sampled E p)
    (hq : ∀ m n hm hn (d : m ∣ n), reduce d (p n hn) = p m hm)
    (hr : FiniteRankReps p) :
    ∃ y : Rˣ, ∀ n hn, ∃ c : Cˣ, p n hn = classOf n (ι c * y) := by
  obtain ⟨M, hM, he⟩ := hr
  have : Module.Finite ℤ M := Module.Finite.iff_fg.mpr hM
  let r (n : ℕ) (a : M) := ∃ c : Cˣ, ∀ hn, p n hn = classOf n (ι c * a.val.toMul)
  suffices ∃ a, ∀ n, n ≠ 0 → r n a by
    obtain ⟨a, ha⟩ := this
    refine ⟨a.val.toMul, fun n hn ↦ ?_⟩
    obtain ⟨c, hc⟩ := ha n hn
    exact ⟨c, hc hn⟩
  refine exists_rep_of_integer_tests r ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨a, c, hc⟩ := he n hn
    exact ⟨a, c, fun _ ↦ hc⟩
  · rintro m n hm hn d a ⟨c, hc⟩
    refine ⟨c, fun _ ↦ ?_⟩
    rw [← hq _ _ hm hn d, hc hn, reduce_classOf]
  · rintro n hn a b ⟨c, hc⟩
    refine ⟨c, fun _ ↦ ?_⟩
    have hb : classOf n (b.val.toMul ^ n) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨b.val.toMul, rfl⟩
    change _ = classOf n (ι c * (a.val.toMul * ((n : ℤ) • b.val).toMul))
    rw [toMul_zsmul, zpow_natCast, ← mul_assoc,
      map_mul (classOf n) _ (b.val.toMul ^ n), hb, hc hn]
    exact (mul_one (classOf n (ι c * a.val.toMul))).symm
  intro b
  by_cases h : IsAlgebraic ℚ (b.val.toMul : R)
  · left
    rintro n hn a ⟨c, hc⟩
    let u : C := ⟨b.val.toMul, mem_algebraicClosure_iff.mpr h⟩
    let v := Units.mk0 u (fun he ↦ b.val.toMul.ne_zero (congrArg Subtype.val he))
    refine ⟨c / v, fun _ ↦ ?_⟩
    change _ = classOf n (ι (c / v) * (a.val.toMul * b.val.toMul))
    rw [map_div, show ι v = b.val.toMul from Units.ext rfl,
      mul_comm a.val.toMul, ← mul_assoc, div_mul_cancel, hc hn]
  right
  obtain ⟨f, w, hf, hd⟩ := detects_sample ht hM b h
  refine ⟨f, w, hf, ?_⟩
  rintro n hn a ⟨c, hc⟩
  exact hd n hn a c (hc hn)

/-- Finite rank and compatible residue evaluations suffice to represent a
coherent system by one element of the base field. -/
theorem Sampled.exists_rep (ht : Sampled E p) (hd : Algebra.trdeg ℚ R ≠ 0)
    (hq : ∀ m n hm hn (d : m ∣ n), reduce d (p n hn) = p m hm)
    (hr : FiniteRankReps p) :
    ∃ y : Rˣ, ∀ n hn, p n hn = classOf n y := by
  obtain ⟨y, hy⟩ := ht.geometric hq hr
  obtain ⟨t, ht'⟩ := (trdeg_ne_zero_iff.mp hd).transcendental
  obtain ⟨_, V, _, _, hv, z, hz⟩ := (ht _ ht' {(y : R), (y : R)⁻¹} (by simp only [Set.finite_insert,
    Set.finite_singleton])).exists
  let b : V := ⟨algebraMap R E y, hv _ (Set.mem_insert _ _)⟩
  have hb : IsUnit b := by
    apply (residue_ne_zero_iff_isUnit _).mp
    refine residue_ne_zero b ((map_ne_zero _).mpr y.ne_zero) ?_
    rw [← map_inv₀]
    exact hv _ (Set.mem_insert_of_mem _ rfl)
  exact hz.descend hq hy rfl hb

end Nyll.NeukirchUchida.Horizontal
