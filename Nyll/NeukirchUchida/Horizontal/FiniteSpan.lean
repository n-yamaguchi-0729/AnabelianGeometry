/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Constants
public import Nyll.NeukirchUchida.Horizontal.NormDescent
public import Nyll.NeukirchUchida.Horizontal.PowerBound
public import Nyll.NeukirchUchida.Horizontal.Places
public import Nyll.NeukirchUchida.KummerMap.Divisibility

/-!
# Recovering power classes without a height bound

One finite-dimensional rational space of separate representatives determines
the geometric part of the system. One good specialization determines the
arithmetic part by descent along a finite extension of number fields.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing KummerMap

variable {D K : Type*} [Field D] [Field K] [CharZero K]

local notation "C" => algebraicClosure ℚ K
local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap C K))

/-- A finite rational span of representatives gives a single representative
up to the multiplicative group of the algebraic constants. -/
theorem exists_rep_mod_constants [Algebra.EssFiniteType ℚ K]
    {p : ∀ n : ℕ, n ≠ 0 → Classes n K}
    (hp : ∀ m n hm hn (d : m ∣ n), reduce d (p n hn) = p m hm)
    {s : Set Kˣ} (hs : (Submodule.span ℚ (Units.val '' s)).FG)
    (he : ∀ n hn, ∃ y ∈ s, p n hn = classOf n y) :
    ∃ y : Kˣ, ∀ n hn, ∃ c : Cˣ, p n hn = classOf n (ι c * y) := by
  obtain ⟨a, ha⟩ := quotient_power_bound _ hs
  let m := a + 1
  have hm : m ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨y, hy, hmy⟩ := he m hm
  refine ⟨y, fun n hn ↦ ?_⟩
  have hmn := mul_ne_zero hm hn
  obtain ⟨x, hx, hex⟩ := he _ hmn
  have heq : classOf m x = classOf m y := by
    rw [← hmy, ← hp _ _ hm hmn (dvd_mul_right m n), hex, reduce_classOf]
  obtain ⟨z, hz⟩ := QuotientGroup.eq_iff_div_mem.mp heq
  have hz' : z ^ m * y = x := eq_div_iff_mul_eq'.mp (show z ^ m = x / y from hz)
  have hzalg : IsAlgebraic ℚ (z : K) := by
    by_contra ht
    exact Nat.not_succ_le_self a (ha x y z m (Submodule.subset_span ⟨_, hx, rfl⟩)
      (Submodule.subset_span ⟨_, hy, rfl⟩) y.ne_zero
      (by rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, hz']) ht)
  let c : C := ⟨z, mem_algebraicClosure_iff.mpr hzalg⟩
  let u := Units.mk0 c (fun h ↦ z.ne_zero (congrArg Subtype.val h))
  refine ⟨u ^ m, ?_⟩
  rw [← hp _ _ hn hmn (dvd_mul_left n m), hex, reduce_classOf, map_pow,
    show ι u = z from Units.ext rfl, hz']

/-- One pair of good places suffices to descend a coherent system whose
geometric part is represented by a fixed element. -/
theorem PlacePair.Compatible.descend {q : ∀ n : ℕ, n ≠ 0 → Dˣ →* Classes n K}
    {P : PlacePair D K} (h : P.Compatible q) (x : Dˣ) (y : Kˣ)
    (hq : ∀ m n hm hn (d : m ∣ n), reduce d (q n hn x) = q m hm x)
    (he : ∀ n hn, ∃ c : Cˣ, q n hn x = classOf n (ι c * y))
    (ha : (x : D) ∈ P.V) (ha' : (x : D)⁻¹ ∈ P.V)
    (hb : (y : K) ∈ P.W) (hb' : (y : K)⁻¹ ∈ P.W) :
    ∃ y' : Kˣ, ∀ n hn, q n hn x = classOf n y' := by
  let a : P.V := ⟨x, ha⟩
  let b : P.W := ⟨y, hb⟩
  have hu := residue_ne_zero (V := P.V) a x.ne_zero ha'
  have hv := residue_ne_zero (V := P.W) b y.ne_zero hb'
  let f := (algebraMap C K).codRestrict P.W (algebraic_mem (algebraMap C K) P.W)
  let : Algebra C (ResidueField P.W) := ((residue P.W).comp f).toAlgebra
  have : FiniteDimensional C (ResidueField P.W) := FiniteDimensional.right ℚ _ _
  let r (n : ℕ) (c : Cˣ) := ∀ hn, q n hn x = classOf n (ι c * y)
  have hw := div_ne_zero ((map_ne_zero P.r).mpr hu) hv
  suffices hrep : ∃ c, ∀ n, n ≠ 0 → r n c by
    obtain ⟨c, hc⟩ := hrep
    exact ⟨ι c * y, fun n hn ↦ hc _ hn hn⟩
  apply descend_powers r _ _ hw
  · intro n hn
    obtain ⟨c, hc⟩ := he n hn
    have hv' := (c.isUnit.map f).mul ((residue_ne_zero_iff_isUnit _).mp hv)
    obtain ⟨z, hz⟩ := h x _ a _ rfl rfl ((residue_ne_zero_iff_isUnit _).mp hu) hv' n hn hc
    refine ⟨c, fun _ ↦ hc, z, ?_⟩
    rw [hz, map_mul, div_mul_eq_div_div_swap]
    rfl
  · intro m n hm hn d c hc _
    rw [← hq _ _ hm hn d, hc hn, reduce_classOf]
  · intro n hn c t hc _
    have ht : classOf n ((ι t) ^ n) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨ι t, rfl⟩
    rw [hc hn, map_mul ι, map_pow, mul_assoc, map_mul (classOf n) ((ι t) ^ n), ht]
    exact (one_mul (classOf n (ι c * y))).symm

end Nyll.NeukirchUchida.Horizontal
