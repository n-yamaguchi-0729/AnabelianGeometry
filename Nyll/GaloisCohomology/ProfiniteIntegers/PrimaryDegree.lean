/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.ProfiniteIntegerPrimeProduct
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Detecting the prime coordinates of profinite degree maps -/

public section

universe u

open Function Multiplicative

namespace ClassFormation

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Z" => Multiplicative ZHat
local notation "P" => Multiplicative (PadicInt ℓ)

/-- The ℓ-adic coordinate of the profinite integers, in multiplicative notation. -/
noncomputable def zHatPrimaryDegree : Z →ₜ* P :=
  ⟨(zHatToPadicInt ⟨ℓ, Fact.out⟩).toAddMonoidHom.toMultiplicative,
    continuous_zHatToPadicInt ⟨ℓ, Fact.out⟩⟩

/-- The ℓ-adic coordinate is surjective. -/
theorem zHatPrimaryDegree_surjective : Surjective (zHatPrimaryDegree ℓ) := by
  let p : Nat.Primes := ⟨ℓ, Fact.out⟩
  intro a
  let b : ProfiniteIntegerPrimeProduct := Pi.single p a.toAdd
  obtain ⟨x, hx⟩ := zHatToProfiniteIntegerPrimeProduct_surjective b
  refine ⟨ofAdd x, ?_⟩
  apply toAdd.injective
  have he := congrFun hx p
  simp only [b, Pi.single_eq_same] at he
  exact he

/-- The prime coordinates jointly detect the identity. -/
theorem zHat_eq_one_of_primaryDegree (x : Z)
    (h : ∀ q : ℕ, ∀ [Fact q.Prime], zHatPrimaryDegree q x = 1) : x = 1 := by
  apply toAdd.injective
  apply zHatToProfiniteIntegerPrimeProduct_injective
  funext q
  have : Fact q.val.Prime := ⟨q.property⟩
  change zHatToPadicInt q x.toAdd = zHatToPadicInt q 0
  rw [map_zero]
  exact h q.val

/-- A continuous ℓ-adic character of the profinite integers is a
scalar multiple of the canonical coordinate projection. -/
theorem zHat_padic_apply_eq_mul (f : Z →* P) (hf : Continuous f) (x : Z) :
    (f x).toAdd = (zHatPrimaryDegree ℓ x).toAdd * (f (ofAdd 1)).toAdd := by
  have he : (fun a : ZHat ↦ (f (ofAdd a)).toAdd) =
      (fun a : ZHat ↦ zHatToPadicInt ⟨ℓ, Fact.out⟩ a * (f (ofAdd 1)).toAdd) := by
    apply denseRange_intCast_zHat.equalizer
      (continuous_toAdd.comp (hf.comp continuous_ofAdd))
      ((continuous_zHatToPadicInt ⟨ℓ, Fact.out⟩).mul continuous_const)
    funext n
    change (f (ofAdd (n : ZHat))).toAdd =
      zHatToPadicInt ⟨ℓ, Fact.out⟩ (n : ZHat) * (f (ofAdd 1)).toAdd
    have hn : ofAdd (n : ZHat) = ofAdd (1 : ZHat) ^ n := by
      apply toAdd.injective
      rw [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, zsmul_eq_mul, mul_one]
    rw [hn, map_zpow, toAdd_zpow, zsmul_eq_mul, map_intCast]
  exact congrFun he x.toAdd

/-- If the second degree has vanishing ℓ-adic coordinate on the
kernel of the first degree, their ℓ-adic kernels agree. -/
theorem zHat_primaryDegree_iff_of_ker_le
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (p q : G →* Z) (hp : Surjective p) (hq : Surjective q) (hcp : Continuous p)
    (hcq : Continuous q) (h : ∀ g, p g = 1 → zHatPrimaryDegree ℓ (q g) = 1) (x : G) :
    zHatPrimaryDegree ℓ (p x) = 1 ↔ zHatPrimaryDegree ℓ (q x) = 1 := by
  let r := (zHatPrimaryDegree ℓ).toMonoidHom.comp q
  let f := p.liftOfSurjective hp ⟨r, fun x hx ↦ h x hx⟩
  have hf (g : G) : f (p g) = r g := p.liftOfRightInverse_comp_apply _ _ _ g
  have hc : Continuous f := (hcp.isClosedMap.isQuotientMap hcp hp).continuous_iff.mpr
    (((zHatPrimaryDegree ℓ).continuous.comp hcq).congr fun g ↦ (hf g).symm)
  have h1 : (f (ofAdd 1)).toAdd ≠ 0 := by
    obtain ⟨g, hg⟩ := ((zHatPrimaryDegree_surjective ℓ).comp hq) (ofAdd 1)
    have he : (f (p g)).toAdd = 1 := congrArg toAdd ((hf g).trans hg)
    rw [zHat_padic_apply_eq_mul ℓ f hc] at he
    exact right_ne_zero_of_mul_eq_one he
  change (zHatPrimaryDegree ℓ (p x)).toAdd = 0 ↔ (r x).toAdd = 0
  rw [← hf x, zHat_padic_apply_eq_mul ℓ f hc, mul_eq_zero, or_iff_left h1]

end ClassFormation
