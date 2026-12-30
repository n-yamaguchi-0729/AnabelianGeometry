/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.ArithmeticPlaces.Rational
public import Mathlib.Topology.Instances.ZMod

/-!
# Quadratic tests on a normal subgroup

A nontrivial element of the arithmetic image is detected on a finite
Galois extension of the rationals. Over this same finite extension we
construct arbitrarily many independent quadratic characters. Commutators
with the detected element distinguish their restrictions to the given
normal subgroup.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField ArithmeticPlaces
open scoped Topology

variable {A : Type*} [Field A] [CharZero A] [IsAlgClosure ℚ A]

private theorem separated_roots (M : OpenNormalSubgroup Gal(A/ℚ)) (y : Gal(A/ℚ)) (hy : y ∉ M)
    (ι : Type*) [Finite ι] :
    ∃ z : ι → A, (∀ i, ∀ g ∈ M, g (z i ^ 2) = z i ^ 2) ∧
      ∀ i, ∃ σ ∈ M, (∀ j, (y * σ * y⁻¹) (z j) = z j) ∧
        ∀ j, σ (z j) = z j ↔ j ≠ i := by
  let Q := Gal(A/ℚ) ⧸ M.toSubgroup
  let π : Gal(A/ℚ) →* Q := QuotientGroup.mk' M.toSubgroup
  let H : ClosedSubgroup Gal(A/ℚ) := ⟨M.toSubgroup, M.isClosed⟩
  let K := fixedField M.toSubgroup
  have : H.toSubgroup.Normal := M.isNormal'
  have : NumberField K := {
    to_finiteDimensional := finiteDimensional_fixedField_of_isOpen M.toSubgroup M.isOpen }
  let e : Q ≃* Gal(K/ℚ) := InfiniteGalois.normalAutEquivQuotient H
  obtain ⟨u, hind⟩ := independent_square_orbits_finite K ι e
  let d : ι × Q → K := fun i ↦ e i.2 (u i.1)
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  choose α hα using fun i ↦
    IsAlgClosed.exists_pow_nat_eq (algebraMap K A (d i)) (by decide : 0 < 2)
  refine ⟨fun i ↦ α (i, 1), ?_, fun i ↦ ?_⟩
  · intro i g hg
    rw [hα]
    exact (mem_fixedField_iff M.toSubgroup _).mp (d (i, 1)).property g hg
  obtain ⟨σ, hσ, hrest⟩ := exists_move_only d α hα hind (i, 1)
  refine ⟨σ.restrictScalars ℚ, ?_, ?_, ?_⟩
  · change σ.restrictScalars ℚ ∈ H.toSubgroup
    rw [← InfiniteGalois.fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
    exact fun z hz ↦ σ.commutes (⟨z, hz⟩ : K)
  · intro j
    have h : (y⁻¹) (α (j, 1) ^ 2) = α (j, π y⁻¹) ^ 2 := by
      rw [hα, hα]
      change (y⁻¹) (algebraMap K A (e 1 (u j))) = algebraMap K A (e (π y⁻¹) (u j))
      rw [map_one]
      exact (AlgEquiv.restrictNormal_commutes y⁻¹ K (u j)).symm
    rw [← ArithmeticPlaces.sign_eq_zero_iff, sign_conj _ _ _ _ h, ArithmeticPlaces.sign_eq_zero_iff]
    apply hrest
    intro he
    exact hy (inv_mem_iff.mp ((QuotientGroup.eq_one_iff y⁻¹).mp (Prod.mk.inj he).2))
  · intro j
    exact ⟨fun h hj ↦ hσ (hj ▸ h), fun hj ↦ hrest _ fun he ↦ hj (Prod.mk.inj he).1⟩

private theorem continuous_sign (z : A) :
    Continuous (fun g : Gal(A/ℚ) ↦ ArithmeticPlaces.sign g z) := by
  rw [continuous_iff_continuousAt]
  intro γ
  let U := (fun g ↦ γ⁻¹ * g) ⁻¹' (MulAction.stabilizer Gal(A/ℚ) z : Set Gal(A/ℚ))
  have ho : IsOpen U :=
    (stabilizer_isOpen_of_isIntegral z).preimage (continuous_const.mul continuous_id)
  have hγ : γ ∈ U := by
    change γ⁻¹ * γ ∈ MulAction.stabilizer Gal(A/ℚ) z
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  apply tendsto_const_nhds.congr'
  filter_upwards [ho.mem_nhds hγ] with g hg
  have he : γ.symm (g z) = z := hg
  unfold ArithmeticPlaces.sign
  rw [γ.symm_apply_eq.mp he]

variable {G : Type*} [Group G] [TopologicalSpace G]
    (f : G →* Gal(A/ℚ)) (N : Subgroup G) [N.Normal]

/-- At one fixed open level, arbitrarily many signs of the arithmetic
action have independent restrictions to the normal subgroup. -/
theorem independent_arithmetic_tests (hf : Continuous f) (ho : IsOpen (Set.range f))
    (hn : ¬ N ≤ f.ker) :
    ∃ U : OpenSubgroup G, ∀ m : ℕ, ∃ z : Fin m → A,
      (∀ i, ∀ g ∈ U, f g (z i ^ 2) = z i ^ 2) ∧
      ∀ i, ∃ g ∈ U, g ∈ N ∧ ∀ j, f g (z j) = z j ↔ j ≠ i := by
  obtain ⟨n, hn, hy⟩ := Set.not_subset.mp hn
  change f n ≠ 1 at hy
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (ho.inter (isOpen_compl_singleton (x := f n))) ⟨⟨1, map_one f⟩, hy.symm⟩
  have hy' : f n ∉ M := fun h ↦ (hM h).2 rfl
  refine ⟨M.toOpenSubgroup.comap f hf, fun m ↦ ?_⟩
  obtain ⟨z, hz, hσ⟩ := separated_roots M (f n) hy' (Fin m)
  refine ⟨z, fun i g hg ↦ hz i (f g) hg, fun i ↦ ?_⟩
  obtain ⟨σ, hs, hfix, hmove⟩ := hσ i
  obtain ⟨g, rfl⟩ := (hM hs).1
  let x := n * g * n⁻¹ * g⁻¹
  have hx : f x ∈ M := by
    simp only [x, map_mul, map_inv]
    exact M.toSubgroup.mul_mem (M.isNormal'.conj_mem _ hs _) (inv_mem hs)
  have hN : x ∈ N := by
    unfold x
    rw [mul_assoc, mul_assoc, ← mul_assoc g]
    exact N.mul_mem hn (Subgroup.Normal.conj_mem _ (N.inv_mem hn) g)
  refine ⟨x, hx, hN, fun j ↦ ?_⟩
  have hcomp : f x (f g (z j)) = z j := by
    rw [← AlgEquiv.mul_apply]
    simpa only [x, map_mul, map_inv, inv_mul_cancel_right] using hfix j
  rw [← hmove]
  exact ⟨fun h ↦ (f x).injective (hcomp.trans h.symm), fun h ↦ by rwa [h] at hcomp⟩

/-- Restrictions to the normal subgroup `N` of continuous quadratic characters
of `U` vanishing on `U ∩ M`. -/
def quadraticRestrictions (N M : Subgroup G) (U : OpenSubgroup G) :
    Set (N.subgroupOf U.toSubgroup → ZMod 2) :=
  {χ | ∃ ψ : U → ZMod 2, Continuous ψ ∧ (∀ g h, ψ (g * h) = ψ g + ψ h) ∧
    (∀ g : U, g.val ∈ M → ψ g = 0) ∧ ∀ g : N.subgroupOf U.toSubgroup, χ g = ψ g}

/-- A nontrivial arithmetic image forces infinitely many distinct restrictions
of continuous quadratic characters factoring through the arithmetic action. -/
theorem infinite_quadraticRestrictions (hf : Continuous f) (ho : IsOpen (Set.range f))
    (hn : ¬ N ≤ f.ker) :
    ∃ U : OpenSubgroup G, (quadraticRestrictions N f.ker U).Infinite := by
  obtain ⟨U, hU⟩ := independent_arithmetic_tests f N hf ho hn
  refine ⟨U, fun h ↦ ?_⟩
  let S := quadraticRestrictions N f.ker U
  have : Finite S := Set.finite_coe_iff.mpr h
  let m := Nat.card S + 1
  obtain ⟨z, hz, hs⟩ := hU m
  let ψ (i : Fin m) (g : U) := ArithmeticPlaces.sign (f g) (z i)
  have hψ (i) : (fun g : N.subgroupOf U.toSubgroup ↦ ψ i g) ∈ S := by
    refine ⟨ψ i, (continuous_sign _).comp (hf.comp continuous_subtypeVal), ?_, ?_, fun _ ↦ rfl⟩
    · intro g h
      change ArithmeticPlaces.sign (f (g.val * h.val)) (z i) = _
      rw [map_mul]
      exact ArithmeticPlaces.sign_mul _ _ _ (hz i g g.property) (hz i h h.property)
    intro g hg
    apply (ArithmeticPlaces.sign_eq_zero_iff (f g) (z i)).mpr
    rw [show f g = 1 from hg, AlgEquiv.one_apply]
  let ϕ : Fin m → S := fun i ↦ ⟨_, hψ i⟩
  have hi : Function.Injective ϕ := by
    intro i j hij
    obtain ⟨g, hg, hN, hm⟩ := hs i
    let x : N.subgroupOf U.toSubgroup := ⟨⟨g, hg⟩, hN⟩
    have he : ArithmeticPlaces.sign (f g) (z i) = ArithmeticPlaces.sign (f g) (z j) :=
      congrFun (congrArg Subtype.val hij) x
    by_contra hn
    have hz' := (ArithmeticPlaces.sign_eq_zero_iff (f g) (z j)).mpr ((hm j).mpr (Ne.symm hn))
    exact (hm i).mp ((ArithmeticPlaces.sign_eq_zero_iff _ _).mp (he.trans hz')) rfl
  have hcard := Nat.card_le_card_of_injective ϕ hi
  rw [Nat.card_fin] at hcard
  exact Nat.not_succ_le_self _ hcard

end Nyll.NeukirchUchida.Horizontal
