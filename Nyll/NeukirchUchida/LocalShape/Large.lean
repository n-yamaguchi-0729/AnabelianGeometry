/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.LocalShape.Characters
public import Nyll.NeukirchUchida.LocalShape.UnitWitnesses
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Large quotients of open decomposition subgroups

If an open subgroup at a place above p fixes the p-th roots of unity,
its Kummer characters on two units and a uniformizer give a rank-three
elementary abelian p-quotient. All three characters are detected at finite
order in residue rings of a number field.
-/

public section

open NumberField IntermediateField Ideal MulAction
open scoped Pointwise

namespace Nyll.NeukirchUchida.LocalShape

/-- Realize a relatively open subgroup as the intersection with an ambient
open subgroup lying in a prescribed open overgroup. -/
theorem exists_open_inter {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [ZeroDimensionalSpace G] {J D : Subgroup G}
    (hle : J ≤ D) (ho : IsOpen (J.subgroupOf D : Set D)) (V : OpenSubgroup G)
    (hV : J ≤ V.toSubgroup) :
    ∃ U : OpenSubgroup G, U ≤ V ∧ J ≤ U.toSubgroup ∧ U.toSubgroup ⊓ D ≤ J := by
  obtain ⟨W, hW, he⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp ho
  have h1 : (1 : G) ∈ W := (Set.ext_iff.mp he (1 : D)).mpr (Subgroup.one_mem _)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW h1
  let H : OpenSubgroup G :=
    ⟨J ⊔ N.toSubgroup, Subgroup.isOpen_mono le_sup_right N.isOpen⟩
  have hJ : J ≤ H.toSubgroup := le_sup_left
  refine ⟨H ⊓ V, inf_le_right, fun _ h ↦ ⟨hJ h, hV h⟩, ?_⟩
  rintro g ⟨⟨hg, -⟩, hd⟩
  obtain ⟨t, ht, u, hu, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
  have huD : u ∈ D := by simpa only [inv_mul_cancel_left] using D.mul_mem (D.inv_mem (hle ht)) hd
  exact J.mul_mem ht ((Set.ext_iff.mp he ⟨u, huD⟩).mp (hN hu))

open Nyll.NeukirchUchida.Cyclotomic

variable {A : Type*} [Field A] [CharZero A] [IsAlgClosure ℚ A] {p : ℕ} [Fact p.Prime]
    {J : Subgroup Gal(A/ℚ)}

/-- The test at a chosen finite level, assuming only that its base field
contains the p-th roots of unity. -/
theorem large_at_level (P : Ideal (𝓞 A)) [P.IsPrime] (hp : p = absNorm (P.under ℤ))
    (U : OpenSubgroup Gal(A/ℚ)) (hU : ∀ g ∈ U, Fixes g p)
    (hJU : J ≤ U.toSubgroup) (hUJ : U.toSubgroup ⊓ stabilizer Gal(A/ℚ) P ≤ J) :
    Large p J := by
  have hp' : p.Prime := Fact.out
  have hp₀ : P.under ℤ ≠ ⊥ := fun h ↦ hp'.ne_zero (by rw [hp, h, absNorm_bot])
  let E := fixedField U.toSubgroup
  have : NumberField E := { to_finiteDimensional :=
    finiteDimensional_fixedField_of_isOpen _ U.isOpen }
  let Q := P.under (𝓞 E)
  have hQ : Q ≠ ⊥ := by
    intro h
    apply hp₀
    rw [← Ideal.under_under (B := 𝓞 E)]
    change Q.under ℤ = ⊥
    rw [h, under_bot]
  have hpQ : (p : 𝓞 E) ∈ Q := by
    have he : p = absNorm (Q.under ℤ) := hp.trans (congrArg absNorm (under_under P)).symm
    rw [he]
    exact Int.absNorm_under_mem Q
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A p
  have hmem : ζ ∈ E := (mem_fixedField_iff _ _).mpr fun g hg ↦ hU g hg _ hζ.pow_eq_one
  let z : 𝓞 E := ⟨⟨ζ, hmem⟩, IsIntegral.of_pow hp'.pos (by
    rw [show (⟨ζ, hmem⟩ : E) ^ p = 1 from Subtype.ext hζ.pow_eq_one]
    exact isIntegral_one)⟩
  have hz : z ^ p = 1 := RingOfIntegers.ext (Subtype.ext hζ.pow_eq_one)
  have hz' : z ≠ 1 := fun h ↦ hζ.ne_one hp'.one_lt (congrArg (fun a : 𝓞 E ↦ (a : A)) h)
  obtain ⟨n, u, v, hu, hv, hu', hv'⟩ := two_unit_classes hQ hpQ hz hz'
  obtain ⟨π, hπ, hπ'⟩ := Q.exists_mem_pow_notMem_pow_succ hQ IsPrime.ne_top' 1
  rw [pow_one] at hπ
  have hJ (g : Gal(A/ℚ)) (hg : g ∈ J) : Fixes g p := hU g (hJU hg)
  let _ : TopologicalSpace (rootsOfUnity p A) := ⊥
  have : DiscreteTopology (rootsOfUnity p A) := ⟨rfl⟩
  obtain ⟨f, hf⟩ := exists_action_on_root hp'.pos hJU hJ
    (show u ≠ 0 from fun h ↦ hu (by rw [h]; exact Q.zero_mem))
  obtain ⟨g, hg⟩ := exists_action_on_root hp'.pos hJU hJ
    (show v ≠ 0 from fun h ↦ hv (by rw [h]; exact Q.zero_mem))
  obtain ⟨t, ht⟩ := exists_action_on_root hp'.pos hJU hJ
    (show π ≠ 0 from fun h ↦ hπ' (by rw [h]; exact (Q ^ 2).zero_mem))
  refine large_of_three hζ.card_rootsOfUnity f g t (hf.detect hp₀ hp'.pos hUJ hu') ?_ ?_
  · exact fun i ↦ (hg.mul (hf.pow i)).detect hp₀ hp'.pos hUJ (hv' i)
  · intro i j
    apply ((ht.mul (hg.pow i)).mul (hf.pow j)).detect hp₀ hp'.pos hUJ (n := 2)
    rw [mul_assoc]
    have hn : v ^ i * u ^ j ∉ Q := fun h ↦
      (Ideal.IsPrime.mem_or_mem inferInstance h).elim
        (fun h ↦ hv (Ideal.IsPrime.mem_of_pow_mem inferInstance i h))
        (fun h ↦ hu (Ideal.IsPrime.mem_of_pow_mem inferInstance j h))
    exact uniformizer_not_pow hQ hπ hπ' hn

/-- Every open subgroup of the decomposition group at p which fixes the p-th
roots of unity admits an elementary abelian p-quotient of rank three. -/
theorem large_of_open (P : Ideal (𝓞 A)) [P.IsPrime] (hp : p = absNorm (P.under ℤ))
    (hle : J ≤ stabilizer Gal(A/ℚ) P)
    (ho : IsOpen (J.subgroupOf (stabilizer Gal(A/ℚ) P) : Set (stabilizer Gal(A/ℚ) P)))
    (hJ : ∀ g ∈ J, Fixes g p) : Large p J := by
  obtain ⟨U, hu, hJU, hUJ⟩ := exists_open_inter hle ho (rootStabilizer ℚ A p)
    (fun g hg ↦ mem_rootStabilizer.mpr (hJ g hg))
  exact large_at_level P hp U (fun _ h ↦ mem_rootStabilizer.mp (hu h)) hJU hUJ

end Nyll.NeukirchUchida.LocalShape
