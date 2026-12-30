/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.InertiaCriterion
public import Nyll.NeukirchUchida.Horizontal.FiniteResidue
public import Nyll.NeukirchUchida.Horizontal.Constants
public import Nyll.NeukirchUchida.Horizontal.Powers

/-!
# No proper horizontal refinement with the same decomposition group

A principal unit at a finer place would have all its radicals fixed by the
same open subgroup. At the coarser place its nontrivial residue would then
be infinitely divisible in a finitely generated field.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open IsLocalRing IntermediateField ValuationSubring Horizontal

variable {A : Type*} [Field A] {V U : ValuationSubring A}

private theorem principal_root [CharZero A] [IsAlgClosed A] [CharZero (ResidueField V)]
    (a : V) (ha : residue V a = 1) (n : ℕ) [NeZero n] :
    ∃ b : V, b ^ n = a ∧ residue V b = 1 := by
  let i := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] A).toRingHom
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (a : A) (NeZero.pos n)
  let u : V := ⟨y, mem_of_pow_mem V (n := n) (hy.symm ▸ a.property)⟩
  have hu : u ^ n = a := Subtype.ext hy
  have hr : (residue V u) ^ n = 1 := by rw [← map_pow, hu, ha]
  obtain ⟨ζ, hζ⟩ := (constantRoots (constantReduction i V) n).surjective
    (rootsOfUnity.mkOfPowEq _ hr)
  let j := i.codRestrict V (constant_mem i V)
  have he : residue V (j ζ.val.val) = residue V u :=
    congrArg (fun z : rootsOfUnity n (ResidueField V) ↦ z.val.val) hζ
  refine ⟨u * j ζ.val.inv, ?_, ?_⟩
  · rw [mul_pow, hu, ← map_pow, show ζ.val.inv = (ζ.val.val)⁻¹ from Units.val_inv_eq_inv_val _,
      inv_pow, (mem_rootsOfUnity' _ _).mp ζ.property, inv_one, map_one, mul_one]
  rw [map_mul, ← he, ← map_mul, ← map_mul, ζ.val.val_inv, map_one, map_one]

private theorem refinement_witness (h : V < U) :
    ∃ a : V, residue V a = 1 ∧ ∀ b : U, (b : A) = a → residue U b ≠ 1 := by
  obtain ⟨x, hx, hn⟩ := Set.not_subset.mp h.not_ge
  have hx₀ : x ≠ 0 := fun he ↦ hn (he ▸ V.zero_mem)
  have hi : x⁻¹ ∈ V.nonunits := V.inv_mem_nonunits_iff.mpr (Or.inr hn)
  let t : V := ⟨x⁻¹, nonunits_subset hi⟩
  have ht : residue V t = 0 := (residue_eq_zero_iff _).mpr (coe_mem_nonunits_iff.mp hi)
  refine ⟨1 + t, by rw [map_add, map_one, ht, add_zero], ?_⟩
  intro b hb he
  have h' : ((b - 1 : U) : A) = x⁻¹ := by
    change (b : A) - 1 = x⁻¹
    rw [hb, show ((1 + t : V) : A) = 1 + x⁻¹ from rfl, add_sub_cancel_left]
  have hz : residue U (b - 1) = 0 := by rw [map_sub, he, map_one, sub_self]
  exact residue_ne_zero (b - 1) (h'.trans_ne (inv_ne_zero hx₀)) (by rw [h', inv_inv]; exact hx) hz

variable {K : Type*} [Field K] [Algebra K A] [CharZero K] [IsAlgClosure K A]
    [CharZero (ResidueField V)]
    [CharZero (ResidueField (U.comap (algebraMap K A)))]
    [Algebra.EssFiniteType ℚ (ResidueField (U.comap (algebraMap K A)))]

/-- Every horizontal refinement stable under the decomposition group of a
place with finitely generated residue field is the original place. -/
theorem no_refinement (h : V ≤ U) (hd : U.decompositionSubgroup K ≤ V.decompositionSubgroup K) :
    V = U := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  by_contra hn
  obtain ⟨a, ha, ha'⟩ := refinement_witness (lt_of_le_of_ne h hn)
  let f := ValuationSubring.inclusion V U h
  let F := ResidueField (U.comap (algebraMap K A))
  let J := (MulAction.stabilizer Gal(A/K) (a : A)).comap (U.decompositionSubgroup K).subtype
  let C := J.map (residueAction K U)
  have hC : IsOpen (C : Set Gal(ResidueField U/F)) :=
    (residueAction_open K U).isOpenMap _ ((stabilizer_isOpen_of_isIntegral (a : A)).preimage
      continuous_subtypeVal)
  have := normal_residueField K U
  have : IsGalois F (ResidueField U) := IsGalois.mk
  have : FiniteDimensional F (fixedField C) := finiteDimensional_fixedField_of_isOpen C hC
  have : Algebra.EssFiniteType ℚ (fixedField C) := Algebra.EssFiniteType.comp ℚ F _
  have mem (b : V) (hb : ∀ g ∈ J, g.val b = b) : residue U (f b) ∈ fixedField C := by
    rw [mem_fixedField_iff]
    rintro _ ⟨g, hg, rfl⟩
    rw [residueAction_apply]
    exact congrArg (residue U) (Subtype.ext (hb g hg))
  let x : fixedField C := ⟨residue U (f a), mem a (fun _ hg ↦ hg)⟩
  have hu := (residue_ne_zero_iff_isUnit a).mp (ha.trans_ne one_ne_zero)
  have hx : x ≠ 0 := fun he ↦ (residue_ne_zero_iff_isUnit _).mpr (hu.map f)
    (congrArg Subtype.val he)
  apply ha' (f a) rfl
  suffices x = 1 from congrArg Subtype.val this
  apply eq_one_of_powers hx
  intro n hn'
  have : NeZero n := ⟨hn'⟩
  obtain ⟨b, hb, hb'⟩ := principal_root a ha n
  have hfix (g : U.decompositionSubgroup K) (hg : g ∈ J) : g.val b = b := by
    let t : V.decompositionSubgroup K := ⟨g.val, hd g.property⟩
    have hv := (V.valuation_eq_one_iff b).mp
      ((residue_ne_zero_iff_isUnit b).mp (hb'.trans_ne one_ne_zero))
    apply fixed_radical_of_residue K V (n := n) hv t
    · rw [← map_pow, show (b : A) ^ n = a from congrArg Subtype.val hb]
      exact hg
    intro c hc
    rw [show c = b from Subtype.ext hc, ← residueAction_apply, hb', map_one]
  refine ⟨⟨_, mem b hfix⟩, Subtype.ext ?_⟩
  change (residue U (f b)) ^ n = residue U (f a)
  rw [← map_pow, ← map_pow, hb]

end Nyll.NeukirchUchida.Rigid
