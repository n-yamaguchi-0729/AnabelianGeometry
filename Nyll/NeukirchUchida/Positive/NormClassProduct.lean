/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.PrimeNormPerfection
public import Nyll.NeukirchUchida.Positive.Rank.PureResidue
public import Nyll.NeukirchUchida.Horizontal.ResidueKummer

/-! # Specializing a norm represented by different units in the different coordinates -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing KummerMap
open Horizontal (classNorm classNorm_classOf mem_of_pow_mem)
open scoped Horizontal

variable (R : Type*) {M E A : Type*} [Field R] [Field M] [Field E] [Field A]
    [Algebra R M] [Algebra R E] [Algebra E A] {I : Type*} [Fintype I]
    (σ : I → M →+* E) (hσ : ∀ x : M, algebraMap R E (Algebra.norm R x) = ∏ i, σ i x)
    {n : ℕ} {q : Classes n M} {y : I → Mˣ}

include hσ in
/-- In a common extension the norm class is the product of the conjugates.
The representatives may be chosen independently at each coordinate. -/
theorem classNorm_conjugate_representatives (hy : ∀ i, q = classOf n (y i)) :
    classOf n (∏ i, Units.map (σ i).toMonoidHom (y i)) =
      scalarClasses R E n (classNorm R n q) := by
  obtain ⟨x, rfl⟩ := classOf_surjective n q
  have h : Units.map (algebraMap R E).toMonoidHom (Units.map (Algebra.norm R) x) =
      ∏ i, Units.map (σ i).toMonoidHom x := by
    apply Units.ext
    rw [Units.coe_prod]
    exact hσ x
  rw [classNorm_classOf, scalarClasses_classOf, h, map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  let _ := (σ i).toAlgebra
  exact congrArg (scalarClasses M E n) (hy i).symm

variable (U : ValuationSubring A) [NeZero n]

local notation "V" => U.comap (algebraMap E A)
local notation "P" => perfectClosure (ResidueField V) (ResidueField U)

include hσ in
/-- Specializing the product introduces only an `n`-th power, with a root
defined over the residue of the common extension. -/
theorem residue_norm_conjugates (hy : ∀ i, q = classOf n (y i))
    {r : Rˣ} (hr : classNorm R n q = classOf n r)
    {a : I → U} (ha : ∀ i, (a i : A) = algebraMap E A (σ i (y i)))
    {b : U} (hb : (b : A) = algebraMap E A (algebraMap R E r)) (hu : IsUnit b) :
    ∃ z : ResidueField U, z ∈ P ∧ z ^ n = (∏ i, residue U (a i)) / residue U b := by
  have he := classNorm_conjugate_representatives R σ hσ hy
  rw [hr, scalarClasses_classOf] at he
  obtain ⟨v, hv⟩ := QuotientGroup.eq_iff_div_mem.mp he
  have hv' : (v : E) ^ n = (∏ i, σ i (y i)) / algebraMap R E r := by
    rw [← Units.val_pow_eq_pow_val, show v ^ n = _ from hv, Units.val_div_eq_div_val,
      Units.coe_prod]
    rfl
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  have hc' : (c : A) = (b : A)⁻¹ :=
    (inv_eq_of_mul_eq_one_right (congrArg U.subtype hc)).symm
  have hc'' : residue U c = (residue U b)⁻¹ :=
    (inv_eq_of_mul_eq_one_right (by rw [← map_mul, hc, map_one])).symm
  have hp : algebraMap E A v ^ n = U.subtype ((∏ i, a i) * c) := by
    rw [← map_pow, hv', map_div₀, map_prod, map_mul, map_prod, div_eq_mul_inv]
    change _ = (∏ i, (a i : A)) * (c : A)
    simp_rw [ha, hc', hb]
  have hmem : algebraMap E A v ∈ U := mem_of_pow_mem U (n := n)
    (hp.symm ▸ ((∏ i, a i) * c).property)
  let t : U := ⟨algebraMap E A v, hmem⟩
  have ht : t ^ n = (∏ i, a i) * c := Subtype.ext hp
  refine ⟨residue U t, ?_, ?_⟩
  · exact (P).algebraMap_mem (residue V ⟨v, hmem⟩)
  · rw [← map_pow, ht, map_mul, map_prod, hc'', div_eq_mul_inv]

end Nyll.NeukirchUchida.Positive
