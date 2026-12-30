/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.ResidueExtension

/-!
# Reduction of the decomposition group to the original residue extension

The group acts on the residue field over the restriction of the valuation
to the original base field. The kernel is inertia. For surjectivity lift on
the integral conjugates first and then clear the denominators.
-/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing ValuationSubring
open scoped Pointwise

variable (K : Type*) {A : Type*} [Field K] [Field A] [Algebra K A] (U : ValuationSubring A)

local notation "V" => U.comap (algebraMap K A)
local notation "R" => integralConjugates K U
local notation "r" => reduceConjugates K U
local notation "Q" => RingHom.ker (reduceConjugates K U)

/-- The actual decomposition group acting over the residue of the base valuation. -/
def residueAction : U.decompositionSubgroup K →* Gal(ResidueField U / ResidueField V) where
  toFun g := AlgEquiv.ofCommutes (e := MulSemiringAction.toRingEquiv _ _ g) (by
    intro x
    obtain ⟨a, rfl⟩ := residue_surjective x
    rw [residue_algebraMap]
    change residue U (g • U.comapHom _ a) = _
    exact congrArg (residue U) (Subtype.ext (g.val.commutes (a : K))))
  map_one' := AlgEquiv.ext fun x ↦ one_smul (U.decompositionSubgroup K) x
  map_mul' g h := AlgEquiv.ext fun x ↦ mul_smul g h x

theorem residueAction_apply (g : U.decompositionSubgroup K) (x : U) :
    residueAction K U g (residue U x) = residue U (g • x) := rfl

/-- An element acts trivially exactly when it belongs to inertia. -/
theorem residueAction_ker : (residueAction K U).ker = U.inertiaSubgroup K := by
  ext g
  rw [MonoidHom.mem_ker, inertiaSubgroup, MonoidHom.mem_ker, AlgEquiv.ext_iff, RingEquiv.ext_iff]
  rfl

variable [IsGalois K A]

/-- Preservation of nonzero residues on the integral conjugates detects decomposition. -/
theorem decomposition_of_preserves_reduction (g : Gal(A/K))
    (h : ∀ d : R, r d ≠ 0 → r (g • d) ≠ 0) : g ∈ U.decompositionSubgroup K := by
  have he : U = U.comap g.toRingEquiv.toRingHom := by
    apply eq_of_le_of_comap_eq (K := K)
    · intro x hx
      obtain ⟨b, d, hd, hb⟩ := clear_conjugates K U ⟨x, hx⟩
      obtain ⟨c, hc⟩ := ((residue_ne_zero_iff_isUnit (atPlace K U (g • d))).mp
        (h d hd)).exists_right_inv
      have hc' : g (d : A) * (c : A) = 1 := congrArg Subtype.val hc
      have hb' : (b : A) = (d : A) * x := congrArg Subtype.val hb
      change g x ∈ U
      have hx' := U.mul_mem _ _ (b.property g) c.property
      rwa [hb', map_mul, mul_right_comm, hc', one_mul] at hx'
    ext x
    change algebraMap K A x ∈ U ↔ g (algebraMap K A x) ∈ U
    rw [g.commutes]
  rw [← Subgroup.inv_mem_iff, decompositionSubgroup, MulAction.mem_stabilizer_iff]
  ext x
  exact mem_inv_pointwise_smul_iff.trans (SetLike.ext_iff.mp he x).symm

attribute [local instance] Ideal.Quotient.field

/-- The reduction map is onto, for every Galois extension and in arbitrary rank. -/
theorem residueAction_surjective : Function.Surjective (residueAction K U) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have := RingHom.ker_isPrime r
  let e := residueQuotientAlgEquiv K U
  intro τ
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G := Gal(A/K)) (maximalIdeal V) Q (e.symm.autCongr τ)
  have h (b : R) : r (g.val • b) = τ (r b) := by
    have hh := congrArg e (DFunLike.congr_fun hg (Ideal.Quotient.mk Q b))
    change r (g.val • b) = e (e.symm (τ (r b))) at hh
    rwa [e.apply_symm_apply] at hh
  have hD : g.val ∈ U.decompositionSubgroup K := by
    apply decomposition_of_preserves_reduction
    exact fun d hd ↦ (h d).trans_ne ((map_ne_zero _).mpr hd)
  refine ⟨⟨g.val, hD⟩, AlgEquiv.ext fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact h b

end Nyll.NeukirchUchida.Horizontal
