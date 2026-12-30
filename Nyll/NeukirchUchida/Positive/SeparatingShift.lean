/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.SeparablyGenerated
public import Mathlib.RingTheory.Unramified.Field

/-! # Moving a separating transcendence basis by characteristic powers -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- A square-zero thickening cannot distinguish characteristic powers. -/
private theorem pow_eq_mod_square_zero {B : Type*} [CommRing B]
    {R : Type*} [Field R] [Algebra R K] [Algebra R B]
    (I : Ideal B) (hI : I ^ 2 = ⊥) (f g : K →ₐ[R] B)
    (he : (Ideal.Quotient.mkₐ R I).comp f = (Ideal.Quotient.mkₐ R I).comp g) (x : K) :
    f (x ^ p) = g (x ^ p) := by
  nontriviality B
  have : CharP B p := charP_of_injective_ringHom f.toRingHom.injective p
  have hx : f x - g x ∈ I := by
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (DFunLike.congr_fun he x)
  have hx' : (f x - g x) ^ 2 = 0 := show (f x - g x) ^ 2 ∈ (⊥ : Ideal B) from
    hI ▸ Ideal.pow_mem_pow hx 2
  rw [map_pow, map_pow, ← sub_eq_zero, ← sub_pow_char]
  exact pow_eq_zero_of_le hp.out.two_le hx'

variable [Algebra.EssFiniteType k K] {ι : Type*} (v z : ι → K)

include hp in
/-- Separability is preserved when each coordinate is translated by
a characteristic power of an arbitrary element of the field. -/
theorem isSeparable_shift [Algebra.IsSeparable (adjoin k (Set.range v)) K] :
    Algebra.IsSeparable (adjoin k (Set.range fun i ↦ v i + z i ^ p)) K := by
  let R := adjoin k (Set.range v)
  let S := adjoin k (Set.range fun i ↦ v i + z i ^ p)
  have := Algebra.EssFiniteType.of_comp k S K
  apply (Algebra.FormallyUnramified.iff_isSeparable S K).mp
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI f g he
  let _ : Algebra k B := Algebra.compHom B (algebraMap k S)
  have : IsScalarTower k S B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let u := (f.restrictScalars k).comp R.val
  let w := (g.restrictScalars k).comp R.val
  have huw : u = w := by
    apply adjoin_algHom_ext k
    rintro _ ⟨i, rfl⟩
    let t : S := ⟨v i + z i ^ p, subset_adjoin k _ (Set.mem_range_self i)⟩
    have ht : f (v i + z i ^ p) = g (v i + z i ^ p) :=
      (f.commutes t).trans (g.commutes t).symm
    rw [map_add, map_add, pow_eq_mod_square_zero (p := p) I hI f g he, add_left_inj] at ht
    exact ht
  let _ : Algebra R B := u.toRingHom.toAlgebra
  let f' : K →ₐ[R] B := { toRingHom := f.toRingHom, commutes' _ := rfl }
  let g' : K →ₐ[R] B := {
    toRingHom := g.toRingHom
    commutes' x := DFunLike.congr_fun huw.symm x }
  have := Algebra.FormallyUnramified.of_isSeparable R K
  have hfg : f' = g' := Algebra.FormallyUnramified.ext I ⟨2, hI⟩
    fun x ↦ DFunLike.congr_fun he x
  exact AlgHom.ext fun x ↦ DFunLike.congr_fun hfg x

/-- Characteristic-power translates of a finite separating transcendence
basis are again a separating transcendence basis. -/
theorem separating_shift [Finite ι] (hv : IsTranscendenceBasis k v)
    [Algebra.IsSeparable (adjoin k (Set.range v)) K] :
    IsTranscendenceBasis k (fun i ↦ v i + z i ^ p) ∧
      Algebra.IsSeparable (adjoin k (Set.range fun i ↦ v i + z i ^ p)) K := by
  have he := isSeparable_shift (k := k) (p := p) v z
  refine ⟨?_, he⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun i ↦ v i + z i ^ p)) K :=
    isAlgebraic_adjoin_iff_top.mp inferInstance
  apply Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite
  exact hv.lift_cardinalMk_eq_trdeg.le

end Nyll.NeukirchUchida.Positive
