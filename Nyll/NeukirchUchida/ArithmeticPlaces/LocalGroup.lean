/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.ArithmeticPlaces.AbsoluteEmbedding
public import Nyll.NeukirchUchida.ArithmeticPlaces.LocalAction
public import Nyll.NeukirchUchida.ArithmeticPlaces.PrimeOrbit

/-!
# Local absolute Galois groups and decomposition groups

For a number field and an arbitrary choice of algebraic closures, the
Galois restriction induced by an embedding into the local closure is an
isomorphism onto the stabilizer of a prime above the given finite place.
Conversely the embedding can be chosen to realize any prescribed prime.
-/

public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open NumberField IsDedekindDomain MulAction
open scoped Pointwise

variable {K A : Type*} [Field K] [Field A] [NumberField K] [Algebra K A]
    (v : HeightOneSpectrum (𝓞 K))

local notation "F" => v.adicCompletion K

private lemma adic_nontrivial : ∃ x : F, x ≠ 0 ∧ ‖x‖ ≠ 1 := by
  obtain ⟨x, hx, hn⟩ := (Submodule.ne_bot_iff _).mp v.ne_bot
  refine ⟨FinitePlace.embedding v (x : K), ?_, ((FinitePlace.norm_lt_one_iff_mem K v x).mpr hx).ne⟩
  exact (map_ne_zero _).mpr (show (x : K) ≠ 0 from fun h ↦ hn (RingOfIntegers.ext h))

section Normed

variable {B : Type*} [NormedField B] [NormedAlgebra (v.adicCompletion K) B] [IsUltrametricDist B]
    (j : A →+* B) (hj : ∀ x : K, j (algebraMap K A x) =
      algebraMap (v.adicCompletion K) B (algebraMap K (v.adicCompletion K) x))

include hj in
theorem integralCenter_under : (integralCenter j).under (𝓞 K) = v.asIdeal := by
  ext x
  rw [Ideal.mem_under, mem_integralCenter]
  change ‖j (algebraMap K A (x : K))‖ < 1 ↔ _
  rw [hj, norm_algebraMap']
  exact FinitePlace.norm_lt_one_iff_mem K v x

include hj in
private theorem restriction_at_center [IsAlgClosure K A] [IsGalois F B]
    (r : Gal(B/F) →ₜ* Gal(A/K)) (hr : ∀ σ x, j (r σ x) = σ (j x)) :
    Function.Injective r ∧ r.toMonoidHom.range = stabilizer Gal(A/K) (integralCenter j) := by
  let _ : NontriviallyNormedField F := .ofNormNeOne (adic_nontrivial v)
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : IsAlgClosure ℚ A := isAlgClosure_rat K
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have hp : integralCenter j ≠ ⊥ := by
    intro he
    apply v.ne_bot
    rw [← integralCenter_under v j hj, he, Ideal.under_bot]
  exact ⟨restriction_injective j (v.denseRange_algebraMap K) hj r hr,
    restriction_range j (v.denseRange_algebraMap K) hj r hr hp⟩

end Normed

variable [IsAlgClosure K A]

/-- Every equivariant local embedding induces an injective restriction
with image the stabilizer of a prime above the given place. -/
theorem restriction_of_local_embedding {B : Type*} [Field B] [Algebra F B] [IsAlgClosure F B]
    (j : A →+* B) (hj : ∀ x : K, j (algebraMap K A x) = algebraMap F B (algebraMap K F x))
    (r : Gal(B/F) →ₜ* Gal(A/K)) (hr : ∀ σ x, j (r σ x) = σ (j x)) :
    Function.Injective r ∧ ∃ P : Ideal (𝓞 A), P.IsPrime ∧ P.under (𝓞 K) = v.asIdeal ∧
      r.toMonoidHom.range = stabilizer Gal(A/K) P := by
  let _ : NontriviallyNormedField F := .ofNormNeOne (adic_nontrivial v)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let _ : NormedField B := spectralNorm.normedField F B
  let _ : NormedAlgebra F B := spectralNorm.normedAlgebra F B
  have : IsUltrametricDist B :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (isNonarchimedean_spectralNorm (K := F) (L := B))
  obtain ⟨hi, hrange⟩ := restriction_at_center v j hj r hr
  exact ⟨hi, integralCenter j, inferInstance, integralCenter_under v j hj, hrange⟩

/-- Given a prime in the global closure above a finite place, choose a
local embedding inducing an isomorphism onto its decomposition group. -/
theorem exists_local_embedding (P : Ideal (𝓞 A)) [P.IsPrime]
    (hp : P.under (𝓞 K) = v.asIdeal) (B : Type*) [Field B] [Algebra F B] [IsAlgClosure F B] :
    ∃ (j : A →+* B) (r : Gal(B/F) →ₜ* Gal(A/K)),
      (∀ x : K, j (algebraMap K A x) = algebraMap F B (algebraMap K F x)) ∧
      (∀ σ x, j (r σ x) = σ (j x)) ∧ Function.Injective r ∧
      r.toMonoidHom.range = stabilizer Gal(A/K) P := by
  let _ : NontriviallyNormedField F := .ofNormNeOne (adic_nontrivial v)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let _ : NormedField B := spectralNorm.normedField F B
  let _ : NormedAlgebra F B := spectralNorm.normedAlgebra F B
  have : IsUltrametricDist B :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (isNonarchimedean_spectralNorm (K := F) (L := B))
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed F
  let _ : Algebra K B := Algebra.compHom B (algebraMap K F)
  let f : A →ₐ[K] B := IsAlgClosed.lift
  have hf : (integralCenter f.toRingHom).under (𝓞 K) = v.asIdeal :=
    integralCenter_under v _ f.commutes
  obtain ⟨σ, hσ⟩ := exists_smul_of_under_eq _ P (hf.trans hp.symm)
  let j := f.toRingHom.comp σ.symm.toRingHom
  have hj (x : K) : j (algebraMap K A x) = algebraMap F B (algebraMap K F x) := by
    change f (σ.symm (algebraMap K A x)) = _
    rw [σ.symm.commutes]
    exact f.commutes x
  have he : integralCenter j = P := by
    rw [hσ]
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  obtain ⟨r, hr⟩ := exists_restriction j hj
  exact ⟨j, r, hj, hr, he ▸ restriction_at_center v j hj r hr⟩

/-- A specified decomposition group is topologically isomorphic to the
local absolute Galois group, compatibly with a field embedding. -/
theorem exists_local_equiv (P : Ideal (𝓞 A)) [P.IsPrime]
    (hp : P.under (𝓞 K) = v.asIdeal) (B : Type*) [Field B] [Algebra F B] [IsAlgClosure F B] :
    ∃ (j : A →+* B) (e : Gal(B/F) ≃ₜ* stabilizer Gal(A/K) P),
      (∀ x : K, j (algebraMap K A x) = algebraMap F B (algebraMap K F x)) ∧
      ∀ σ x, j ((e σ).val x) = σ (j x) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨j, r, hj, hr, hi, he⟩ := exists_local_embedding v P hp B
  let e := (MonoidHom.ofInjective (f := r.toMonoidHom) hi).trans (MulEquiv.subgroupCongr he)
  have hc : Continuous e.toEquiv := (map_continuous r).subtype_mk _
  exact ⟨j, ⟨e, hc, hc.homeoOfEquivCompactToT2.continuous_invFun⟩, hj, hr⟩

end Nyll.NeukirchUchida.ArithmeticPlaces
