/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.LocalShape.NumberField
public import Nyll.NeukirchUchida.LocalShape.Compact
public import Nyll.NeukirchUchida.Splitting.Restrict
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Detecting the residue characteristic of a closed decomposition subgroup

A rank-three elementary abelian quotient detects wild inertia at every
sufficiently large finite Galois level. Compactness gives one element
detected by the quotient and lying in all subgroups of index prime to
the residue characteristic.
-/

public section

open NumberField IntermediateField MulAction Ideal
open scoped Pointwise

namespace Nyll.NeukirchUchida.LocalShape

variable {p : ℕ} [Fact p.Prime] {A : Type*} [Field A] [CharZero A] [IsAlgClosure ℚ A]

private theorem exists_level (J : Subgroup Gal(A/ℚ)) (V : OpenSubgroup J) :
    ∃ E : IntermediateField ℚ A, NumberField E ∧ IsGalois ℚ E ∧
      ∀ x : J, x.val ∈ E.fixingSubgroup → x ∈ V := by
  obtain ⟨U, hU, he⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp V.isOpen
  have h1 : (1 : Gal(A/ℚ)) ∈ U := (Set.ext_iff.mp he (1 : J)).mpr V.one_mem
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  let E := fixedField N.toSubgroup
  have hE : E.fixingSubgroup = N.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N.toSubgroup, N.isClosed⟩
  have hf := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois E).mp
    (by rw [hE]; exact ⟨N.isOpen, N.isNormal'⟩)
  refine ⟨E, { to_finiteDimensional := hf.1 }, hf.2, fun x hx ↦ ?_⟩
  rw [hE] at hx
  exact (Set.ext_iff.mp he x).mp (hN hx)

/-- A large quotient of a closed decomposition subgroup detects the residue
prime and stays nontrivial on the intersection of all open subgroups of index
prime to that prime. -/
theorem detected_stabilizer (P : Ideal (𝓞 A)) [P.IsPrime] (hp : P.under ℤ ≠ ⊥)
    (J : Subgroup Gal(A/ℚ)) (hc : IsClosed (J : Set Gal(A/ℚ)))
    (hle : J ≤ stabilizer Gal(A/ℚ) P)
    (f : J →ₜ* (Fin 3 → Multiplicative (ZMod p))) (hf : Function.Surjective f) :
    p = absNorm (P.under ℤ) ∧
      ∃ x : J, f x ≠ 1 ∧ ∀ U : OpenSubgroup J, ¬p ∣ U.toSubgroup.index → x ∈ U := by
  have : CompactSpace J := isCompact_iff_compactSpace.mp hc.isCompact
  apply of_open_subgroups f
  intro V
  let K : OpenSubgroup J :=
    ⟨f.toMonoidHom.ker, (isOpen_discrete ({1} : Set (Fin 3 → Multiplicative (ZMod p)))).preimage
      f.continuous⟩
  obtain ⟨E, _, _, hE⟩ := exists_level J (K ⊓ V)
  let ρ : Gal(A/ℚ) →* Gal(E/ℚ) := AlgEquiv.restrictNormalHom E
  let q := ρ.subgroupMap J
  have hk : q.ker ≤ (K ⊓ V).toSubgroup := by
    intro x hx
    apply hE
    rw [← E.restrictNormalHom_ker]
    exact congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
  have hD : J.map ρ ≤ stabilizer Gal(E/ℚ) (P.under (𝓞 E)) := by
    rw [← Splitting.map_stabilizer]
    exact Subgroup.map_mono hle
  have hp' : (P.under (𝓞 E)).under ℤ ≠ ⊥ := by rwa [under_under]
  obtain ⟨he, x, hx, hU⟩ := of_quotient q (ρ.subgroupMap_surjective J) f.toMonoidHom hf
    (fun _ h ↦ (hk h).1) (large_numberField _ hp' _ hD)
  rw [under_under] at he
  exact ⟨he, x, hx, fun U hu ↦ hU _ (fun _ h ↦ hu (hk h).2)⟩

/-- The group-theoretic test for the rational prime below a large closed subgroup. -/
theorem large_stabilizer (P : Ideal (𝓞 A)) [P.IsPrime] (hp : P.under ℤ ≠ ⊥)
    (J : Subgroup Gal(A/ℚ)) (hc : IsClosed (J : Set Gal(A/ℚ)))
    (hle : J ≤ stabilizer Gal(A/ℚ) P) (hf : Large p J) :
    p = absNorm (P.under ℤ) ∧
      ∃ x : J, x ≠ 1 ∧ ∀ U : OpenSubgroup J, ¬p ∣ U.toSubgroup.index → x ∈ U := by
  obtain ⟨f, hf⟩ := hf
  obtain ⟨he, x, hx, hU⟩ := detected_stabilizer P hp J hc hle f hf
  exact ⟨he, x, fun h ↦ hx (by rw [h, map_one]), hU⟩

end Nyll.NeukirchUchida.LocalShape
