/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.Divisorial
public import Nyll.NeukirchUchida.Positive.Rank.CoarsePair
public import Nyll.NeukirchUchida.Positive.ConstantExtension
public import Nyll.NeukirchUchida.Positive.Tame.Decomposition

/-! # Primary inertia in open subgroups after extending constants -/

public section

universe u

open IntermediateField Nyll.NeukirchUchida.Cyclotomic

namespace Nyll.NeukirchUchida.Positive

variable {K : Type u} {A : Type*} [Field K] [Field A] [Algebra K A]
    {U : ValuationSubring A} {ℓ : ℕ}

/-- Inertia is contained in the geometric group for every valuation.
The residue field need not be finite. -/
theorem inertia_le_geometric (k : Type*) [Field k] [Finite k]
    [Algebra k K] [Algebra k A] [IsScalarTower k K A] (U : ValuationSubring A) :
    U.inertiaSubgroupIn K ≤ (constantExtension k K A).fixingSubgroup := by
  have := trivial_on_finite k U
  intro g hg
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro a ha
  change a ∈ adjoin K (algebraicClosure k A : Set A) at ha
  induction ha using adjoin_induction with
  | mem x hx =>
    have hm : IsAlgebraic k x := mem_algebraicClosure_iff.mp hx
    have hu : x ∈ U := by
      by_contra hn
      exact Valuation.transcendental_of_ne_one k x
        (fun he ↦ hn (he.symm ▸ U.zero_mem))
        (fun he : U.valuation x = 1 ↦ hn ((U.valuation_le_one_iff _).mp he.le)) hm
    by_contra he
    have hv := mem_inertia_iff_difference.mp hg x hu
    exact Valuation.transcendental_of_ne_one k _ (sub_ne_zero.mpr he) hv.ne
      ((mem_algebraicClosure_iff.mp
        ((map_mem_algebraicClosure_iff (g.restrictScalars k).toAlgHom).mpr hx)).sub hm)
  | algebraMap c => exact g.commutes c
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]

variable [IsAlgClosure K A]

/-- Being a pro-ℓ element is unchanged by restriction of scalars along
an arbitrary algebraic intermediate field, including a geometric field. -/
theorem isPElement_restrictScalars_iff (D : IntermediateField K A) (g : Gal(A/D)) :
    IsPElement ℓ (g.restrictScalars K) ↔ IsPElement ℓ g := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosure D A :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) D⟩
  have := closure_perfection D A
  have : CompactSpace Gal(A/D) := (perfectionGalois D A).toHomeomorph.compactSpace
  let r : Gal(A/D) →* Gal(A/K) := AlgEquiv.restrictScalarsHom K
  have hc : Continuous r := InfiniteGalois.restrictScalarsHom_continuous K D A
  have he := hc.isClosedEmbedding (AlgEquiv.restrictScalarsHom_injective K)
  change IsPElement ℓ (r g) ↔ _
  constructor
  · intro h J
    obtain ⟨O, ho, hO⟩ := he.isInducing.isOpen_iff.mp J.isOpen
    have h1 : (1 : Gal(A/K)) ∈ O := by
      rw [← map_one r]
      exact (Set.ext_iff.mp hO 1).mpr J.one_mem
    obtain ⟨F, hF, hs⟩ := (krullTopology_mem_nhds_one_iff K A O).mp (ho.mem_nhds h1)
    obtain ⟨n, hn⟩ := h ⟨F.fixingSubgroup, F.fixingSubgroup_isOpen⟩
    refine ⟨n, (Set.ext_iff.mp hO _).mp ?_⟩
    rw [Set.mem_preimage, map_pow]
    exact hs hn
  intro h J
  obtain ⟨n, hn⟩ := h (J.comap r hc)
  exact ⟨n, by rw [← map_pow]; exact hn⟩

variable {k : Type*} [Field k] [Finite k] [Algebra k K] [Algebra k A]
    [IsScalarTower k K A] [Algebra.EssFiniteType k K]

/-- After any algebraic extension of constants, every open subgroup
still contains nonidentity pro-ℓ inertia at each prolonged divisor. -/
theorem IsDivisorial.primary_over_constants {p : ℕ} [Fact p.Prime] [CharP K p]
    [hℓ : Fact ℓ.Prime] (hne : ℓ ≠ p)
    (hu : IsDivisorial k (U.comap (algebraMap K A)))
    {D : IntermediateField K A} (hD : D ≤ constantExtension k K A)
    (J : OpenSubgroup Gal(A/D)) :
    ∃ g ∈ J, IsPElement ℓ g ∧ g.restrictScalars K ≠ 1 ∧
      g.restrictScalars K ∈ U.inertiaSubgroupIn K := by
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have := neZero_cast A ((Nat.coprime_primes (Fact.out : p.Prime) hℓ.out).mpr hne.symm)
  obtain ⟨d, hd⟩ := hu.dimension
  obtain ⟨S, hs, x, hx⟩ := hu.refinement hd
  obtain ⟨s, hi, hp, hn⟩ := coarsening_witness k hs hne hu.coatom.1 hx hd
  have hI : s.val ∈ U.inertiaSubgroupIn K := (U.mem_inertiaSubgroupIn_iff K).mpr ⟨s, hi, rfl⟩
  have hfix := (IntermediateField.mem_fixingSubgroup_iff _ _).mp
    (inertia_le_geometric k U hI)
  let γ : Gal(A/D) := AlgEquiv.ofCommutes s.val.toRingEquiv fun a ↦ hfix a (hD a.property)
  have hγ : γ.restrictScalars K = s.val := rfl
  have hγp : IsPElement ℓ γ := (isPElement_restrictScalars_iff D γ).mp (hγ.symm ▸ hp)
  obtain ⟨n, h⟩ := hγp J
  refine ⟨_, h, hγp.pow _, ?_⟩
  have he : (γ ^ (ℓ ^ n)).restrictScalars K = s.val ^ (ℓ ^ n) :=
    (map_pow (AlgEquiv.restrictScalarsHom K) γ _).trans (congrArg (· ^ (ℓ ^ n)) hγ)
  have hf (r : ℕ) : Fixes s.val (ℓ ^ r) :=
    fun z hz ↦ hfix z (root_mem_constantExtension (pow_pos hℓ.out.pos r) hz)
  rw [he]
  exact ⟨primary_power_ne_one hp hn hf n, (U.inertiaSubgroupIn K).pow_mem hI _⟩

end Nyll.NeukirchUchida.Positive
