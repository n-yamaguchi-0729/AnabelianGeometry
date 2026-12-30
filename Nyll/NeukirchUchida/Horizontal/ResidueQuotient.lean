/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Nyll.NeukirchUchida.Horizontal.ResidueAction

/-!
# Topological transport of residue Galois groups

An isomorphism of decomposition groups carrying inertia onto inertia induces
the comparison on the actual residue extension, with its Krull topology.
-/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing IntermediateField Filter Topology

variable (K : Type*) {A : Type*} [Field K] [Field A] [Algebra K A] [IsGalois K A]
    (U : ValuationSubring A)

local notation "V" => U.comap (algebraMap K A)
local notation "D" => U.decompositionSubgroup K
local notation "I" => U.inertiaSubgroup K
local notation "Γ" => Gal(ResidueField U / ResidueField V)

/-- The residue action is continuous for the Krull topology. -/
theorem residueAction_continuous : Continuous (residueAction K U) := by
  have hfix (y : ResidueField U) :
      ∀ᶠ g : D in 𝓝 1, residueAction K U g y = y := by
    obtain ⟨a, rfl⟩ := residue_surjective y
    have hn : (MulAction.stabilizer Gal(A/K) (a : A) : Set Gal(A/K)) ∈ 𝓝 (1 : D).val :=
      (stabilizer_isOpen_of_isIntegral _).mem_nhds (Subgroup.one_mem _)
    have hc : Continuous ((↑) : D → Gal(A/K)) := continuous_subtypeVal
    have he : {g : D | g.val ∈ MulAction.stabilizer Gal(A/K) (a : A)} ∈ 𝓝 1 :=
      hc.continuousAt hn
    filter_upwards [he] with g hg
    exact congrArg (residue U) (Subtype.ext hg)
  apply continuous_of_tendsto_nhds_one (residueAction K U)
  intro s hs
  obtain ⟨E, hE, he⟩ := (krullTopology_mem_nhds_one_iff _ _ s).mp hs
  let b := Module.finBasis (ResidueField V) E
  rw [Filter.mem_map]
  filter_upwards [eventually_all.mpr fun i ↦ hfix (b i)] with g hg
  apply he
  apply (IntermediateField.mem_fixingSubgroup_iff E _).mpr
  have hlin : (residueAction K U g).toLinearMap.comp E.val.toLinearMap =
      E.val.toLinearMap := b.ext hg
  exact fun x hx ↦ LinearMap.congr_fun hlin ⟨x, hx⟩

/-- A decomposition subgroup is compact for an algebraic Galois extension. -/
theorem compact_decomposition : CompactSpace D :=
  isCompact_iff_compactSpace.mp
    (RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup_isClosed
      K U).isCompact

/-- The action identifies the quotient by inertia topologically with
the Galois group over the residue of the original base valuation. -/
def residueQuotient : D ⧸ I ≃ₜ* Γ := by
  have := compact_decomposition K U
  have := normal_residueField K U
  have : T2Space Γ := krullTopology_t2
  let e := (QuotientGroup.quotientMulEquivOfEq (residueAction_ker K U).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (residueAction_surjective K U))
  have hc : Continuous e := (QuotientGroup.isQuotientMap_mk I).continuous_iff.mpr
    (residueAction_continuous K U)
  exact ⟨e, hc, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) hc⟩

theorem residueQuotient_mk (g : D) :
    residueQuotient K U (QuotientGroup.mk g) = residueAction K U g := rfl

variable (L : Type*) {B : Type*} [Field L] [Field B] [Algebra L B] [IsGalois L B]
    (W : ValuationSubring B)
    (δ : U.decompositionSubgroup K ≃ₜ* W.decompositionSubgroup L)

local notation "Δ" => Gal(ResidueField W / ResidueField (W.comap (algebraMap L B)))

/-- Descend an inertia-preserving decomposition group isomorphism to the
residue Galois groups. -/
def residueTransport (hδ : (I).map δ.toMulEquiv.toMonoidHom = W.inertiaSubgroup L) :
    Γ ≃ₜ* Δ := by
  have := compact_decomposition K U
  have := normal_residueField L W
  have : T2Space Δ := krullTopology_t2
  let e := (QuotientGroup.congr I _ δ.toMulEquiv hδ).trans (residueQuotient L W).toMulEquiv
  have hc : Continuous e := (QuotientGroup.isQuotientMap_mk I).continuous_iff.mpr
    ((residueAction_continuous L W).comp δ.continuous)
  exact (residueQuotient K U).symm.trans
    ⟨e, hc, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) hc⟩

theorem residueTransport_apply (hδ : (I).map δ.toMulEquiv.toMonoidHom = W.inertiaSubgroup L)
    (g : D) :
    residueTransport K U L W δ hδ (residueAction K U g) = residueAction L W (δ g) := by
  rw [← residueQuotient_mk]
  exact congrArg (fun x ↦ residueQuotient L W (QuotientGroup.congr I _ δ.toMulEquiv hδ x))
    ((residueQuotient K U).symm_apply_apply (QuotientGroup.mk g))

end Nyll.NeukirchUchida.Horizontal
