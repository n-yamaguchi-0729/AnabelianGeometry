/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.PureResidue
public import Nyll.NeukirchUchida.Positive.Rank.InertiaRigid
public import Nyll.NeukirchUchida.Positive.Criterion
public import Nyll.NeukirchUchida.Horizontal.DecompositionInertia

/-! # Topological residue group transport over imperfect ground fields -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open scoped Horizontal

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {U : ValuationSubring A} {W : ValuationSubring B}
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

private theorem inertia_in_iff (s : U.decompositionSubgroup K) :
    s.val ∈ U.inertiaSubgroupIn K ↔ s ∈ U.inertiaSubgroup K := by
  rw [U.mem_inertiaSubgroupIn_iff K]
  refine ⟨?_, fun h ↦ ⟨s, h, rfl⟩⟩
  rintro ⟨t, ht, he⟩
  exact (show t = s from Subtype.ext he) ▸ ht

local notation "G" F:max E:max V:max =>
  Gal(ResidueField V / ResidueField (ValuationSubring.comap V (algebraMap F E)))

private theorem perfect_residue_transport [IsGalois K A] [IsGalois L B]
    (hD : Horizontal.MatchesDecomposition φ U W)
    (hI : ∀ g : Gal(A/K), g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L) :
    ∃ ψ : (G K A U) ≃ₜ* (G L B W), ∀ (s : U.decompositionSubgroup K)
      (t : W.decompositionSubgroup L), t.val = φ s.val →
      ψ (Horizontal.residueAction K U s) = Horizontal.residueAction L W t := by
  have h : (U.inertiaSubgroup K).map hD.equiv.toMulEquiv.toMonoidHom =
      W.inertiaSubgroup L := by
    apply le_antisymm
    · rintro _ ⟨s, hs, rfl⟩
      exact (inertia_in_iff (hD.equiv s)).mp ((hI _).mp ((inertia_in_iff s).mpr hs))
    intro t ht
    obtain ⟨s, rfl⟩ := hD.equiv.surjective t
    exact ⟨s, (inertia_in_iff s).mp ((hI _).mpr ((inertia_in_iff _).mpr ht)), rfl⟩
  refine ⟨Horizontal.residueTransport K U L W hD.equiv h, fun s t ht ↦ ?_⟩
  rw [Horizontal.residueTransport_apply, show hD.equiv s = t from Subtype.ext ht.symm]

section Restriction

variable {D : Type*} [Field D] [Algebra D A]

private theorem action_of_restriction (f : (G D A U) ≃ₜ* (G K A U))
    (hf : ∀ g z, f g z = g z) (s : U.decompositionSubgroup D) (t : U.decompositionSubgroup K)
    (he : ∀ x, s.val x = t.val x) :
    f (Horizontal.residueAction D U s) = Horizontal.residueAction K U t := by
  apply AlgEquiv.ext
  intro z
  obtain ⟨x, rfl⟩ := residue_surjective z
  rw [hf, Horizontal.residueAction_apply, Horizontal.residueAction_apply]
  exact congrArg (residue U) (Subtype.ext (he _))

end Restriction

variable [IsAlgClosure K A] [IsAlgClosure L B]
    (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p]

local notation "P" => perfectClosure K A
local notation "Q" => perfectClosure L B

include p in
/-- The topological isomorphism on residue Galois groups induced
by transport of decomposition and inertia. Both groups are taken
over the original fields, before adjoining inseparable elements. -/
theorem residue_groups
    (hD : ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L)
    (hI : ∀ g : Gal(A/K), g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L) :
    ∃ ψ : (G K A U) ≃ₜ* (G L B W), ∀ (s : U.decompositionSubgroup K)
      (t : W.decompositionSubgroup L), t.val = φ s.val →
      ψ (Horizontal.residueAction K U s) = Horizontal.residueAction L W t := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have := closure_perfection K A
  have := closure_perfection L B
  obtain ⟨_, e, he⟩ := residue_perfection_galois K U p
  obtain ⟨_, f, hf⟩ := residue_perfection_galois L W p
  have hD' : Horizontal.MatchesDecomposition (onPerfections φ) U W :=
    fun g ↦ (hD (g.restrictScalars K)).symm
  have hI' (g : Gal(A/P)) :
      g ∈ U.inertiaSubgroupIn P ↔ onPerfections φ g ∈ W.inertiaSubgroupIn Q := by
    have h := hI (g.restrictScalars K)
    rw [mem_inertia_iff_difference, mem_inertia_iff_difference] at h ⊢
    exact h
  obtain ⟨r, hr⟩ := perfect_residue_transport hD' hI'
  refine ⟨e.symm.trans (r.trans f), fun s t ht ↦ ?_⟩
  let s' : U.decompositionSubgroup P := ⟨(perfectionGalois K A).symm s.val, s.property⟩
  let t' : W.decompositionSubgroup Q := ⟨(perfectionGalois L B).symm t.val, t.property⟩
  have hst : t'.val = onPerfections φ s'.val := by
    apply AlgEquiv.ext
    intro z
    exact DFunLike.congr_fun ht z
  change f (r (e.symm _)) = _
  rw [← action_of_restriction e he s' s (fun _ ↦ rfl), e.symm_apply_apply, hr s' t' hst]
  exact action_of_restriction f hf t' t (fun _ ↦ rfl)

/-- Surjectivity of specialization for absolute groups, including
the case of imperfect ground and residue fields. -/
theorem absolute_residue_surjective (K A : Type*) [Field K] [Field A] [Algebra K A]
    [IsAlgClosure K A] (U : ValuationSubring A) (p : ℕ) [Fact p.Prime] [CharP K p] :
    Function.Surjective (Horizontal.residueAction K U) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  obtain ⟨_, e, he⟩ := residue_perfection_galois K U p
  intro g
  obtain ⟨h, rfl⟩ := e.surjective g
  obtain ⟨s, rfl⟩ := Horizontal.residueAction_surjective (perfectClosure K A) U h
  let t : U.decompositionSubgroup K := ⟨s.val.restrictScalars K, s.property⟩
  exact ⟨t, (action_of_restriction e he s t (fun _ ↦ rfl)).symm⟩

end Nyll.NeukirchUchida.Positive
