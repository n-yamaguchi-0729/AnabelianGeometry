/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Minimal
public import Nyll.NeukirchUchida.Rigid.OpenConstants
public import Nyll.NeukirchUchida.Rigid.Normalizer
public import Nyll.NeukirchUchida.Rigid.Conjugator
public import Nyll.NeukirchUchida.Horizontal.ResidueQuotient

/-!
# Inertia of a minimal invariant valuation

If a conjugated pro-2 generator survived on the residue field, the
normalizer would fix a nontrivial residue valuation. Pulling back such
a valuation gives a strictly finer invariant valuation.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open IsLocalRing Horizontal Nyll.NeukirchUchida.Cyclotomic

private theorem subgroup_normalizes {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} {g t : H}
    (h : g.val * t.val * g.val⁻¹ ∈ (Subgroup.zpowers t.val).topologicalClosure) :
    g * t * g⁻¹ ∈ (Subgroup.zpowers t).topologicalClosure := by
  apply closure_subtype.mpr
  refine closure_mono ?_ h
  rintro _ ⟨n, rfl⟩
  exact ⟨t ^ n, ⟨n, rfl⟩, rfl⟩

variable {Ω K A : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Field K] [Field A] [Algebra K A] [CharZero K] [IsAlgClosure K A] [FinTrdeg ℚ K]
    {V : ValuationSubring A} [CharZero (ResidueField V)]

/-- Every such normalizing power relation is trivial on the residue
field of a minimal invariant valuation. -/
theorem PowerPair.inertia {D : Subgroup Gal(A/K)} {s t : Gal(A/K)}
    (h : PowerPair s t) (i : Ω →+* A) (hs : s ∈ D) (ht : t ∈ D)
    (hs' : Fixes s 4) (ht' : Fixes t 4)
    (hd : ∀ g ∈ D, g * t * g⁻¹ ∈ (Subgroup.zpowers t).topologicalClosure)
    (hm : Minimal (fun T : ValuationSubring A ↦ D ≤ T.decompositionSubgroup K) V) :
    (⟨t, hm.1 ht⟩ : V.decompositionSubgroup K) ∈ V.inertiaSubgroup K := by
  let W := V.comap (algebraMap K A)
  have : CharZero (ResidueField W) := by
    constructor
    intro a b e
    have he := congrArg (algebraMap (ResidueField W) (ResidueField V)) e
    rwa [map_natCast, map_natCast, Nat.cast_inj] at he
  have : FinTrdeg ℚ (ResidueField W) := finTrdeg_residue W
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := isAlgClosure_residueField K V
  let f : V.decompositionSubgroup K →ₜ* Gal(ResidueField V / ResidueField W) :=
    ⟨residueAction K V, residueAction_continuous K V⟩
  have hf (g : V.decompositionSubgroup K) (hg : Fixes g.val 4) : Fixes (residueAction K V g) 4 := by
    rw [← fixes_constants_iff (constantReduction i V), ← constantsAction_residue K i V]
    exact (fixes_constants_iff i).mpr hg
  let a : V.decompositionSubgroup K := ⟨s, hm.1 hs⟩
  let b : V.decompositionSubgroup K := ⟨t, hm.1 ht⟩
  rw [← residueAction_ker, MonoidHom.mem_ker]
  change f b = 1
  by_contra hn
  obtain ⟨T, hT, he⟩ := (show PowerPair a b from h.subgroup).image f (hf a hs') (hf b ht') hn
  exact hT.1 (residue_eq_top hm T fun g hg hg' ↦ he ⟨g, hg'⟩ (subgroup_normalizes (hd g hg)))

end Nyll.NeukirchUchida.Rigid
