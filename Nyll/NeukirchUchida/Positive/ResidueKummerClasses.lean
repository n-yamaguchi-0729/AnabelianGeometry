/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ResidueKummerRelation
public import Nyll.NeukirchUchida.Positive.Rank.ResidueGroups
public import Nyll.NeukirchUchida.Positive.Tame.PrincipalUnit
public import Nyll.NeukirchUchida.KummerMap.BaseEquiv

/-! # The induced Kummer equivalences on residue fields of perfect fields -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing KummerMap Horizontal

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    (p : ℕ) [Fact p.Prime]

include p in
/-- Passing to the residue field preserves perfection in positive characteristic. -/
theorem perfectField_residue [PerfectField K] [CharP K p] (V : ValuationSubring K) :
    PerfectField (ResidueField V) := by
  have : CharP (ResidueField V) p := residue_charP V
  have : PerfectRing (ResidueField V) p := by
    apply PerfectRing.ofSurjective
    intro x
    obtain ⟨a, rfl⟩ := residue_surjective x
    obtain ⟨b, hb⟩ := surjective_frobenius K p a.val
    change b ^ p = a.val at hb
    let y : V := ⟨b, mem_of_pow_mem V (n := p) (hb.symm ▸ a.property)⟩
    refine ⟨residue V y, ?_⟩
    change residue V y ^ p = residue V a
    rw [← map_pow, show y ^ p = a from Subtype.ext hb]
  exact PerfectRing.toPerfectField _ p

variable [Algebra K A] [Algebra L B]
    {U : ValuationSubring A} {W : ValuationSubring B}
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

local notation "V" => U.comap (algebraMap K A)
local notation "T" => W.comap (algebraMap L B)

variable (hD : ∀ g, g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L)

/-- Specialize all coefficients in one step, including their compatibility
under passage to divisors of the exponent. -/
@[expose] noncomputable def residueSystem [IsGalois K A] [IsAlgClosed A] [IsAlgClosed B]
    [CharP A p] [CharP B p]
    {ψ : Gal(ResidueField U/ResidueField V) ≃ₜ* Gal(ResidueField W/ResidueField T)}
    (hψ : ∀ (s : U.decompositionSubgroup K) (t : W.decompositionSubgroup L),
      t.val = φ s.val → ψ (residueAction K U s) = residueAction L W t)
    (c : Coefficients φ) : Coefficients ψ where
  roots := by
    intro n _
    exact residueCoefficients p U W (c.roots n)
  equivariant := by
    intro n _
    exact residueCoefficients_equivariant p hD hψ (c.equivariant n)
  coherent := by
    intro m n _ _ d
    exact (cut_residueCoefficients p U W d (c.roots n)).trans
      (congrArg (residueCoefficients p U W) (c.coherent d))

private theorem reduce_system [IsGalois K A] [IsGalois L B]
    [IsAlgClosure K A] [IsAlgClosure L B] (c : Coefficients φ) {m n : ℕ} [NeZero m] [NeZero n]
    (d : m ∣ n) (x : Classes n L) :
    reduce d ((c.equivariant n).baseEquiv x) = (c.equivariant m).baseEquiv (reduce d x) := by
  have he {χ ψ : rootsOfUnity m B ≃* rootsOfUnity m A}
      (a : Equivariant φ ⊤ χ) (b : Equivariant φ ⊤ ψ) (w : χ = ψ) : a.baseEquiv = b.baseEquiv := by
    subst ψ
    rfl
  rw [(c.equivariant n).reduce_baseEquiv d]
  exact DFunLike.congr_fun (he ((c.equivariant n).cut d) (c.equivariant m) (c.coherent d)) _

variable [IsAlgClosure K A] [IsAlgClosure L B] [CharP K p] [CharP L p]
    [PerfectField K] [PerfectField L]

include p hD in
/-- Over perfect ground fields, transport of decomposition and inertia induces
compatible Kummer equivalences of the residue fields. They take the reductions
of corresponding valuation units to one another. -/
theorem exists_residueKummer_equivalences
    (hI : ∀ g, g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L)
    (c : Coefficients φ) :
    ∃ e : ∀ n : ℕ, [NeZero n] → Classes n (ResidueField T) ≃* Classes n (ResidueField V),
      (∀ {m n : ℕ} [NeZero m] [NeZero n] (d : m ∣ n) x, reduce d (e n x) = e m (reduce d x)) ∧
      ∀ (n : ℕ) [NeZero n] (x : (T)ˣ) (y : (V)ˣ),
        Rel φ ⊤ (c.roots n) (algebraMap L B (x.val : L)) (algebraMap K A (y.val : K)) →
          e n (classOf n (Units.map (residue T).toMonoidHom x)) =
            classOf n (Units.map (residue V).toMonoidHom y) := by
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : CharP B p := charP_of_injective_ringHom (algebraMap L B).injective p
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have : IsGalois K A := IsGalois.mk
  have : IsGalois L B := IsGalois.mk
  have := perfectField_residue p V
  have := perfectField_residue p T
  have := isAlgClosure_residueField K U
  have := isAlgClosure_residueField L W
  have : IsGalois (ResidueField V) (ResidueField U) := IsGalois.mk
  have : IsGalois (ResidueField T) (ResidueField W) := IsGalois.mk
  obtain ⟨ψ, hψ⟩ := residue_groups p hD hI
  let r := residueSystem p hD hψ c
  refine ⟨(fun n _ ↦ (r.equivariant n).baseEquiv), ?_, ?_⟩
  · intro m n _ _ d x
    exact reduce_system r d x
  · intro n _ x y h
    exact ((r.equivariant n).baseEquiv_apply_iff _ _).mpr
      (residue_rel p hD hψ (a := x.val) (b := y.val) h)

end Nyll.NeukirchUchida.Positive
