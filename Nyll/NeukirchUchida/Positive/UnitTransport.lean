/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.UnitCriterion
public import Nyll.NeukirchUchida.Positive.Rank.InertiaRigid
public import Nyll.NeukirchUchida.KummerMap.Squares

/-! # Transport of unit classes at every finite level in positive characteristic -/

public section

universe u v

namespace Nyll.NeukirchUchida

namespace KummerMap

/-- Elements of a valued field congruent to a valuation unit modulo powers. -/
@[expose] noncomputable def unitRepresentatives {E : Type*} [Field E]
    (U : ValuationSubring E) (n : ℕ) : Subgroup Eˣ :=
  (unitClasses U n).comap (classOf n)

end KummerMap

namespace Positive

open IntermediateField KummerMap

section

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsGalois K A]
    {n p : ℕ} [NeZero n] [Fact p.Prime] [CharP A p]

include p in
/-- The unit test over the fixed field only uses the intersection of the
original inertia group with the chosen open subgroup. -/
theorem inertia_iff_unitClass_fixedField (H : OpenSubgroup Gal(A/K))
    (U : ValuationSubring A) (x : (fixedField H.toSubgroup)ˣ) {u : A}
    (hu : u ^ n = ((x : fixedField H.toSubgroup) : A)) :
    (∀ g ∈ H, g ∈ U.inertiaSubgroupIn K → g u = u) ↔
      x ∈ unitRepresentatives (U.comap (algebraMap (fixedField H.toSubgroup) A)) n := by
  let E := fixedField H.toSubgroup
  have : IsGalois E A := IsGalois.tower_top_of_isGalois K E A
  have he : E.fixingSubgroup = H.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H.toSubgroup, H.isClosed⟩
  refine Iff.trans ?_ (inertia_iff_unitClass (p := p) U x hu)
  constructor
  · intro h g hg
    have hmem : g.restrictScalars K ∈ H := he.le (E.fixingSubgroupEquiv.symm g).property
    exact h _ hmem (mem_inertia_iff_difference.mpr
      ((mem_inertia_iff_difference (g := g)).mp hg))
  · intro h g hg hi
    let t := E.fixingSubgroupEquiv ⟨g, he.ge hg⟩
    exact h t (mem_inertia_iff_difference.mpr ((mem_inertia_iff_difference (g := g)).mp hi))

end

variable {K A : Type u} {L B : Type v} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {U : ValuationSubring A} {W : ValuationSubring B}
    {n p : ℕ} [NeZero n] [Fact p.Prime] [CharP A p] [CharP B p]
    {χ : rootsOfUnity n B ≃* rootsOfUnity n A}

local notation "V" => U.comap (algebraMap K A)
local notation "T" => W.comap (algebraMap L B)

include p in
/-- Matching inertia identifies unit classes over the two ground fields.
One may take any finite extension of a perfection as the ground field. -/
theorem unitClasses_iff_of_rel
    (hi : ∀ g, g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L)
    {x : Lˣ} {y : Kˣ} (h : Rel φ ⊤ χ (algebraMap L B x) (algebraMap K A y)) :
    classOf n x ∈ unitClasses T n ↔ classOf n y ∈ unitClasses V n := by
  obtain ⟨u, v, hu, hv, hp⟩ := h
  have hu₀ : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n)] at hu
    exact (map_ne_zero _).mpr x.ne_zero hu.symm
  have hv₀ : v ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n)] at hv
    exact (map_ne_zero _).mpr y.ne_zero hv.symm
  rw [← inertia_iff_unitClass (p := p) W x hu, ← inertia_iff_unitClass (p := p) U y hv]
  constructor
  · intro hx g hg
    exact (hp.fixed_iff hu₀ hv₀ (g := g) trivial).mp (hx _ ((hi g).mp hg))
  · intro hy t ht
    obtain ⟨g, rfl⟩ := φ.surjective t
    exact (hp.fixed_iff hu₀ hv₀ (g := g) trivial).mpr (hy _ ((hi g).mpr ht))

include p in
/-- An equivalence characterized by the radical relation takes the entire
subgroup of unit classes onto its counterpart. -/
theorem map_unitClasses_of_rel
    (hi : ∀ g, g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L)
    (e : Classes n L ≃* Classes n K)
    (he : ∀ (x : Lˣ) (y : Kˣ), e (classOf n x) = classOf n y →
      Rel φ ⊤ χ (algebraMap L B x) (algebraMap K A y)) :
    (unitClasses T n).map e.toMonoidHom = unitClasses V n := by
  ext z
  obtain ⟨x, rfl⟩ := e.surjective z
  obtain ⟨a, rfl⟩ := classOf_surjective n x
  obtain ⟨b, hb⟩ := classOf_surjective n (e (classOf n a))
  rw [Subgroup.mem_map_equiv, e.symm_apply_apply, ← hb]
  exact unitClasses_iff_of_rel (p := p) hi (he a b hb.symm)

end Positive

end Nyll.NeukirchUchida
