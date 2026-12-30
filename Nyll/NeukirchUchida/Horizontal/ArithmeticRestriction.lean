/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.ArithmeticPlaces.Rational
public import Nyll.NeukirchUchida.Horizontal.Constants
public import Nyll.GaloisCohomology.FieldTheory.FiniteAlgebraicConstants

/-!
# Aligning algebraic constants

Restriction to a copy of the algebraic closure of the rationals has open
image for a finitely generated base field of characteristic zero. The
arithmetic conjugacy criterion therefore applies to these restrictions.
-/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Horizontal

open Filter Topology IntermediateField

variable {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (K : Type*) {A : Type*} [Field K] [CharZero K] [Field A] [Algebra K A] (i : Ω →+* A)

/-- Restriction of the Galois action to the algebraic constants. -/
def constantsAction : Gal(A/K) →* Gal(Ω/ℚ) := by
  have : CharZero A := charZero_of_injective_ringHom i.injective
  let : Algebra Ω A := i.toAlgebra
  exact (AlgEquiv.restrictNormalHom Ω).comp (AlgEquiv.restrictScalarsHom ℚ)

theorem constantsAction_apply (g : Gal(A/K)) (x : Ω) :
    i (constantsAction K i g x) = g (i x) := by
  have : CharZero A := charZero_of_injective_ringHom i.injective
  let : Algebra Ω A := i.toAlgebra
  exact (g.restrictScalars ℚ).restrictNormal_commutes Ω x

variable [IsGalois K A]

/-- The restriction to constants respects the Krull topologies. -/
theorem constantsAction_continuous : Continuous (constantsAction K i) := by
  have hfix (x : Ω) : ∀ᶠ g : Gal(A/K) in 𝓝 1, constantsAction K i g x = x := by
    filter_upwards [(stabilizer_isOpen_of_isIntegral (K := K) (i x)).mem_nhds
      (Subgroup.one_mem _)] with g hg
    exact i.injective ((constantsAction_apply K i g x).trans hg)
  apply continuous_of_tendsto_nhds_one (constantsAction K i)
  intro s hs
  obtain ⟨E, hE, he⟩ := (krullTopology_mem_nhds_one_iff _ _ s).mp hs
  let b := Module.finBasis ℚ E
  rw [Filter.mem_map]
  filter_upwards [eventually_all.mpr fun a ↦ hfix (b a)] with g hg
  apply he
  apply (IntermediateField.mem_fixingSubgroup_iff E _).mpr
  have hlin : (constantsAction K i g).toLinearMap.comp E.val.toLinearMap =
      E.val.toLinearMap := b.ext hg
  exact fun x hx ↦ LinearMap.congr_fun hlin ⟨x, hx⟩

variable [Algebra.EssFiniteType ℚ K]

/-- The image is open because its fixed field embeds in the algebraic
constants of the finitely generated base. -/
theorem constantsAction_open : IsOpen (Set.range (constantsAction K i)) := by
  let f := constantsAction K i
  let E := fixedField f.range
  let a := algebraMap K A
  have hf (x : E) : i x ∈ a.fieldRange := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    rw [← constantsAction_apply, (mem_fixedField_iff _ _).mp x.property (f g) ⟨g, rfl⟩]
  let p := (i.comp (E.val.toRingHom)).codRestrict a.fieldRange hf
  let : Algebra E K := (a.rangeRestrictFieldEquiv.symm.toRingHom.comp p).toAlgebra
  have : FiniteDimensional ℚ E := FieldTheory.finite_algebraic_subextension ℚ E K
  have hc : IsClosed (f.range : Set Gal(Ω/ℚ)) :=
    (isCompact_range (constantsAction_continuous K i)).isClosed
  have he : E.fixingSubgroup = f.range :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨f.range, hc⟩
  change IsOpen (f.range : Set Gal(Ω/ℚ))
  rw [← he]
  exact E.fixingSubgroup_isOpen

variable {K} {L B : Type*} [Field L] [CharZero L] [Field B] [Algebra L B]
    (j : Ω →+* B) (φ : Gal(A/K) ≃ₜ* Gal(B/L))

/-- Agreement on finite normal tests on the constants suffices, after
one change of the chosen embedding of the algebraic closure of the rationals. -/
theorem aligned_of_normal_membership
    (h : ∀ N : OpenNormalSubgroup Gal(Ω/ℚ), ∀ g,
      constantsAction K i g ∈ N ↔ constantsAction L j (φ g) ∈ N) :
    ∃ s : Gal(Ω/ℚ), Aligned φ i (j.comp s.toRingEquiv.toRingHom) := by
  let f := constantsAction K i
  let p := (constantsAction L j).comp φ.toMulEquiv.toMonoidHom
  obtain ⟨N, hn⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (constantsAction_open K i) (show (1 : Gal(Ω/ℚ)) ∈ Set.range f from ⟨1, map_one _⟩)
  obtain ⟨s, hs⟩ := ArithmeticPlaces.conjugate_of_normal_membership f p N hn
    (fun M _ ↦ h M)
  refine ⟨s, fun g x ↦ ⟨f g x, (constantsAction_apply K i g x).symm, ?_⟩⟩
  change φ g (j (s x)) = j (s (f g x))
  rw [← constantsAction_apply]
  exact congrArg j (DFunLike.congr_fun (show p g * s = s * f g by rw [hs, inv_mul_cancel_right]) x)

end Nyll.NeukirchUchida.Horizontal
