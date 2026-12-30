/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Arithmetic
public import Nyll.NeukirchUchida.ArithmeticPlaces.AbsoluteEmbedding
public import Nyll.NeukirchUchida.Horizontal.ArithmeticRestriction
public import Nyll.NeukirchUchida.Pointed

/-!
# Arithmetic projection of a finitely generated field

The automorphisms fixing all algebraic constants form the kernel of a
continuous surjection to the absolute Galois group of a number field. Once
these kernels correspond, the number field theorem is enough for alignment.
-/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField ArithmeticPlaces

variable {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (K : Type*) {A : Type*} [Field K] [CharZero K] [Field A] [Algebra K A] (i : Ω →+* A)

/-- The algebraic constants of the base, viewed inside the chosen closure
of the rationals. -/
def constantField : IntermediateField ℚ Ω :=
  fixedField (constantsAction K i).range

variable [IsGalois K A] [Algebra.EssFiniteType ℚ K]

instance : NumberField (constantField K i) :=
  { to_finiteDimensional := finiteDimensional_fixedField_of_isOpen _
      (constantsAction_open K i) }

/-- Project to the Galois group of the constant number field. -/
def constantProjection : Gal(A/K) →ₜ* Gal(Ω / constantField K i) := by
  let f : Gal(A/K) →* Gal(Ω / constantField K i) :=
    { toFun := fun g ↦ AlgEquiv.ofCommutes (e := (constantsAction K i g).toRingEquiv)
        (fun x ↦ (mem_fixedField_iff _ _).mp x.property _ ⟨g, rfl⟩)
      map_one' := AlgEquiv.ext fun x ↦ DFunLike.congr_fun (map_one (constantsAction K i)) x
      map_mul' := fun g h ↦ AlgEquiv.ext fun x ↦
        DFunLike.congr_fun (map_mul (constantsAction K i) g h) x }
  refine ⟨f, ?_⟩
  have : IsAlgClosure (constantField K i) Ω := ⟨IsAlgClosure.isAlgClosed ℚ, inferInstance⟩
  apply (absoluteEmbedding_isOpenEmbedding (constantField K i) (RingEquiv.refl Ω)).isInducing
    |>.continuous_iff.mpr
  exact constantsAction_continuous K i

/-- Restriction onto the arithmetic quotient is surjective. -/
theorem constantProjection_surjective : Function.Surjective (constantProjection K i) := by
  let f := constantsAction K i
  have hc : IsClosed (f.range : Set Gal(Ω/ℚ)) :=
    (isCompact_range (constantsAction_continuous K i)).isClosed
  have he : (constantField K i).fixingSubgroup = f.range :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨f.range, hc⟩
  intro σ
  have hσ : σ.restrictScalars ℚ ∈ f.range :=
    he.le ((constantField K i).fixingSubgroupEquiv.symm σ).property
  obtain ⟨g, hg⟩ := hσ
  exact ⟨g, AlgEquiv.ext fun x ↦ DFunLike.congr_fun hg x⟩

/-- The geometric kernel consists of the automorphisms fixing every
algebraic constant. -/
theorem constantProjection_eq_one (g : Gal(A/K)) :
    constantProjection K i g = 1 ↔ ∀ x, g (i x) = i x := by
  rw [AlgEquiv.ext_iff]
  exact forall_congr' fun x ↦ by
    rw [← constantsAction_apply, i.injective.eq_iff]
    rfl

variable {K} {L B : Type*} [Field L] [CharZero L] [Field B] [Algebra L B]
    [IsGalois L B] [Algebra.EssFiniteType ℚ L] (j : Ω →+* B) (φ : Gal(A/K) ≃ₜ* Gal(B/L))

/-- Conditional on the pointed number field result just for the constant
fields, kernel recognition aligns the two copies of the algebraic closure. -/
theorem aligned_of_geometric_kernel
    (h : Pointed (constantField K i) (constantField L j) Ω Ω)
    (hker : ∀ g, (∀ x, g (i x) = i x) ↔ ∀ x, φ g (j x) = j x) :
    ∃ s : Ω ≃+* Ω, Aligned φ i (j.comp s.toRingHom) := by
  let p := constantProjection K i
  let q := constantProjection L j
  have hp := constantProjection_surjective K i
  have hq := constantProjection_surjective L j
  have hk (g) : p g = 1 ↔ q (φ g) = 1 := by
    rw [constantProjection_eq_one, constantProjection_eq_one]
    exact hker g
  obtain ⟨e, ⟨_, he⟩, _⟩ :=
    (existsUnique_projectionRealization_iff p q hp hq φ hk).mp (h _)
  refine ⟨e.symm, fun g x ↦ ⟨constantsAction K i g x, (constantsAction_apply _ _ _ _).symm, ?_⟩⟩
  change φ g (j (e.symm x)) = j (e.symm (constantsAction K i g x))
  rw [← constantsAction_apply]
  exact congrArg j (show q (φ g) (e.symm x) = e.symm (p g x) by
    rw [he, e.apply_symm_apply])

end Nyll.NeukirchUchida.Horizontal
