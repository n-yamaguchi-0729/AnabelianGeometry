/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Nyll.NeukirchUchida.Conjugation

/-!
# Descent of an equivariant isomorphism to fixed fields

The pointwise conjugation equation already determines the restriction to the
base fields for Galois extensions. This applies in particular to arbitrary
algebraic closures in characteristic zero. For open subgroups the same map
identifies corresponding finite extensions, compatibly with inclusions.
-/

@[expose] public section

noncomputable section

universe u v w z

namespace Nyll.NeukirchUchida

open IntermediateField

variable {K : Type u} {L : Type v} {A : Type w} {B : Type z}
  [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
  (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (e : B ≃+* A)
  (h : ∀ g : Gal(A/K), ∀ x : B, φ g x = e.symm (g (e x)))

/-- The restriction of the given topological isomorphism to a subgroup and its image. -/
def restrictSubgroup (H : Subgroup Gal(A/K)) :
    H ≃ₜ* H.map φ.toMulEquiv.toMonoidHom where
  toMulEquiv := φ.toMulEquiv.subgroupMap H
  continuous_toFun := ((map_continuous φ).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((map_continuous φ.symm).comp continuous_subtypeVal).subtype_mk _

/-- An open subgroup maps to an open subgroup. -/
theorem isOpen_map (H : Subgroup Gal(A/K)) (hH : IsOpen (H : Set Gal(A/K))) :
    IsOpen (↑(H.map φ.toMulEquiv.toMonoidHom) : Set Gal(B/L)) :=
  φ.toHomeomorph.isOpenMap _ hH

/-- An open subgroup cuts out a finite extension of the base. -/
theorem finiteDimensional_fixedField_of_isOpen [IsGalois K A] (H : Subgroup Gal(A/K))
    (hH : IsOpen (H : Set Gal(A/K))) : FiniteDimensional K (fixedField H) := by
  apply (InfiniteGalois.isOpen_iff_finite _).mp
  have hclosed : IsClosed (H : Set Gal(A/K)) := OpenSubgroup.isClosed ⟨H, hH⟩
  have heq : (fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hclosed⟩
  rw [heq]
  exact hH

/-- The two fixed fields associated with an open subgroup are finite extensions. -/
theorem finiteDimensional_fixedFields [IsGalois K A] [IsGalois L B]
    (H : Subgroup Gal(A/K)) (hH : IsOpen (H : Set Gal(A/K))) :
    FiniteDimensional K (fixedField H) ∧
      FiniteDimensional L (fixedField (H.map φ.toMulEquiv.toMonoidHom)) :=
  ⟨finiteDimensional_fixedField_of_isOpen H hH,
    finiteDimensional_fixedField_of_isOpen _ (isOpen_map φ H hH)⟩

include h in
/-- Evaluation of the restricted group isomorphism on the whole ambient field. -/
theorem restrictSubgroup_apply (H : Subgroup Gal(A/K)) (g : H) (x : B) :
    (restrictSubgroup φ H g).val x = e.symm (g.val (e x)) :=
  h g.val x

include h in
/-- Membership in the two fixed fields corresponds under the ambient isomorphism. -/
theorem mem_fixedField_map_iff (H : Subgroup Gal(A/K)) (x : B) :
    x ∈ fixedField (H.map φ.toMulEquiv.toMonoidHom) ↔ e x ∈ fixedField H := by
  rw [mem_fixedField_iff, mem_fixedField_iff]
  constructor
  · intro hx g hg
    exact e.symm_apply_eq.mp ((h g x).symm.trans (hx (φ g) ⟨g, hg, rfl⟩))
  · rintro hx _ ⟨g, hg, rfl⟩
    exact (h g x).trans (e.symm_apply_eq.mpr (hx g hg))

/-- Restrict the ambient isomorphism to the fixed fields of corresponding subgroups. -/
def fixedFieldEquiv (H : Subgroup Gal(A/K)) :
    fixedField (H.map φ.toMulEquiv.toMonoidHom) ≃+* fixedField H where
  toFun x := ⟨e x, (mem_fixedField_map_iff φ e h H x).mp x.property⟩
  invFun y := ⟨e.symm y, (mem_fixedField_map_iff φ e h H (e.symm y)).mpr
    (by rw [e.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul e (x : B) (y : B))
  map_add' x y := Subtype.ext (map_add e (x : B) (y : B))

/-- The restricted field isomorphism evaluates to the original one. -/
@[simp]
theorem coe_fixedFieldEquiv_apply (H : Subgroup Gal(A/K))
    (x : fixedField (H.map φ.toMulEquiv.toMonoidHom)) :
    (fixedFieldEquiv φ e h H x : A) = e x := rfl

/-- Shrinking the subgroup gives a compatible isomorphism on the larger fixed field. -/
theorem fixedFieldEquiv_inclusion {H J : Subgroup Gal(A/K)} (hHJ : H ≤ J)
    (x : fixedField (J.map φ.toMulEquiv.toMonoidHom)) :
    fixedFieldEquiv φ e h H (inclusion (fixedField_le (Subgroup.map_mono hHJ)) x) =
      inclusion (fixedField_le hHJ) (fixedFieldEquiv φ e h J x) := rfl

/-- The Galois isomorphism over the fixed fields agrees with the prescribed one
after forgetting the larger base fields. This also holds for nonclosed subgroups. -/
theorem conjugation_fixedFieldEquiv_restrictScalars (H : Subgroup Gal(A/K))
    (g : Gal(A/fixedField H)) :
    (conjugation (fixedFieldEquiv φ e h H) e (fun _ ↦ rfl) g).restrictScalars L =
      φ (g.restrictScalars K) := by
  exact AlgEquiv.ext fun x ↦ (h (g.restrictScalars K) x).symm

include h in
/-- For Galois extensions the conjugation equation forces a unique base field isomorphism. -/
theorem existsUnique_baseEquiv [IsGalois K A] [IsGalois L B] :
    ∃! τ : L ≃+* K, ∀ x : L, e (algebraMap L B x) = algebraMap K A (τ x) := by
  let H : Subgroup Gal(A/K) := ⊤
  have hB : fixedField (H.map φ.toMulEquiv.toMonoidHom) = ⊥ := by
    rw [show H = ⊤ from rfl, Subgroup.map_top_of_surjective _ φ.surjective,
      InfiniteGalois.fixedField_bot]
  let i := (botEquiv L B).symm.trans (equivOfEq hB.symm)
  let j := (equivOfEq (InfiniteGalois.fixedField_bot (k := K) (K := A))).trans (botEquiv K A)
  let τ := (i.toRingEquiv.trans (fixedFieldEquiv φ e h H)).trans j.toRingEquiv
  have hτ (x : L) : e (algebraMap L B x) = algebraMap K A (τ x) := by
    have hx : (i x : B) = algebraMap L B x := by
      exact congrArg Subtype.val (i.commutes x)
    have hy (y : fixedField H) : (y : A) = algebraMap K A (j y) := by
      simpa using congrArg Subtype.val (j.symm.commutes (j y))
    rw [← hx]
    exact hy (fixedFieldEquiv φ e h H (i x))
  refine ⟨τ, hτ, fun σ hσ ↦ RingEquiv.ext fun x ↦ ?_⟩
  exact (algebraMap K A).injective ((hσ x).symm.trans (hτ x))

end Nyll.NeukirchUchida
