/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.FixedField
public import Mathlib.FieldTheory.Galois.Infinite

/-! # Finite Galois quotients matched by a continuous isomorphism -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.GaloisLevel

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {E : FiniteGaloisIntermediateField K A}
    {F : FiniteGaloisIntermediateField L B}

/-- Two finite Galois levels correspond if their fixing groups correspond. -/
def Matches (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (E : FiniteGaloisIntermediateField K A)
    (F : FiniteGaloisIntermediateField L B) : Prop :=
  E.fixingSubgroup.map φ.toMulEquiv.toMonoidHom = F.fixingSubgroup

/-- Membership test for the matched kernels. -/
theorem Matches.mem (h : Matches φ E F) (g : Gal(A/K)) :
    g ∈ E.fixingSubgroup ↔ φ g ∈ F.fixingSubgroup := by
  rw [← show E.fixingSubgroup.map φ.toMulEquiv.toMonoidHom = F.fixingSubgroup from h,
    Subgroup.mem_map_equiv]
  exact (iff_of_eq (congrArg (· ∈ E.fixingSubgroup) (φ.symm_apply_apply g).symm))

/-- Matching is symmetric under inversion. -/
theorem Matches.symm (h : Matches φ E F) : Matches φ.symm F E := by
  unfold Matches
  ext g
  rw [Subgroup.mem_map_equiv]
  exact (h.mem g).symm

variable [IsGalois K A] [IsGalois L B]

/-- Every finite Galois level has a match. The image of its fixing group
is open and normal. -/
theorem exists_match (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (E : FiniteGaloisIntermediateField K A) :
    ∃ F : FiniteGaloisIntermediateField L B, Matches φ E F := by
  let H := E.fixingSubgroup.map φ.toMulEquiv.toMonoidHom
  have ho : IsOpen (H : Set Gal(B/L)) := isOpen_map φ _
    ((InfiniteGalois.isOpen_iff_finite _).mpr E.finiteDimensional)
  have hc : IsClosed (H : Set Gal(B/L)) := OpenSubgroup.isClosed ⟨H, ho⟩
  have hk : (fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hc⟩
  have hf := finiteDimensional_fixedField_of_isOpen H ho
  have hg : IsGalois L (fixedField H) := by
    rw [← InfiniteGalois.normal_iff_isGalois, hk]
    exact ((InfiniteGalois.normal_iff_isGalois _).mpr E.isGalois).map _ φ.surjective
  exact ⟨⟨fixedField H⟩, hk.symm⟩

private theorem quotient_equiv {G H J : Type*} [Group G] [Group H] [Group J]
    (r : G →* H) (s : G →* J) (hr : Function.Surjective r) (hs : Function.Surjective s)
    (hk : r.ker = s.ker) : ∃ f : H ≃* J, ∀ g : G, f (r g) = s g := by
  let f := r.liftOfSurjective hr ⟨s, hk.le⟩
  have hf (g : G) : f (r g) = s g :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro h hh
    obtain ⟨g, rfl⟩ := hr h
    rw [hf] at hh
    exact MonoidHom.mem_ker.mp (hk.ge (MonoidHom.mem_ker.mpr hh))
  have ho : Function.Surjective f := by
    intro j
    obtain ⟨g, rfl⟩ := hs j
    exact ⟨r g, hf g⟩
  exact ⟨MulEquiv.ofBijective f ⟨hi, ho⟩, hf⟩

/-- Restrict a continuous isomorphism to matched finite Galois quotients.
The restriction formula determines the quotient isomorphism uniquely. -/
theorem Matches.exists_equiv (h : Matches φ E F) :
    ∃ f : Gal(E/K) ≃* Gal(F/L), ∀ g : Gal(A/K),
      f (AlgEquiv.restrictNormalHom E.toIntermediateField g) =
        AlgEquiv.restrictNormalHom F.toIntermediateField (φ g) := by
  refine quotient_equiv (AlgEquiv.restrictNormalHom E.toIntermediateField)
    ((AlgEquiv.restrictNormalHom F.toIntermediateField).comp φ.toMulEquiv.toMonoidHom)
    (AlgEquiv.restrictNormalHom_surjective A)
    ((AlgEquiv.restrictNormalHom_surjective B).comp φ.surjective) ?_
  rw [E.toIntermediateField.restrictNormalHom_ker]
  ext g
  rw [h.mem, ← F.toIntermediateField.restrictNormalHom_ker]
  rfl

/-- The induced isomorphism on finite quotients. -/
noncomputable def Matches.equiv (h : Matches φ E F) : Gal(E/K) ≃* Gal(F/L) :=
  h.exists_equiv.choose

/-- Restricting before or after applying the isomorphism gives the same action. -/
theorem Matches.equiv_restrict (h : Matches φ E F) (g : Gal(A/K)) :
    h.equiv (AlgEquiv.restrictNormalHom E.toIntermediateField g) =
      AlgEquiv.restrictNormalHom F.toIntermediateField (φ g) :=
  h.exists_equiv.choose_spec g

end Nyll.NeukirchUchida.GaloisLevel
