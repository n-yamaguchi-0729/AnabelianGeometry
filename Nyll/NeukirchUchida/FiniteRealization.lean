/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.MatchedAction
public import Nyll.NeukirchUchida.Gluing
public import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! # Independent finite Galois realizations and restriction to subextensions -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.GaloisLevel

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {E : FiniteGaloisIntermediateField K A}
    {F : FiniteGaloisIntermediateField L B}

variable [IsGalois K A] [IsGalois L B]

/-- The finite reconstruction problem on a specified finite quotient. -/
def RealizedAt (m : Matches φ E F) : Prop :=
  ∃ f : F ≃+* E, ∀ (g : Gal(E/K)) (x : F), f (m.equiv g x) = g (f x)

/-- A lift on the closures realizes every matched pair. -/
theorem realizedAt_of_realization (e : B ≃+* A)
    (he : ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x))) (m : Matches φ E F) :
    RealizedAt m :=
  ⟨m.restrict e he, m.restrict_apply e he⟩

/-- Restriction kernels of finite Galois extensions are cofinal among all
open subgroups, including non-normal ones. -/
theorem exists_level_le (H : OpenSubgroup Gal(A/K)) :
    ∃ E : FiniteGaloisIntermediateField K A, E.fixingSubgroup ≤ H.toSubgroup := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one H.isOpen H.one_mem
  let J := N.toOpenSubgroup
  have hk : (fixedField J.toSubgroup).fixingSubgroup = J.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨J.toSubgroup, J.isClosed⟩
  have := finiteDimensional_fixedField_of_isOpen J.toSubgroup J.isOpen
  have : IsGalois K (fixedField J.toSubgroup) := by
    rw [← InfiniteGalois.normal_iff_isGalois, hk]
    exact inferInstanceAs N.toOpenSubgroup.toSubgroup.Normal
  exact ⟨⟨fixedField J.toSubgroup⟩, hk.le.trans (show J.toSubgroup ≤ H.toSubgroup from hN)⟩

/-- A single finite Galois realization. The target level is part of the
data, and no relation to maps on any other levels is required. -/
structure Witness (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (E : FiniteGaloisIntermediateField K A) where
  /-- Matching target. -/
  target : FiniteGaloisIntermediateField L B
  /-- Agreement of fixing groups. -/
  matched : Matches φ E target
  /-- Isomorphism upstairs. -/
  iso : target ≃+* E
  /-- Equivariance for the quotient action. -/
  equivariant : ∀ (g : Gal(E/K)) (x : target), iso (matched.equiv g x) = g (iso x)

namespace Witness

variable (w : Witness φ E)

/-- The equivariance formula in terms of ambient automorphisms. -/
theorem apply (g : Gal(A/K)) (x y : w.target) (hxy : φ g (x : B) = y) :
    g (w.iso x) = (w.iso y : A) := by
  have hy : w.matched.equiv (AlgEquiv.restrictNormalHom E.toIntermediateField g) x = y :=
    Subtype.ext ((w.matched.equiv_apply g x).trans hxy)
  rw [← hy, w.equivariant]
  exact (AlgEquiv.restrictNormal_commutes g E.toIntermediateField (w.iso x)).symm

/-- A witness also identifies all intermediate fields in this finite
extension, including those which are not Galois over the base. -/
theorem mem_iff (H : OpenSubgroup Gal(A/K)) (x : w.target) :
    (x : B) ∈ imageFixedField φ H ↔ (w.iso x : A) ∈ fixedField H.toSubgroup := by
  rw [imageFixedField, mem_fixedField_iff, mem_fixedField_iff]
  constructor
  · exact fun h g hg ↦ w.apply g x x (h (φ g) ⟨g, hg, rfl⟩)
  rintro h _ ⟨g, hg, rfl⟩
  let y := w.matched.equiv (AlgEquiv.restrictNormalHom E.toIntermediateField g) x
  have hy : (y : B) = φ g x := w.matched.equiv_apply g x
  have hxy : y = x := w.iso.injective (Subtype.ext
    ((w.apply g x y hy.symm).symm.trans (h g hg)))
  exact hy.symm.trans (congrArg Subtype.val hxy)

variable {H : OpenSubgroup Gal(A/K)}

/-- Inclusion of a target subextension inside the chosen Galois level. -/
theorem contains (w : Witness φ E) (h : E.fixingSubgroup ≤ H.toSubgroup) :
    imageFixedField φ H ≤ w.target.toIntermediateField := by
  conv_rhs => rw [← InfiniteGalois.fixedField_fixingSubgroup w.target.toIntermediateField]
  apply fixedField_le
  rw [← show E.fixingSubgroup.map φ.toMulEquiv.toMonoidHom = w.target.fixingSubgroup from w.matched]
  exact Subgroup.map_mono h

/-- The restricted realization at an open subgroup containing the kernel
of the chosen finite quotient. -/
def restrict (w : Witness φ E) (h : E.fixingSubgroup ≤ H.toSubgroup) :
    imageFixedField φ H ≃+* fixedField H.toSubgroup := by
  have ha : fixedField H.toSubgroup ≤ E.toIntermediateField := by
    simpa only [InfiniteGalois.fixedField_fixingSubgroup] using fixedField_le h
  let i := inclusion (w.contains h)
  let j := inclusion ha
  exact
    { toFun := fun x ↦ ⟨w.iso (i x), (w.mem_iff H (i x)).mp x.property⟩
      invFun := fun y ↦ ⟨w.iso.symm (j y), (w.mem_iff H (w.iso.symm (j y))).mpr
        (by rw [w.iso.apply_symm_apply]; exact y.property)⟩
      left_inv := fun x ↦ Subtype.ext
        (congrArg (fun z : w.target ↦ (z : B)) (w.iso.symm_apply_apply (i x)))
      right_inv := fun y ↦ Subtype.ext
        (congrArg (fun z : E ↦ (z : A)) (w.iso.apply_symm_apply (j y)))
      map_mul' := fun x y ↦ Subtype.ext
        (congrArg (fun z : E ↦ (z : A)) (map_mul (w.iso.toRingHom.comp
          i.toRingHom) x y))
      map_add' := fun x y ↦ Subtype.ext
        (congrArg (fun z : E ↦ (z : A)) (map_add (w.iso.toRingHom.comp
          i.toRingHom) x y)) }

/-- All restrictions of a single witness agree on overlaps and on
translates, in one formula. -/
theorem restrict_apply {J : OpenSubgroup Gal(A/K)}
    (h : E.fixingSubgroup ≤ H.toSubgroup) (j : E.fixingSubgroup ≤ J.toSubgroup)
    (g : Gal(A/K)) (x : imageFixedField φ H) (y : imageFixedField φ J) (hxy : φ g x = y) :
    g (w.restrict h x) = (w.restrict j y : A) :=
  w.apply g (inclusion (w.contains h) x) (inclusion (w.contains j) y) hxy

end Witness

end Nyll.NeukirchUchida.GaloisLevel
