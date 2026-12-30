/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.MatchedAction
public import Nyll.GaloisCohomology.Topology.GaloisRestrictionScalars

/-! # Restriction to corresponding open subgroups -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.GaloisLevel

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {D : FiniteGaloisIntermediateField K A} {C : FiniteGaloisIntermediateField L B}

omit [IsGalois K A] in
/-- A larger matched extension on one side is also larger on the other. -/
theorem Matches.mono {E : FiniteGaloisIntermediateField K A}
    {F : FiniteGaloisIntermediateField L B} (m : Matches φ D C) (n : Matches φ E F)
    (h : D ≤ E) : C ≤ F := by
  have hi : E.fixingSubgroup ≤ D.fixingSubgroup :=
    fixingSubgroup_le (show D.toIntermediateField ≤ E.toIntermediateField from h)
  have hj : F.fixingSubgroup ≤ C.fixingSubgroup := by
    rw [← show D.fixingSubgroup.map φ.toMulEquiv.toMonoidHom = C.fixingSubgroup from m,
      ← show E.fixingSubgroup.map φ.toMulEquiv.toMonoidHom = F.fixingSubgroup from n]
    exact Subgroup.map_mono hi
  change C.toIntermediateField ≤ F.toIntermediateField
  simpa only [InfiniteGalois.fixedField_fixingSubgroup] using fixedField_le hj

/-- The Galois groups over matched extensions are continuously isomorphic. -/
def Matches.openEquiv (m : Matches φ D C) : Gal(A/D) ≃ₜ* Gal(B/C) := by
  let p := D.toIntermediateField.fixingSubgroupEquiv.symm
  let q := C.toIntermediateField.fixingSubgroupEquiv.symm
  let u := D.fixingSubgroup.equivMapOfInjective φ.toMulEquiv.toMonoidHom φ.injective
  let e := ((p.trans u).trans (MulEquiv.subgroupCongr m)).trans q.symm
  have hc : Continuous e.toEquiv := by
    have ht := InfiniteGalois.restrictScalarsHom_continuous L C.toIntermediateField B
    have he := ht.isClosedEmbedding (AlgEquiv.restrictScalarsHom_injective L)
    exact he.isEmbedding.continuous_iff.mpr (φ.continuous.comp
      (InfiniteGalois.restrictScalarsHom_continuous K D.toIntermediateField A))
  exact ⟨e, hc, hc.homeoOfEquivCompactToT2.continuous_invFun⟩

/-- On the large field the restriction is the original action. -/
theorem Matches.openEquiv_apply (m : Matches φ D C) (g : Gal(A/D)) (x : B) :
    m.openEquiv g x = φ (g.restrictScalars K) x := rfl

end Nyll.NeukirchUchida.GaloisLevel
