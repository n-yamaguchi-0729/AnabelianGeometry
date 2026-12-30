/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.AdditiveMatch

/-! # Passing additive maps to subextensions -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory GaloisLevel IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {D : FiniteGaloisIntermediateField K A} {C : FiniteGaloisIntermediateField L B}
    {E : FiniteGaloisIntermediateField K A} {F : FiniteGaloisIntermediateField L B}
    {m : Matches φ D C} {n : Matches φ E F}

namespace AdditiveAt

variable (u : AdditiveAt n) (m : Matches φ D C) (h : D ≤ E)

/-- The underlying restriction as an additive equivalence. -/
def restrictEquiv (u : AdditiveAt n) (m : Matches φ D C) (h : D ≤ E) : C ≃+ D := by
  let i := inclusion (show C.toIntermediateField ≤ F.toIntermediateField from m.mono n h)
  let j := inclusion (show D.toIntermediateField ≤ E.toIntermediateField from h)
  exact {
    toFun x := ⟨u.iso (i x), (u.mem_iff m (i x)).mp x.property⟩
    invFun y := ⟨u.iso.symm (j y), (u.mem_iff m (u.iso.symm (j y))).mpr
      (by rw [u.iso.apply_symm_apply]; exact y.property)⟩
    left_inv x := Subtype.ext
      (congrArg (fun z : F ↦ (z : B)) (u.iso.symm_apply_apply (i x)))
    right_inv y := Subtype.ext
      (congrArg (fun z : E ↦ (z : A)) (u.iso.apply_symm_apply (j y)))
    map_add' x y := Subtype.ext (congrArg (fun z : E ↦ (z : A)) (map_add u.iso (i x) (i y))) }

/-- Restriction preserves the normalization on the smaller fields. It
suffices to transfer multiplicativity of the values across inclusions. -/
def restrict (u : AdditiveAt n) (m : Matches φ D C) (h : D ≤ E) : AdditiveAt m := by
  let i := inclusion (show C.toIntermediateField ≤ F.toIntermediateField from m.mono n h)
  let j := inclusion (show D.toIntermediateField ≤ E.toIntermediateField from h)
  have hone : u.restrictEquiv m h 1 = 1 := Subtype.ext
    (congrArg (fun z : E ↦ (z : A)) u.one)
  refine ⟨u.restrictEquiv m h, hone, levelValue_of_inclusion j _ hone ?_, ?_⟩
  · intro x y
    change levelValue K E (u.iso (i (x * y))) =
      levelValue K E (u.iso (i x) * u.iso (i y))
    rw [u.value, map_mul, map_mul, map_mul, u.value, u.value]
  intro g x
  obtain ⟨a, rfl⟩ := (AlgEquiv.restrictNormalHom_surjective A) g
  have he : i (m.equiv (AlgEquiv.restrictNormalHom D a) x) =
      n.equiv (AlgEquiv.restrictNormalHom E a) (i x) :=
    Subtype.ext ((m.equiv_apply a x).trans (n.equiv_apply a (i x)).symm)
  apply Subtype.ext
  refine Eq.trans ?_ (a.restrictNormal_commutes D (u.restrictEquiv m h x)).symm
  change (u.iso (i (m.equiv _ x)) : A) = a (u.iso (i x))
  rw [he, u.apply]

end AdditiveAt

end Nyll.NeukirchUchida.Local
