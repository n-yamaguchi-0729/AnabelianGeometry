/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.PerfectionGalois
public import Mathlib.FieldTheory.IsSepClosed

/-! # Comparison with the separable-closure model of the absolute Galois group -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

variable (K A : Type*) [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]

/-- Restriction to the separable closure is a topological group isomorphism.
No hypothesis of perfectness on the ground field is necessary. -/
def separableGalois : Gal(A/K) ≃ₜ* Gal(separableClosure K A/K) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  have : CompactSpace Gal(A/K) := (perfectionGalois K A).toHomeomorph.compactSpace
  let S := separableClosure K A
  let r : Gal(A/K) →* Gal(S/K) := AlgEquiv.restrictNormalHom S
  have hr : Function.Injective r := by
    have : IsPurelyInseparable S A := separableClosure.isPurelyInseparable K A
    intro g h he
    ext x
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem S (ringExpChar S) x
    have := expChar_of_injective_algebraMap (algebraMap S A).injective (ringExpChar S)
    apply iterateFrobenius_inj A (ringExpChar S) n
    rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow, ← hy]
    exact (AlgEquiv.restrictNormal_commutes g S y).symm.trans
      ((congrArg (algebraMap S A) (DFunLike.congr_fun he y)).trans
        (AlgEquiv.restrictNormal_commutes h S y))
  let e := MulEquiv.ofBijective r ⟨hr, AlgEquiv.restrictNormalHom_surjective A⟩
  have hc : Continuous e.toEquiv := InfiniteGalois.restrictNormalHom_continuous S
  exact ⟨e, hc, hc.homeoOfEquivCompactToT2.continuous_invFun⟩

/-- On each separable element the comparison is ordinary restriction. -/
theorem separableGalois_apply (g : Gal(A/K)) (x : separableClosure K A) :
    (separableGalois K A g x : A) = g x :=
  AlgEquiv.restrictNormal_commutes g (separableClosure K A) x

end Nyll.NeukirchUchida.Positive
