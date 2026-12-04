/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.NumberTheory.RamificationInertia.Ramification

/-!
# Normalization and ramification under a compatible pair of ring equivalences

These lemmas transport both the local base ring and the extension field. They will identify
a scheme boundary-stalk normalization with the original place normalization without imposing
a matching-prime hypothesis.
-/

@[expose] public section

noncomputable section

namespace SchemeTheory

variable {R R' S S' : Type*} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
  [Algebra R S] [Algebra R' S']

/-- Simultaneously transporting the base and the ambient ring transports their
literal integral closures by the original ambient ring equivalence. -/
def integralClosureEquivOfCompatible (eR : R ≃+* R') (eS : S ≃+* S')
    (h : (algebraMap R' S').comp eR.toRingHom = eS.toRingHom.comp (algebraMap R S)) :
    integralClosure R S ≃+* integralClosure R' S' := by
  have hs : (algebraMap R S).comp eR.symm.toRingHom =
      eS.symm.toRingHom.comp (algebraMap R' S') := by
    ext a
    apply eS.injective
    have ha := DFunLike.congr_fun h (eR.symm a)
    change eS ((algebraMap R S) (eR.symm a)) =
      eS (eS.symm ((algebraMap R' S') a))
    rw [eS.apply_symm_apply]
    change (algebraMap R' S') (eR (eR.symm a)) =
      eS ((algebraMap R S) (eR.symm a)) at ha
    rw [eR.apply_symm_apply] at ha
    exact ha.symm
  exact
    { toFun := fun x => ⟨eS x,
        (show IsIntegral R (x : S) from x.property).map_of_comp_eq
          eR.toRingHom eS.toRingHom h⟩
      invFun := fun x => ⟨eS.symm x,
        (show IsIntegral R' (x : S') from x.property).map_of_comp_eq
          eR.symm.toRingHom eS.symm.toRingHom hs⟩
      left_inv := fun x => Subtype.ext (eS.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (eS.apply_symm_apply x)
      map_mul' := fun x y => Subtype.ext (eS.map_mul x y)
      map_add' := fun x y => Subtype.ext (eS.map_add x y) }

/-- The integral-closure comparison acts by the specified ambient equivalence. -/
theorem integralClosureEquivOfCompatible_coe (eR : R ≃+* R') (eS : S ≃+* S')
    (h : (algebraMap R' S').comp eR.toRingHom = eS.toRingHom.comp (algebraMap R S))
    (x : integralClosure R S) :
    (integralClosureEquivOfCompatible eR eS h x : S') = eS (x : S) := rfl

/-- Ideal ramification indices are invariant under a compatible change of both
base and extension ring; the upper prime is transported by the actual equivalence. -/
theorem ramificationIdx'_map_eq_of_compatible (eR : R ≃+* R') (eS : S ≃+* S')
    (h : (algebraMap R' S').comp eR.toRingHom = eS.toRingHom.comp (algebraMap R S))
    (p : Ideal R) (q : Ideal S) :
    (p.map eR).ramificationIdx' (q.map eS) = p.ramificationIdx' q := by
  let : Algebra R S' := ((algebraMap R' S').comp eR.toRingHom).toAlgebra
  let e : S ≃ₐ[R] S' := AlgEquiv.ofRingEquiv (f := eS) (fun a =>
    (DFunLike.congr_fun h a).symm)
  have hmap : Ideal.map (algebraMap R S') p =
      Ideal.map (algebraMap R' S') (p.map eR) :=
    (Ideal.map_map eR.toRingHom (algebraMap R' S')).symm
  have ht := Ideal.ramificationIdx'_map_eq p q e
  change p.ramificationIdx' (q.map eS) = p.ramificationIdx' q at ht
  simpa only [Ideal.ramificationIdx', hmap] using ht

/-- Tame indices on all original maximal ideals remain tame after a compatible
change of base and ambient rings. No prime matching data is required. -/
theorem coprime_normalization_ramification_of_compatible
    (eR : R ≃+* R') (eS : S ≃+* S')
    (h : (algebraMap R' S').comp eR.toRingHom = eS.toRingHom.comp (algebraMap R S))
    [IsLocalRing R] [IsLocalRing R'] (p : ℕ)
    (htame : ∀ (q : Ideal (integralClosure R S)) [q.IsMaximal],
      p.Coprime ((IsLocalRing.maximalIdeal R).ramificationIdx' q))
    (q' : Ideal (integralClosure R' S')) [q'.IsMaximal] :
    p.Coprime ((IsLocalRing.maximalIdeal R').ramificationIdx' q') := by
  let e := integralClosureEquivOfCompatible eR eS h
  let q : Ideal (integralClosure R S) := q'.map e.symm
  have : q.IsMaximal := Ideal.map_isMaximal_of_equiv e.symm
  have hcompat : (algebraMap R' (integralClosure R' S')).comp eR.toRingHom =
      e.toRingHom.comp (algebraMap R (integralClosure R S)) := by
    ext a
    exact DFunLike.congr_fun h a
  have hidx := ramificationIdx'_map_eq_of_compatible eR e hcompat
    (IsLocalRing.maximalIdeal R) q
  have hmax : (IsLocalRing.maximalIdeal R).map eR = IsLocalRing.maximalIdeal R' :=
    IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv eR)
  have hq : q.map e = q' := by
    change (q'.map e.symm.toRingHom).map e.toRingHom = q'
    rw [Ideal.map_map, RingEquiv.toRingHom_comp_symm_toRingHom, Ideal.map_id]
  rw [hmax, hq] at hidx
  rw [hidx]
  exact htame q

end SchemeTheory
