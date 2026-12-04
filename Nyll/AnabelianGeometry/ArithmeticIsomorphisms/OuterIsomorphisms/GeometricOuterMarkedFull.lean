/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.FullOuterSchemeIsomorphism
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.GeometricOuterOfSchemeIso

/-! # Geometric outer classes and marked full inner classes -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory

namespace AnabelianGeometry.ArithmeticIsomorphisms

section Groups

universe u v

variable {P Q : Type u} {Γ : Type v} [Group P] [Group Q] [Group Γ]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace Γ]
  (p : P →ₜ* Γ) (q : Q →ₜ* Γ)

/-- Forget the geometric restriction on the conjugating element while retaining
an arithmetic-marked representative. -/
def OuterEquiv.toMarkedFull : OuterEquiv p.toMonoidHom q.toMonoidHom →
    MarkedFullOuterEquiv p.toMonoidHom q.toMonoidHom :=
  Quotient.lift (fun e => ⟨FullOuterEquiv.mk e.val, e, rfl⟩) (by
    rintro e f ⟨a, _, h⟩
    exact Subtype.ext ((FullOuterEquiv.mk_eq_mk_iff e.val f.val).mpr ⟨a, h⟩))

/-- Over a center-free quotient the marked full class determines the same
geometric outer class. -/
theorem OuterEquiv.toMarkedFull_bijective (hq : Function.Surjective q)
    (hCenter : Subgroup.center Γ = ⊥) : Function.Bijective (toMarkedFull p q) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro e f h
    have hFull : FullOuterEquiv.mk e.val = FullOuterEquiv.mk f.val := congrArg Subtype.val h
    obtain ⟨c, hc⟩ := (FullOuterEquiv.mk_eq_mk_iff e.val f.val).mp hFull
    exact Quotient.sound (geometricInnerRelated_of_conjugate_of_center_eq_bot p q hq hCenter c hc)
  · rintro ⟨a, e, he⟩
    exact ⟨OuterEquiv.mk e, Subtype.ext he⟩

/-- The two quotients of arithmetic-marked isomorphisms over a center-free base agree. -/
def OuterEquiv.markedFullEquiv (hq : Function.Surjective q) (hCenter : Subgroup.center Γ = ⊥) :
    OuterEquiv p.toMonoidHom q.toMonoidHom ≃ MarkedFullOuterEquiv p.toMonoidHom q.toMonoidHom :=
  Equiv.ofBijective (toMarkedFull p q) (toMarkedFull_bijective p q hq hCenter)

end Groups

section Schemes

universe u

variable (k : Type u) [Field k] [CharZero k] {X Y : Scheme.{u}}
  [ConnectedSpace X] [ConnectedSpace Y]
  (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k)) [GeometricallyConnected g]
  {Ω Λ : Type u} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)

/-- Forgetting the geometric restriction gives the usual outer class of pullback
along the very same scheme isomorphism. -/
theorem geometricOuterOfSchemeIso_toMarkedFull_val (I : X ≅ Y) (hI : I.hom ≫ g = f) :
    (OuterEquiv.toMarkedFull _ _ (geometricOuterOfSchemeIso k f g x y I hI)).val =
      FullOuterEquiv.ofSchemeIso x y I := by
  let h := exists_arithmetic_groupEquiv_of_schemeIso k (AlgebraicClosure k) f g I hI x y
  obtain ⟨t, ht⟩ := h.choose_spec.1
  change FullOuterEquiv.mk h.choose = _
  symm
  apply (FullOuterEquiv.ofSchemeIso_eq_mk_iff x y I
    (pullbackFiberIso I.hom x ≪≫ t) h.choose).mpr
  refine ⟨1, fun z => ?_⟩
  rw [one_mul, inv_one, mul_one, ht]
  simp only [autHomOfCompIso_apply, Iso.trans_conjAut, fundamentalGroupHom]
  rfl

end Schemes

end AnabelianGeometry.ArithmeticIsomorphisms
