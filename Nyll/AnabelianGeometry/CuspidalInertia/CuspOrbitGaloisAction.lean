/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.CuspOrbitNaturality

/-! # Galois actions on the geometric orbits of a covering group -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.CuspidalInertia

/-- Restriction of an action along a group map gives the same subgroup
orbits as the image subgroup acting on the original set. -/
def cuspOrbitSubgroupMapEquiv
    {E F T : Type*} [Group E] [Group F] [MulAction F T] (f : E →* F) (H : Subgroup E) :
    let : MulAction E T := MulAction.compHom T f
    MulAction.orbitRel.Quotient H T ≃ MulAction.orbitRel.Quotient (H.map f) T := by
  intro act
  apply Quotient.congrRight
  intro x y
  rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨⟨f g, ⟨g, g.property, rfl⟩⟩, hg⟩
  · rintro ⟨⟨g, hg⟩, he⟩
    obtain ⟨a, ha, rfl⟩ := hg
    exact ⟨⟨a, ha⟩, he⟩

@[simp] theorem cuspOrbitSubgroupMapEquiv_mk
    {E F T : Type*} [Group E] [Group F] [MulAction F T] (f : E →* F) (H : Subgroup E) (x : T) :
    let : MulAction E T := MulAction.compHom T f
    cuspOrbitSubgroupMapEquiv f H (Quotient.mk (MulAction.orbitRel H T) x) =
      Quotient.mk (MulAction.orbitRel (H.map f) T) x := rfl

variable {E Γ T : Type*} [Group E] [Group Γ] [MulAction E T]

/-- Every arithmetic element normalizes the geometric kernel. -/
theorem ker_le_normalizer_mem (q : E →* Γ) (a : E) :
    a ∈ Subgroup.normalizer (q.ker : Set E) :=
  Subgroup.normalizer_eq_top_iff.mpr (inferInstance : q.ker.Normal) ▸ Subgroup.mem_top a

/-- Translating the geometric orbits by a lift depends only on its
arithmetic Galois label. -/
theorem cuspOrbitTranslate_eq_of_same_label (q : E →* Γ)
    (a b : E) (h : q a = q b) (x : MulAction.orbitRel.Quotient q.ker T) :
    cuspOrbitTranslate q.ker a (ker_le_normalizer_mem q a) x =
      cuspOrbitTranslate q.ker b (ker_le_normalizer_mem q b) x := by
  apply cuspOrbitTranslate_eq_of_mul_inv_mem
  change q (a * b⁻¹) = 1
  rw [map_mul, map_inv, h, mul_inv_cancel]

/-- The Galois label acts on the covering cusp orbits via any arithmetic
lift in the covering group. Surjectivity is geometric connectedness. -/
@[instance_reducible] def cuspOrbitGaloisAction (q : E →* Γ) (hq : Function.Surjective q) :
    MulAction Γ (MulAction.orbitRel.Quotient q.ker T) := by
  let l (σ : Γ) : E := (hq σ).choose
  have hl (σ : Γ) : q (l σ) = σ := (hq σ).choose_spec
  let act (σ : Γ) (x : MulAction.orbitRel.Quotient q.ker T) :=
    cuspOrbitTranslate q.ker (l σ) (ker_le_normalizer_mem q (l σ)) x
  have he (a : E) (x : MulAction.orbitRel.Quotient q.ker T) :
      act (q a) x = cuspOrbitTranslate q.ker a (ker_le_normalizer_mem q a) x :=
    cuspOrbitTranslate_eq_of_same_label q (l (q a)) a (hl (q a)) x
  exact
    { smul := act
      one_smul := by
        intro x
        change act 1 x = x
        rw [← map_one q, he]
        refine Quotient.inductionOn x (fun t => ?_)
        exact congrArg (Quotient.mk (MulAction.orbitRel q.ker T)) (one_smul E t)
      mul_smul := by
        intro σ τ x
        obtain ⟨a, rfl⟩ := hq σ
        obtain ⟨b, rfl⟩ := hq τ
        change act (q a * q b) x = act (q a) (act (q b) x)
        rw [← map_mul, he, he b, he a]
        refine Quotient.inductionOn x (fun t => ?_)
        exact congrArg (Quotient.mk (MulAction.orbitRel q.ker T)) (mul_smul a b t) }

/-- The descended Galois action computes on the original chosen lift and
agrees with the original arithmetic action on representatives. -/
theorem cuspOrbitGaloisAction_mk (q : E →* Γ) (hq : Function.Surjective q) (a : E) (t : T) :
    let : MulAction Γ (MulAction.orbitRel.Quotient q.ker T) := cuspOrbitGaloisAction q hq
    q a • (Quotient.mk (MulAction.orbitRel q.ker T) t) =
      Quotient.mk (MulAction.orbitRel q.ker T) (a • t) := by
  intro act
  exact cuspOrbitTranslate_eq_of_same_label q ((hq (q a)).choose) a
    ((hq (q a)).choose_spec) (Quotient.mk (MulAction.orbitRel q.ker T) t)

/-- The intrinsic Galois action agrees with the action on an original
set of cusp labels once the coefficient action is computed at each
marked lift. -/
theorem cuspOrbitLabelEquiv_galois
    {B : Type*} [MulAction Γ B] (q : E →* Γ) (hq : Function.Surjective q)
    (b : B ≃ MulAction.orbitRel.Quotient q.ker T) (t : B → T)
    (hb : ∀ x, b x = Quotient.mk (MulAction.orbitRel q.ker T) (t x))
    (ht : ∀ (σ : Γ) x, ∃ a : E, q a = σ ∧
      ∃ g : q.ker, a • ((g : E) • t x) = t (σ • x)) :
    let : MulAction Γ (MulAction.orbitRel.Quotient q.ker T) := cuspOrbitGaloisAction q hq
    ∀ (σ : Γ) z, b.symm (σ • z) = σ • b.symm z := by
  intro act σ z
  obtain ⟨x, rfl⟩ := b.surjective z
  obtain ⟨a, ha, g, hg⟩ := ht σ x
  have hv : q (a * g) = σ := by rw [map_mul, g.property, mul_one, ha]
  have he : (a * (g : E)) • t x = t (σ • x) := (mul_smul _ _ _).trans hg
  apply b.injective
  rw [b.apply_symm_apply, b.symm_apply_apply, hb x, hb (σ • x)]
  have hs := cuspOrbitGaloisAction_mk q hq (a * (g : E)) (t x)
  rw [hv] at hs
  exact hs.trans (congrArg (Quotient.mk (MulAction.orbitRel q.ker T)) he)

/-- An equivariant bijection on lifts over a common Galois group descends
to a Galois-equivariant bijection of the geometric cover orbits. -/
theorem cuspOrbitEquiv_galois
    {F U : Type*} [Group F] [MulAction F U]
    (q : E →* Γ) (r : F →* Γ) (hq : Function.Surjective q) (hr : Function.Surjective r)
    (φ : E ≃* F) (hφ : ∀ γ, r (φ γ) = q γ) (τ : T ≃ U)
    (he : ∀ (γ : E) (t : T), τ (γ • t) = φ γ • τ t)
    (hker : q.ker.map φ.toMonoidHom = r.ker) :
    let : MulAction Γ (MulAction.orbitRel.Quotient q.ker T) := cuspOrbitGaloisAction q hq
    let : MulAction Γ (MulAction.orbitRel.Quotient r.ker U) := cuspOrbitGaloisAction r hr
    let V := cuspOrbitEquiv φ τ he q.ker r.ker hker
    ∀ (σ : Γ) (x : MulAction.orbitRel.Quotient q.ker T), V (σ • x) = σ • V x := by
  intro Aq Ar V σ x
  obtain ⟨a, rfl⟩ := hq σ
  refine Quotient.inductionOn x ?_
  intro t
  have h₁ : q a • (Quotient.mk (MulAction.orbitRel q.ker T) t) =
      Quotient.mk (MulAction.orbitRel q.ker T) (a • t) := cuspOrbitGaloisAction_mk q hq a t
  have h₂ : r (φ a) • (Quotient.mk (MulAction.orbitRel r.ker U) (τ t)) =
      Quotient.mk (MulAction.orbitRel r.ker U) (φ a • τ t) :=
    cuspOrbitGaloisAction_mk r hr (φ a) (τ t)
  rw [hφ a] at h₂
  change V (q a • Quotient.mk (MulAction.orbitRel q.ker T) t) =
      q a • Quotient.mk (MulAction.orbitRel r.ker U) (τ t)
  rw [h₁, h₂]
  exact congrArg (Quotient.mk (MulAction.orbitRel r.ker U)) (he a t)

end AnabelianGeometry.CuspidalInertia
