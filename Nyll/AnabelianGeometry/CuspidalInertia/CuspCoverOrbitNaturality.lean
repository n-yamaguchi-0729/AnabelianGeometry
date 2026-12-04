/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.CuspOrbitGaloisAction

/-! # The covering boundary diagram on geometric cusp orbits -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.CuspidalInertia

variable {E F Γ T U : Type*} [Group E] [Group F] [Group Γ]
  [MulAction E T] [MulAction F U]

/-- The image of the geometric kernel of a covering group in the
arithmetic group consists of the geometric elements of the cover. -/
theorem cover_geometricKernel_map (q : E →* Γ) (H : Subgroup E) :
    ((q.comp H.subtype).ker).map H.subtype = (H.subgroupOf q.ker).map q.ker.subtype := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x.val, hx⟩, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x.val, hx⟩, x.property, rfl⟩

/-- A covering element preserves its geometric subgroup inside the
original arithmetic group. -/
theorem cover_geometricKernel_normalizer (q : E →* Γ) (H : Subgroup E) (a : H) :
    (a : E) ∈ Subgroup.normalizer ((H.subgroupOf q.ker).map q.ker.subtype : Set E) := by
  rw [← cover_geometricKernel_map q H]
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨a * y * a⁻¹,
      (Subgroup.mem_normalizer_iff.mp (ker_le_normalizer_mem (q.comp H.subtype) a) y).mp hy,
      rfl⟩
  · rintro ⟨y, hy, h⟩
    have he : ((a⁻¹ * y * a : H) : E) = x := by
      change (a : E)⁻¹ * (y : E) * a = x
      change (y : E) = (a : E) * x * (a : E)⁻¹ at h
      rw [h, ← mul_assoc, inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one]
    have hm :=
      (Subgroup.mem_normalizer_iff.mp (ker_le_normalizer_mem (q.comp H.subtype) a⁻¹) y).mp hy
    have hy' : a⁻¹ * y * a ∈ (q.comp H.subtype).ker := by simpa only [inv_inv] using hm
    exact ⟨a⁻¹ * y * a, hy', he⟩

/-- The two ways of viewing a geometric cover orbit, inside the covering
group and inside the geometric group of the base, agree on lifts. -/
def coverCuspKernelOrbitEquiv (q : E →* Γ) (H : Subgroup E) :
    let : MulAction H T := MulAction.compHom T H.subtype
    let : MulAction q.ker T := MulAction.compHom T q.ker.subtype
    MulAction.orbitRel.Quotient (q.comp H.subtype).ker T ≃
      MulAction.orbitRel.Quotient (H.subgroupOf q.ker) T := by
  intro hAct gAct
  apply Quotient.congrRight
  intro x y
  rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨⟨⟨(g : H).val, g.property⟩, (g : H).property⟩, hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨⟨⟨(g : q.ker).val, g.property⟩, (g : q.ker).property⟩, hg⟩

@[simp] theorem coverCuspKernelOrbitEquiv_mk (q : E →* Γ) (H : Subgroup E) (t : T) :
    let : MulAction H T := MulAction.compHom T H.subtype
    let : MulAction q.ker T := MulAction.compHom T q.ker.subtype
    coverCuspKernelOrbitEquiv q H (Quotient.mk (MulAction.orbitRel (q.comp H.subtype).ker T) t) =
      Quotient.mk (MulAction.orbitRel (H.subgroupOf q.ker) T) t := rfl

/-- Acting with a covering lift on its geometric orbit is the same
translation after including that orbit in the ambient arithmetic group. -/
theorem coverCuspKernelOrbitEquiv_smul
    (q : E →* Γ) (H : Subgroup E) (hq : Function.Surjective (q.comp H.subtype))
    (a : H) :
    let : MulAction H T := MulAction.compHom T H.subtype
    let : MulAction q.ker T := MulAction.compHom T q.ker.subtype
    let : MulAction Γ (MulAction.orbitRel.Quotient (q.comp H.subtype).ker T) :=
      cuspOrbitGaloisAction (q.comp H.subtype) hq
    let e := coverCuspKernelOrbitEquiv q H (T := T)
    let j := cuspOrbitSubgroupMapEquiv q.ker.subtype (H.subgroupOf q.ker) (T := T)
    ∀ z : MulAction.orbitRel.Quotient (q.comp H.subtype).ker T,
      j (e (q a • z)) =
        cuspOrbitTranslate ((H.subgroupOf q.ker).map q.ker.subtype) (a : E)
          (cover_geometricKernel_normalizer q H a) (j (e z)) := by
  intro hA gA act e j z
  refine Quotient.inductionOn z ?_
  intro t
  have h := cuspOrbitGaloisAction_mk (q.comp H.subtype) hq a t
  rw [show q (a : E) = (q.comp H.subtype) a from rfl, h]
  rfl

/-- An isomorphism over a common quotient carries the first kernel
onto the second one. -/
theorem orbit_kernel_map_of_equiv
    {G : Type*} {J : Type*} {Γ : Type*} [Group G] [Group J] [Group Γ] (l : G →* Γ) (m : J →* Γ)
    (g : G ≃* J) (h : ∀ a, m (g a) = l a) : l.ker.map g.toMonoidHom = m.ker := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).trans hx
  · intro ha
    obtain ⟨x, rfl⟩ := g.surjective a
    exact ⟨x, (h x).symm.trans ha, rfl⟩

/-- Geometric orbit labels give a Galois-equivariant cusp diagram whenever
the covering and base boundary identifications realize those orbit actions. -/
theorem cuspBoundaryEquiv_cover
    {B C B' C' : Type*} [MulAction Γ B] [MulAction Γ C] [MulAction Γ B'] [MulAction Γ C']
    (q : E →* Γ) (r : F →* Γ) (hq : Function.Surjective q) (hr : Function.Surjective r)
    (φ : E ≃* F) (hφ : ∀ a, r (φ a) = q a) (τ : T ≃ U)
    (he : ∀ (a : E) (t : T), τ (a • t) = φ a • τ t)
    (H : Subgroup E) (K : Subgroup F) (hHK : H.map φ.toMonoidHom = K)
    (hH : Function.Surjective (q.comp H.subtype)) (hK : Function.Surjective (r.comp K.subtype))
    (b : MulAction.orbitRel.Quotient q.ker T ≃ B) (c : MulAction.orbitRel.Quotient r.ker U ≃ C)
    (p : B' → B) (p' : C' → C) :
    let : MulAction H T := MulAction.compHom T H.subtype
    let : MulAction K U := MulAction.compHom U K.subtype
    let s := q.comp H.subtype
    let t := r.comp K.subtype
    let : MulAction Γ (MulAction.orbitRel.Quotient q.ker T) := cuspOrbitGaloisAction q hq
    let : MulAction Γ (MulAction.orbitRel.Quotient r.ker U) := cuspOrbitGaloisAction r hr
    let : MulAction Γ (MulAction.orbitRel.Quotient s.ker T) := cuspOrbitGaloisAction s hH
    let : MulAction Γ (MulAction.orbitRel.Quotient t.ker U) := cuspOrbitGaloisAction t hK
    ∀ (b' : MulAction.orbitRel.Quotient s.ker T ≃ B')
      (c' : MulAction.orbitRel.Quotient t.ker U ≃ C'),
      (∀ (σ : Γ) x, b (σ • x) = σ • b x) → (∀ (σ : Γ) x, c (σ • x) = σ • c x) →
      (∀ (σ : Γ) x, b' (σ • x) = σ • b' x) → (∀ (σ : Γ) x, c' (σ • x) = σ • c' x) →
      (∀ x : T, p (b' (Quotient.mk (MulAction.orbitRel s.ker T) x)) =
        b (Quotient.mk (MulAction.orbitRel q.ker T) x)) →
      (∀ x : U, p' (c' (Quotient.mk (MulAction.orbitRel t.ker U) x)) =
        c (Quotient.mk (MulAction.orbitRel r.ker U) x)) →
      ∃ (f : B ≃ C) (f' : B' ≃ C'),
        (∀ (σ : Γ) (x : B), f (σ • x) = σ • f x) ∧
        (∀ (σ : Γ) (x : B'), f' (σ • x) = σ • f' x) ∧
        (∀ x : B', p' (f' x) = f (p x)) ∧
        (∀ x : T, f (b (Quotient.mk (MulAction.orbitRel q.ker T) x)) =
          c (Quotient.mk (MulAction.orbitRel r.ker U) (τ x))) ∧
        ∀ x : T, f' (b' (Quotient.mk (MulAction.orbitRel s.ker T) x)) =
          c' (Quotient.mk (MulAction.orbitRel t.ker U) (τ x)) := by
  intro HA KA s t qA rA sA tA b' c' hb hc hb' hc' hp hp'
  let e : H ≃* K := (φ.subgroupMap H).trans (MulEquiv.subgroupCongr hHK)
  have hs (a : H) : t (e a) = s a := hφ a
  have hE (a : H) (x : T) : τ (a • x) = e a • τ x := he a x
  let u := cuspOrbitEquiv φ τ he q.ker r.ker (orbit_kernel_map_of_equiv q r φ hφ)
  let v := cuspOrbitEquiv e τ hE s.ker t.ker (orbit_kernel_map_of_equiv s t e hs)
  let f := (b.symm.trans u).trans c
  let f' := (b'.symm.trans v).trans c'
  have hf (x : T) : f (b (Quotient.mk (MulAction.orbitRel q.ker T) x)) =
      c (Quotient.mk (MulAction.orbitRel r.ker U) (τ x)) :=
    congrArg (fun z => c (u z)) (b.symm_apply_apply _)
  have hf' (x : T) : f' (b' (Quotient.mk (MulAction.orbitRel s.ker T) x)) =
      c' (Quotient.mk (MulAction.orbitRel t.ker U) (τ x)) :=
    congrArg (fun z => c' (v z)) (b'.symm_apply_apply _)
  refine ⟨f, f', ?_, ?_, ?_, hf, hf'⟩
  · intro σ x
    obtain ⟨z, rfl⟩ := b.surjective x
    have h (x) : f (b x) = c (u x) :=
      congrArg (fun w => c (u w)) (b.symm_apply_apply x)
    have hσ : u (σ • z) = σ • u z :=
      cuspOrbitEquiv_galois q r hq hr φ hφ τ he (orbit_kernel_map_of_equiv q r φ hφ) σ z
    rw [← hb, h, hσ, hc, h]
  · intro σ x
    obtain ⟨z, rfl⟩ := b'.surjective x
    have h (x) : f' (b' x) = c' (v x) :=
      congrArg (fun w => c' (v w)) (b'.symm_apply_apply x)
    have hσ : v (σ • z) = σ • v z :=
      cuspOrbitEquiv_galois s t hH hK e hs τ hE (orbit_kernel_map_of_equiv s t e hs) σ z
    rw [← hb', h, hσ, hc', h]
  · intro x
    obtain ⟨z, rfl⟩ := b'.surjective x
    refine Quotient.inductionOn z (fun x => ?_)
    rw [hf', hp', hp, hf]

end AnabelianGeometry.CuspidalInertia
