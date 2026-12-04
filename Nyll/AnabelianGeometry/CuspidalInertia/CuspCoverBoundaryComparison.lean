/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.CuspCoverBoundaryProjection

/-! # Descent of the cusp comparison to the original covering boundaries -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.CuspidalInertia

/-- The geometric orbit chart gives the coefficient action on the
actual boundary labels. -/
@[instance_reducible] def cuspBoundaryTransportAction
    {Γ S B : Type*} [Group Γ] [MulAction Γ S] (e : S ≃ B) : MulAction Γ B where
  smul a x := e (a • e.symm x)
  one_smul x := (congrArg e (one_smul Γ (e.symm x))).trans (e.apply_symm_apply x)
  mul_smul a b x := (congrArg e (mul_smul a b (e.symm x))).trans
    (congrArg (fun y => e (a • y)) (e.symm_apply_apply (b • e.symm x)).symm)

/-- The base correspondence in the two marked charts is the image
of the same lift bijection on every representative. -/
theorem cuspCoverBase_projection_compatibility
    {E F S T B C : Type*} [Group E] [Group F] [MulAction E S] [MulAction F T]
    (φ : E ≃* F) (e : S ≃ T) (he : ∀ (a : E) (x : S), e (a • x) = φ a • e x)
    (G : Subgroup E) (K : Subgroup F) (hGK : G.map φ.toMonoidHom = K)
    (b : B ≃ MulAction.orbitRel.Quotient G S)
    (c : C ≃ MulAction.orbitRel.Quotient K T) (τ : B ≃ C)
    (h : ∀ s, cuspOrbitEquiv φ e he G K hGK (b s) = c (τ s)) :
    ∀ x : S, τ (b.symm (Quotient.mk (MulAction.orbitRel G S) x)) =
      c.symm (Quotient.mk (MulAction.orbitRel K T) (e x)) := by
  intro x
  let z := Quotient.mk (MulAction.orbitRel G S) x
  have hx := h (b.symm z)
  rw [b.apply_symm_apply] at hx
  apply c.injective
  exact hx.symm.trans (c.apply_symm_apply _).symm

/-- The corresponding arithmetic covers have a Galois-equivariant
boundary bijection over the original cusp correspondence. The base
and covering projections are computed on the same inertia lifts. -/
theorem exists_cuspCoverBoundaryEquiv_over
    {E F Γ S T B C B' C' : Type*} [Group E] [Group F] [Group Γ]
    [MulAction E S] [MulAction F T]
    (q : E →* Γ) (r : F →* Γ) (φ : E ≃* F) (hφ : ∀ a, r (φ a) = q a)
    (e : S ≃ T) (he : ∀ (a : E) (x : S), e (a • x) = φ a • e x)
    (H : Subgroup E) (K : Subgroup F) (hHK : H.map φ.toMonoidHom = K)
    (hH : Function.Surjective (q.comp H.subtype)) (hK : Function.Surjective (r.comp K.subtype))
    (b : MulAction.orbitRel.Quotient q.ker S ≃ B)
    (c : MulAction.orbitRel.Quotient r.ker T ≃ C)
    (τ : B ≃ C)
    (hτ : ∀ x : S, τ (b (Quotient.mk (MulAction.orbitRel q.ker S) x)) =
      c (Quotient.mk (MulAction.orbitRel r.ker T) (e x)))
    (p : B' → B) (p' : C' → C) :
    let : MulAction H S := MulAction.compHom S H.subtype
    let : MulAction K T := MulAction.compHom T K.subtype
    let s := q.comp H.subtype
    let t := r.comp K.subtype
    let : MulAction Γ (MulAction.orbitRel.Quotient s.ker S) := cuspOrbitGaloisAction s hH
    let : MulAction Γ (MulAction.orbitRel.Quotient t.ker T) := cuspOrbitGaloisAction t hK
    ∀ (b' : MulAction.orbitRel.Quotient s.ker S ≃ B')
      (c' : MulAction.orbitRel.Quotient t.ker T ≃ C'),
    let : MulAction Γ B' := cuspBoundaryTransportAction b'
    let : MulAction Γ C' := cuspBoundaryTransportAction c'
    (∀ x : S, p (b' (Quotient.mk (MulAction.orbitRel s.ker S) x)) =
      b (Quotient.mk (MulAction.orbitRel q.ker S) x)) →
    (∀ x : T, p' (c' (Quotient.mk (MulAction.orbitRel t.ker T) x)) =
      c (Quotient.mk (MulAction.orbitRel r.ker T) x)) →
    ∃ τ' : B' ≃ C', (∀ (σ : Γ) x, τ' (σ • x) = σ • τ' x) ∧
      (∀ x, p' (τ' x) = τ (p x)) ∧
      ∀ x : S, τ' (b' (Quotient.mk (MulAction.orbitRel s.ker S) x)) =
        c' (Quotient.mk (MulAction.orbitRel t.ker T) (e x)) := by
  intro AS AT s t actionS actionT b' c' actionB actionC hp hp'
  let ψ : H ≃* K := (φ.subgroupMap H).trans (MulEquiv.subgroupCongr hHK)
  have hψ (a : H) : t (ψ a) = s a := hφ a
  have hE (a : H) (x : S) : e (a • x) = ψ a • e x := he a x
  have hk := orbit_kernel_map_of_equiv s t ψ hψ
  let u := cuspOrbitEquiv ψ e hE s.ker t.ker hk
  let τ' := (b'.symm.trans u).trans c'
  have hτ' (x : S) : τ' (b' (Quotient.mk (MulAction.orbitRel s.ker S) x)) =
      c' (Quotient.mk (MulAction.orbitRel t.ker T) (e x)) :=
    congrArg (fun y => c' (u y)) (b'.symm_apply_apply _)
  refine ⟨τ', ?_, ?_, hτ'⟩
  · intro σ x
    let z := b'.symm x
    have h := cuspOrbitEquiv_galois s t hH hK ψ hψ e hE hk σ z
    change c' (u (b'.symm (b' (σ • z)))) = c' (σ • c'.symm (c' (u z)))
    rw [b'.symm_apply_apply, c'.symm_apply_apply]
    exact congrArg c' h
  · intro x
    obtain ⟨z, rfl⟩ := b'.surjective x
    refine Quotient.inductionOn z (fun y => ?_)
    rw [hτ', hp, hp', hτ]

end AnabelianGeometry.CuspidalInertia
