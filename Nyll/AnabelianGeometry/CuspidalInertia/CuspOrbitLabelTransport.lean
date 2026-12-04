/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.CuspCoverOrbitNaturality
public import Nyll.AnabelianGeometry.CuspidalInertia.RecognizedCuspLifts

/-! # The geometric orbit action agrees with the inertia correspondence -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.CuspidalInertia

/-- Transport a uniquely determined relation-preserving equivalence
from field-place labels to the original geometric labels. -/
theorem existsUnique_cuspLabelEquiv_transport
    {S T B C : Type*} (j : B ≃ S) (k : C ≃ T) (R : S → T → Prop)
    (h : ∃! τ : S ≃ T, ∀ s, R s (τ s)) :
    ∃! τ : B ≃ C, ∀ x, R (j x) (k (τ x)) := by
  obtain ⟨f, hf, hu⟩ := h
  let e := (j.trans f).trans k.symm
  refine ⟨e, ?_, ?_⟩
  · intro x
    change R (j x) (k (k.symm (f (j x))))
    rw [k.apply_symm_apply]
    exact hf (j x)
  · intro v hv
    let g := (j.symm.trans v).trans k
    have hg : g = f := hu g (fun s => by
      have h₀ := hv (j.symm s)
      rw [j.apply_symm_apply] at h₀
      exact h₀)
    apply Equiv.ext
    intro x
    apply k.injective
    have h₀ := congrArg (fun a : S ≃ T => a (j x)) hg
    change k (v (j.symm (j x))) = f (j x) at h₀
    rw [j.symm_apply_apply] at h₀
    exact h₀.trans (k.apply_symm_apply _).symm

/-- The correspondence determined by geometric inertia conjugacy is
the same correspondence obtained by taking the geometric orbits of the
arithmetic lift equivalence. In particular it is Galois equivariant. -/
theorem cuspLabelEquiv_galois_of_liftEquivalence
    {E F Γ B C B₀ C₀ : Type*} [Group E] [Group F] [Group Γ]
    [MulAction Γ B] [MulAction Γ C]
    (q : E →* Γ) (r : F →* Γ) (hq : Function.Surjective q) (hr : Function.Surjective r)
    (I : B₀ → Subgroup q.ker) (J : C₀ → Subgroup r.ker)
    (j₁ : B → B₀) (j₂ : C → C₀)
    (hI : ∀ (a : E) U, U ∈ arithmeticCuspLifts q.ker (fun s => (I s).map q.ker.subtype) →
      U.map (MulAut.conj a).toMonoidHom ∈
        arithmeticCuspLifts q.ker (fun s => (I s).map q.ker.subtype))
    (hJ : ∀ (a : F) U, U ∈ arithmeticCuspLifts r.ker (fun s => (J s).map r.ker.subtype) →
      U.map (MulAut.conj a).toMonoidHom ∈
        arithmeticCuspLifts r.ker (fun s => (J s).map r.ker.subtype))
    (φ : E ≃* F) (hφ : ∀ a, r (φ a) = q a) (hker : q.ker.map φ.toMonoidHom = r.ker)
    (ψ : q.ker ≃* r.ker) (hψ : ∀ a : q.ker, (ψ a : F) = φ a)
    (θ : B ≃ C)
    (hθ : ∀ x : B, ∃ a : r.ker, (I (j₁ x)).map ψ.toMonoidHom =
      (J (j₂ (θ x))).map (MulAut.conj a).toMonoidHom) :
    let S := arithmeticCuspLifts q.ker (fun s => (I s).map q.ker.subtype)
    let T := arithmeticCuspLifts r.ker (fun s => (J s).map r.ker.subtype)
    let : MulAction E S := arithmeticCuspLiftAction _ _ hI
    let : MulAction F T := arithmeticCuspLiftAction _ _ hJ
    let : MulAction Γ (MulAction.orbitRel.Quotient q.ker S) := cuspOrbitGaloisAction q hq
    let : MulAction Γ (MulAction.orbitRel.Quotient r.ker T) := cuspOrbitGaloisAction r hr
    ∀ (e : S ≃ T) (b : B ≃ MulAction.orbitRel.Quotient q.ker S)
      (c : C ≃ MulAction.orbitRel.Quotient r.ker T)
      (he : ∀ (a : E) x, e (a • x) = φ a • e x),
      (∀ x, (e x).val = x.val.map φ.toMonoidHom) →
      (∀ s, b s = Quotient.mk (MulAction.orbitRel q.ker S) (arithmeticCuspMark q.ker I (j₁ s))) →
      (∀ s, c s = Quotient.mk (MulAction.orbitRel r.ker T) (arithmeticCuspMark r.ker J (j₂ s))) →
      (∀ (σ : Γ) x, b.symm (σ • x) = σ • b.symm x) →
      (∀ (σ : Γ) x, c.symm (σ • x) = σ • c.symm x) →
      (∀ (σ : Γ) x, θ (σ • x) = σ • θ x) ∧
      ∀ s, cuspOrbitEquiv φ e he q.ker r.ker hker (b s) = c (θ s) := by
  intro S T aS aT gS gT e b c he hE hb hc hbσ hcσ
  let u := cuspOrbitEquiv φ e he q.ker r.ker hker
  have h (s : B) : u (b s) = c (θ s) := by
    obtain ⟨a, ha⟩ := hθ s
    let x := arithmeticCuspMark q.ker I (j₁ s)
    let y := arithmeticCuspMark r.ker J (j₂ (θ s))
    have hcomp : φ.toMonoidHom.comp q.ker.subtype = r.ker.subtype.comp ψ.toMonoidHom :=
      MonoidHom.ext (fun t => (hψ t).symm)
    have hconj : r.ker.subtype.comp (MulAut.conj a).toMonoidHom =
        (MulAut.conj (a : F)).toMonoidHom.comp r.ker.subtype := rfl
    have hxy : e x = a • y := by
      apply Subtype.ext
      change (e x).val = ((J (j₂ (θ s))).map r.ker.subtype).map (MulAut.conj (a : F)).toMonoidHom
      calc
        (e x).val = (((I (j₁ s)).map q.ker.subtype).map φ.toMonoidHom) := hE x
        _ = (I (j₁ s)).map (φ.toMonoidHom.comp q.ker.subtype) := Subgroup.map_map _ _ _
        _ = (I (j₁ s)).map (r.ker.subtype.comp ψ.toMonoidHom) := congrArg ((I (j₁ s)).map) hcomp
        _ = ((I (j₁ s)).map ψ.toMonoidHom).map r.ker.subtype := (Subgroup.map_map _ _ _).symm
        _ = ((J (j₂ (θ s))).map (MulAut.conj a).toMonoidHom).map r.ker.subtype :=
          congrArg (fun K => K.map r.ker.subtype) ha
        _ = (J (j₂ (θ s))).map (r.ker.subtype.comp (MulAut.conj a).toMonoidHom) :=
          Subgroup.map_map _ _ _
        _ = (J (j₂ (θ s))).map ((MulAut.conj (a : F)).toMonoidHom.comp r.ker.subtype) :=
          congrArg ((J (j₂ (θ s))).map) hconj
        _ = ((J (j₂ (θ s))).map r.ker.subtype).map (MulAut.conj (a : F)).toMonoidHom :=
          (Subgroup.map_map _ _ _).symm
    rw [hb s, hc (θ s)]
    change Quotient.mk (MulAction.orbitRel r.ker T) (e x) =
      Quotient.mk (MulAction.orbitRel r.ker T) y
    exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨a, hxy.symm⟩)
  refine ⟨?_, h⟩
  intro σ s
  have hb' : b (σ • s) = σ • b s := by
    apply b.symm.injective
    rw [b.symm_apply_apply, hbσ, b.symm_apply_apply]
  have hc' : c (σ • θ s) = σ • c (θ s) := by
    apply c.symm.injective
    rw [c.symm_apply_apply, hcσ, c.symm_apply_apply]
  apply c.injective
  calc
    c (θ (σ • s)) = u (b (σ • s)) := (h (σ • s)).symm
    _ = u (σ • b s) := congrArg u hb'
    _ = σ • u (b s) := cuspOrbitEquiv_galois q r hq hr φ hφ e he hker σ (b s)
    _ = σ • c (θ s) := congrArg (σ • ·) (h s)
    _ = c (σ • θ s) := hc'.symm

end AnabelianGeometry.CuspidalInertia
