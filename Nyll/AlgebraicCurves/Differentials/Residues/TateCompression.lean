/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.TateProjectors

/-! # Trace of a compressed shift

If an operator preserves a summand and the component crossing into
that summand factors through a finite space, the compressed commutator
can be traced on the finite space. The factor need not be injective.
-/

@[expose] public section

namespace ModularCurve.KwF4gRRTate

variable {K V E : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]

theorem trace_of_factor (T : Module.End K V) [FiniteDimensional K (LinearMap.range T)]
    (r : V →ₗ[K] E) (s : E →ₗ[K] V) (hT : T = s ∘ₗ r) :
    finrankTrace T = LinearMap.trace K E (r ∘ₗ s) := by
  subst T
  have : FiniteDimensional K (LinearMap.range s) := LinearMap.finiteDimensional_range s
  refine (finrankTrace_eq_trace_on_superspace (s ∘ₗ r) (LinearMap.range s)
    (LinearMap.range_comp_le_range _ _) (fun x _ => ⟨r x, rfl⟩)).trans ?_
  exact LinearMap.trace_comp_comm' (r.domRestrict (LinearMap.range s)) s.rangeRestrict

variable (A B : Submodule K V) (h : IsCompl A B)

omit [FiniteDimensional K E] in
private theorem shift_projection (g : Module.End K V) (ρ : V →ₗ[K] E) (s : E →ₗ[K] V)
    (hg : ∀ x ∈ A, g x ∈ A) (zero : ∀ x ∈ A, ρ x = 0) (hs : ∀ c, s c ∈ A)
    (shift : ∀ x ∈ B, g x - s (ρ x) ∈ B) (x : V) :
    A.projection B h (g x) = g (A.projection B h x) + s (ρ x) := by
  have kill : ∀ b ∈ B, A.projection B h b = 0 :=
    fun b hb => congrArg Subtype.val (Submodule.projectionOnto_apply_right h ⟨b, hb⟩)
  have hx : x ∈ A ⊔ B := by rw [h.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  have step := kill _ (shift b hb)
  rw [map_sub, Submodule.projection_apply_of_mem_left h (hs _), sub_eq_zero] at step
  rw [map_add g, map_add, Submodule.projection_apply_of_mem_left h (hg a ha), step,
    map_add, Submodule.projection_apply_of_mem_left h ha, kill b hb, add_zero,
    map_add ρ, zero a ha, zero_add]

theorem compressed_shift_trace (f g : Module.End K V) (ρ : V →ₗ[K] E) (s : E →ₗ[K] V)
    (comm : ∀ x, f (g x) = g (f x))
    (hg : ∀ x ∈ A, g x ∈ A) (zero : ∀ x ∈ A, ρ x = 0) (hs : ∀ c, s c ∈ A)
    (shift : ∀ x ∈ B, g x - s (ρ x) ∈ B)
    [FiniteDimensional K (LinearMap.range (tateCommRestrict (A.projection B h) f g))] :
    tateCommTrace (A.projection B h) f g = LinearMap.trace K E (ρ ∘ₗ f ∘ₗ s) := by
  let p := A.projection B h
  have hp : LinearMap.range p = A := Submodule.range_projection h
  let r := ρ ∘ₗ f ∘ₗ (LinearMap.range p).subtype
  let i := s.codRestrict (LinearMap.range p) fun c => hp.ge (hs c)
  refine trace_of_factor (tateCommRestrict p f g) r i ?_
  refine LinearMap.ext fun x => Subtype.ext ?_
  change p (f (p (g x))) - p (g (p (f x))) = s (ρ (f x))
  have fix : ∀ a ∈ A, p a = a := fun _ ha => Submodule.projection_apply_of_mem_left h ha
  have inside := hg _ (hp.le (LinearMap.mem_range_self p (f x)))
  rw [fix _ (hg x (hp.le x.property)), comm, fix _ inside]
  exact sub_eq_iff_eq_add'.mpr (shift_projection A B h g ρ s hg zero hs shift (f x))

end ModularCurve.KwF4gRRTate
