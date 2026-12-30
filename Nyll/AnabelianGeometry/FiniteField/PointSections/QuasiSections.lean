/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionTransport
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Quasi-sections of the original arithmetic projection

Two continuous arithmetic sections represent the same quasi-section when they
agree on a common open arithmetic subgroup. This is exactly the openness of
the arithmetic image of the intersection of their original ranges. Marked
isomorphisms preserve this relation and induce a bijection of quasi-sections.

No uniqueness of the geometric point attached to a section is assumed here.
That geometric separation statement is a separate input to be proved before
identifying quasi-sections with points or reconstructing decomposition groups.
-/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u v w

variable {P : Type u} {Q : Type v} {Γ : Type w}
  [Group P] [Group Q] [Group Γ]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace Γ]
  {π : P →ₜ* Γ} {π' : Q →ₜ* Γ}
  {G H J : OpenSubgroup Γ}

/-- Restriction keeps the original arithmetic labels and original section values. -/
def restrict (s : ArithmeticSection π G) (H : OpenSubgroup Γ) (h : H ≤ G) :
    ArithmeticSection π H where
  hom :=
    { toFun x := s.hom ⟨x.val, h x.property⟩
      map_one' := s.hom.map_one
      map_mul' x y := s.hom.map_mul ⟨x.val, h x.property⟩ ⟨y.val, h y.property⟩
      continuous_toFun := s.hom.continuous.comp
        (continuous_subtypeVal.subtype_mk fun x => h x.property) }
  over x := s.over ⟨x.val, h x.property⟩

/-- Equality after restricting both sections to one actual open subgroup. -/
def SameGerm (s : ArithmeticSection π G) (t : ArithmeticSection π H) : Prop :=
  ∃ (J : OpenSubgroup Γ) (hJG : J ≤ G) (hJH : J ≤ H),
    ∀ x : J, s.hom ⟨x.val, hJG x.property⟩ = t.hom ⟨x.val, hJH x.property⟩

theorem sameGerm_refl (s : ArithmeticSection π G) : SameGerm s s :=
  ⟨G, le_rfl, le_rfl, fun _ => rfl⟩

theorem SameGerm.symm {s : ArithmeticSection π G} {t : ArithmeticSection π H}
    (h : SameGerm s t) : SameGerm t s := by
  obtain ⟨J, hJG, hJH, heq⟩ := h
  exact ⟨J, hJH, hJG, fun x => (heq x).symm⟩

theorem SameGerm.trans {s : ArithmeticSection π G} {t : ArithmeticSection π H}
    {r : ArithmeticSection π J} (hst : SameGerm s t) (htr : SameGerm t r) :
    SameGerm s r := by
  obtain ⟨L, hLG, hLH, hL⟩ := hst
  obtain ⟨M, hMH, hMJ, hM⟩ := htr
  refine ⟨L ⊓ M, inf_le_left.trans hLG, inf_le_right.trans hMJ, ?_⟩
  intro x
  exact (hL ⟨x.val, x.property.1⟩).trans (hM ⟨x.val, x.property.2⟩)

/-- Restricting the domain does not change the quasi-section. -/
theorem sameGerm_restrict (s : ArithmeticSection π G) (H : OpenSubgroup Γ) (h : H ≤ G) :
    SameGerm s (s.restrict H h) := ⟨H, h, le_rfl, fun _ => rfl⟩

/-- The arithmetic image of the intersection of the two original section ranges. -/
def commonArithmeticImage (s : ArithmeticSection π G) (t : ArithmeticSection π H) :
    Subgroup Γ :=
  (s.hom.toMonoidHom.range ⊓ t.hom.toMonoidHom.range).map π.toMonoidHom

/-- Equality as quasi-sections is detected by an open arithmetic intersection. -/
theorem sameGerm_iff_isOpen_commonArithmeticImage [IsTopologicalGroup Γ]
    (s : ArithmeticSection π G) (t : ArithmeticSection π H) :
    SameGerm s t ↔ IsOpen (commonArithmeticImage s t : Set Γ) := by
  constructor
  · rintro ⟨J, hJG, hJH, heq⟩
    apply Subgroup.isOpen_mono (H₁ := J.toSubgroup) ?_ J.isOpen
    intro x hx
    refine ⟨s.hom ⟨x, hJG hx⟩, ⟨⟨⟨x, hJG hx⟩, rfl⟩, ?_⟩, s.over ⟨x, hJG hx⟩⟩
    exact ⟨⟨x, hJH hx⟩, (heq ⟨x, hx⟩).symm⟩
  · intro hopen
    let J : OpenSubgroup Γ := ⟨commonArithmeticImage s t, hopen⟩
    have hJG : J ≤ G := by
      rintro x ⟨y, hy, rfl⟩
      obtain ⟨g, rfl⟩ := hy.1
      exact (s.over g).symm ▸ g.property
    have hJH : J ≤ H := by
      rintro x ⟨y, hy, rfl⟩
      obtain ⟨h, rfl⟩ := hy.2
      exact (t.over h).symm ▸ h.property
    refine ⟨J, hJG, hJH, ?_⟩
    intro x
    obtain ⟨y, hy, hπ⟩ := x.property
    obtain ⟨g, hg⟩ := hy.1
    obtain ⟨h, hh⟩ := hy.2
    have hgx : g = ⟨x.val, hJG x.property⟩ :=
      Subtype.ext ((s.over g).symm.trans ((congrArg π hg).trans hπ))
    have hhx : h = ⟨x.val, hJH x.property⟩ :=
      Subtype.ext ((t.over h).symm.trans ((congrArg π hh).trans hπ))
    exact (congrArg s.hom hgx).symm.trans (hg.trans (hh.symm.trans (congrArg t.hom hhx)))

/-- Marked transport preserves and reflects equality on an open arithmetic domain. -/
theorem sameGerm_transport_iff (e : P ≃ₜ* Q) (he : ∀ x, π' (e x) = π x)
    (s : ArithmeticSection π G) (t : ArithmeticSection π H) :
    SameGerm (s.transport e he) (t.transport e he) ↔ SameGerm s t := by
  constructor
  · rintro ⟨J, hJG, hJH, h⟩
    exact ⟨J, hJG, hJH, fun x => e.injective (h x)⟩
  · rintro ⟨J, hJG, hJH, h⟩
    exact ⟨J, hJG, hJH, fun x => congrArg e (h x)⟩

/-- Actual continuous sections over all open arithmetic domains. -/
abbrev Representative (π : P →ₜ* Γ) := Σ G : OpenSubgroup Γ, ArithmeticSection π G

/-- The usual eventual-restriction equivalence on section representatives. -/
def representativeSetoid (π : P →ₜ* Γ) : Setoid (Representative π) where
  r s t := SameGerm s.2 t.2
  iseqv := ⟨fun s => sameGerm_refl s.2, fun h => h.symm, fun h h' => h.trans h'⟩

/-- Quasi-sections of the original arithmetic projection. -/
def QuasiSection (π : P →ₜ* Γ) := Quotient (representativeSetoid π)

/-- The quasi-section represented by a section on its given open domain. -/
def quasiSection (s : ArithmeticSection π G) : QuasiSection π :=
  Quotient.mk (representativeSetoid π) ⟨G, s⟩

theorem quasiSection_eq_iff (s : ArithmeticSection π G) (t : ArithmeticSection π H) :
    s.quasiSection = t.quasiSection ↔ SameGerm s t := Quotient.eq

/-- The actual marked isomorphism acts on quasi-sections by composition. -/
def transportQuasiSection (e : P ≃ₜ* Q) (he : ∀ x, π' (e x) = π x) :
    QuasiSection π → QuasiSection π' :=
  Quotient.map (fun s => ⟨s.1, s.2.transport e he⟩)
    (fun s t h => (sameGerm_transport_iff e he s.2 t.2).mpr h)

/-- This transport is a bijection of the original quasi-section quotients. -/
def transportQuasiSectionEquiv (e : P ≃ₜ* Q) (he : ∀ x, π' (e x) = π x) :
    QuasiSection π ≃ QuasiSection π' where
  toFun := transportQuasiSection e he
  invFun := transportQuasiSection e.symm (fun x => (he (e.symm x)).symm.trans
    (congrArg π' (e.apply_symm_apply x)))
  left_inv q := Quotient.inductionOn q fun s => by
    apply Quotient.sound
    exact ⟨s.1, le_rfl, le_rfl, fun x => e.symm_apply_apply (s.2.hom x)⟩
  right_inv q := Quotient.inductionOn q fun s => by
    apply Quotient.sound
    exact ⟨s.1, le_rfl, le_rfl, fun x => e.apply_symm_apply (s.2.hom x)⟩


/-- The union of the original ranges of all representatives of one germ. -/
def representativeImages (q : QuasiSection π) : Set P :=
  {x | ∃ (G : OpenSubgroup Γ) (s : ArithmeticSection π G),
    s.quasiSection = q ∧ x ∈ s.hom.toMonoidHom.range}

/-- The subgroup generated by all section ranges in a fixed germ.
Identifying this subgroup (together with boundary inertia) with an actual
point decomposition group requires the geometric point-separation theorem. -/
def representativeSubgroup (q : QuasiSection π) : Subgroup P :=
  Subgroup.closure (representativeImages q)

/-- The original marked map transports the entire union of representative
ranges, including representatives with different open arithmetic domains. -/
theorem image_representativeImages (e : P ≃ₜ* Q) (he : ∀ x, π' (e x) = π x)
    (q : QuasiSection π) :
    e '' representativeImages q = representativeImages (transportQuasiSection e he q) := by
  ext y
  constructor
  · rintro ⟨x, ⟨G, s, hs, g, rfl⟩, rfl⟩
    refine ⟨G, s.transport e he, ?_, g, rfl⟩
    exact congrArg (transportQuasiSection e he) hs
  · rintro ⟨G, t, ht, g, rfl⟩
    let s := (transportEquiv e he (G := G)).symm t
    have hs : s.transport e he = t := (transportEquiv e he).apply_symm_apply t
    have hq : s.quasiSection = q := by
      apply (transportQuasiSectionEquiv e he).injective
      exact (congrArg quasiSection hs).trans ht
    refine ⟨s.hom g, ⟨G, s, hq, g, rfl⟩, ?_⟩
    exact congrArg (fun r : ArithmeticSection π' G => r.hom g) hs

/-- Exact transport of the subgroup used in the decomposition-generation
formula. This is an equality for the given marked map, not a chosen new map. -/
theorem map_representativeSubgroup (e : P ≃ₜ* Q) (he : ∀ x, π' (e x) = π x)
    (q : QuasiSection π) :
    (representativeSubgroup q).map e.toMonoidHom =
      representativeSubgroup (transportQuasiSection e he q) := by
  unfold representativeSubgroup
  rw [MonoidHom.map_closure]
  exact congrArg Subgroup.closure (image_representativeImages e he q)

end AnabelianGeometry.FiniteField.ArithmeticSection
