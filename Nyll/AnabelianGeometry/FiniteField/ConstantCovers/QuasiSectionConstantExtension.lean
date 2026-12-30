/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantFieldSection
public import Nyll.AnabelianGeometry.FiniteField.PointSections.QuasiSections
public import Mathlib.Topology.Constructions

/-!
# Quasi-sections under finite constant extension

Passing to an open arithmetic subgroup does not change the set of section
germs. A representative is restricted to the inverse image of its original
domain; conversely a representative on the new arithmetic group is viewed
on its open image in the original group. Both constructions keep the actual
section values. In particular they preserve the families defined by an
original subgroup and its arithmetic inverse image.
-/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u v w

variable {P : Type u} {Γ : Type v} {Δ : Type w}
  [Group P] [Group Γ] [Group Δ]
  [TopologicalSpace P] [TopologicalSpace Γ] [TopologicalSpace Δ]
  (π : P →ₜ* Γ) (G : OpenSubgroup Γ) (a : G ≃ₜ* Δ)

/-- The inclusion of the new arithmetic group with its original labels. -/
def constantArithmeticInclusion : Δ →ₜ* Γ where
  toFun x := (a.symm x).val
  map_one' := congrArg Subtype.val a.symm.map_one
  map_mul' x y := congrArg Subtype.val (a.symm.map_mul x y)
  continuous_toFun := continuous_subtypeVal.comp a.symm.continuous

/-- The new open domain of a section on an original open arithmetic domain. -/
def constantRestrictionDomain (H : OpenSubgroup Γ) : OpenSubgroup Δ :=
  H.comap (constantArithmeticInclusion G a).toMonoidHom
    (constantArithmeticInclusion G a).continuous

/-- An open domain over the new constants, as an actual open subgroup of
the original arithmetic group. -/
def constantExtensionDomain (J : OpenSubgroup Δ) : OpenSubgroup Γ :=
  let JG := J.comap a.toMonoidHom a.continuous
  { toSubgroup := JG.toSubgroup.map G.toSubgroup.subtype
    isOpen' := G.isOpen.isOpenMap_subtypeVal _ JG.isOpen }

theorem constantExtensionDomain_le (J : OpenSubgroup Δ) :
    constantExtensionDomain G a J ≤ G := by
  rintro x ⟨g, -, rfl⟩
  exact g.property

theorem mem_constantExtensionDomain (J : OpenSubgroup Δ) (g : G) :
    g.val ∈ constantExtensionDomain G a J ↔ a g ∈ J := by
  constructor
  · rintro ⟨g', hg', heq⟩
    have hg : g' = g := Subtype.ext heq
    exact hg ▸ hg'
  · intro hg
    exact ⟨g, hg, rfl⟩

theorem constantExtensionDomain_mono {J K : OpenSubgroup Δ} (h : J ≤ K) :
    constantExtensionDomain G a J ≤ constantExtensionDomain G a K := by
  rintro x ⟨g, hg, rfl⟩
  exact ⟨g, h hg, rfl⟩

/-- The restricted arithmetic domain maps to the original section domain. -/
def constantRestrictionDomainHom (H : OpenSubgroup Γ) :
    constantRestrictionDomain G a H →ₜ* H where
  toFun g := ⟨constantArithmeticInclusion G a g.val, g.property⟩
  map_one' := Subtype.ext (constantArithmeticInclusion G a).map_one
  map_mul' g h := Subtype.ext ((constantArithmeticInclusion G a).map_mul g.val h.val)
  continuous_toFun :=
    ((constantArithmeticInclusion G a).continuous.comp continuous_subtypeVal).subtype_mk _

/-- The extended arithmetic domain maps to the section domain over the new constants. -/
def constantExtensionDomainHom (J : OpenSubgroup Δ) :
    constantExtensionDomain G a J →ₜ* J where
  toFun g := ⟨a ⟨g.val, constantExtensionDomain_le G a J g.property⟩,
    (mem_constantExtensionDomain G a J
      ⟨g.val, constantExtensionDomain_le G a J g.property⟩).mp g.property⟩
  map_one' := Subtype.ext a.map_one
  map_mul' g h := Subtype.ext (a.map_mul
    ⟨g.val, constantExtensionDomain_le G a J g.property⟩
    ⟨h.val, constantExtensionDomain_le G a J h.property⟩)
  continuous_toFun := (a.continuous.comp
    (continuous_subtypeVal.subtype_mk
      fun g => constantExtensionDomain_le G a J g.property)).subtype_mk _

/-- Restriction to the original arithmetic inverse image, on the entire
new open domain, with unchanged values in the original group. -/
def constantRestriction {H : OpenSubgroup Γ} (s : ArithmeticSection π H) :
    ArithmeticSection (reparametrizedArithmetic π G a)
      (constantRestrictionDomain G a H) := by
  let d := constantRestrictionDomainHom G a H
  have hmem (g : constantRestrictionDomain G a H) : π (s.hom (d g)) ∈ G := by
    rw [s.over]
    exact (a.symm g.val).property
  exact
    { hom :=
        { toFun g := ⟨s.hom (d g), hmem g⟩
          map_one' := Subtype.ext (s.hom.comp d).map_one
          map_mul' g h := Subtype.ext ((s.hom.comp d).map_mul g h)
          continuous_toFun := (s.hom.continuous.comp d.continuous).subtype_mk hmem }
      over g := by
        change a (⟨π (s.hom (d g)), hmem g⟩ : G) = g.val
        have h : (⟨π (s.hom (d g)), hmem g⟩ : G) = a.symm g.val :=
          Subtype.ext (s.over (d g))
        exact (congrArg a h).trans (a.apply_symm_apply g.val) }

/-- A section over an open domain of the constant cover, viewed over its
open image in the original arithmetic group. -/
def constantExtension {J : OpenSubgroup Δ}
    (s : ArithmeticSection (reparametrizedArithmetic π G a) J) :
    ArithmeticSection π (constantExtensionDomain G a J) := by
  let d := constantExtensionDomainHom G a J
  exact
    { hom :=
        { toFun g := (s.hom (d g)).val
          map_one' := congrArg Subtype.val (s.hom.comp d).map_one
          map_mul' g h := congrArg Subtype.val ((s.hom.comp d).map_mul g h)
          continuous_toFun := continuous_subtypeVal.comp
            (s.hom.continuous.comp d.continuous) }
      over g := by
        have h := s.over (d g)
        exact congrArg Subtype.val (a.injective h) }

theorem constantRestriction_apply {H : OpenSubgroup Γ} (s : ArithmeticSection π H)
    (g : constantRestrictionDomain G a H) :
    ((constantRestriction π G a s).hom g : P) =
      s.hom ⟨(a.symm g.val).val, g.property⟩ := rfl

theorem constantExtension_apply {J : OpenSubgroup Δ}
    (s : ArithmeticSection (reparametrizedArithmetic π G a) J)
    (g : constantExtensionDomain G a J) :
    (constantExtension π G a s).hom g =
      (s.hom ⟨a ⟨g.val, constantExtensionDomain_le G a J g.property⟩,
        (mem_constantExtensionDomain G a J
          ⟨g.val, constantExtensionDomain_le G a J g.property⟩).mp g.property⟩ : P) := rfl

theorem SameGerm.constantRestriction {H K : OpenSubgroup Γ}
    {s : ArithmeticSection π H} {t : ArithmeticSection π K} (h : SameGerm s t) :
    SameGerm (constantRestriction π G a s) (constantRestriction π G a t) := by
  obtain ⟨J, hJH, hJK, heq⟩ := h
  refine ⟨constantRestrictionDomain G a J,
    (fun _ hg => hJH hg), (fun _ hg => hJK hg), ?_⟩
  intro g
  apply Subtype.ext
  exact heq ⟨(a.symm g.val).val, g.property⟩

theorem SameGerm.constantExtension {J K : OpenSubgroup Δ}
    {s : ArithmeticSection (reparametrizedArithmetic π G a) J}
    {t : ArithmeticSection (reparametrizedArithmetic π G a) K} (h : SameGerm s t) :
    SameGerm (constantExtension π G a s) (constantExtension π G a t) := by
  obtain ⟨L, hLJ, hLK, heq⟩ := h
  refine ⟨constantExtensionDomain G a L,
    constantExtensionDomain_mono G a hLJ, constantExtensionDomain_mono G a hLK, ?_⟩
  intro g
  exact congrArg Subtype.val (heq
    ⟨a ⟨g.val, constantExtensionDomain_le G a L g.property⟩,
      (mem_constantExtensionDomain G a L
        ⟨g.val, constantExtensionDomain_le G a L g.property⟩).mp g.property⟩)

private theorem extensionRestrictionDomain_le (H : OpenSubgroup Γ) :
    constantExtensionDomain G a (constantRestrictionDomain G a H) ≤ H := by
  rintro x ⟨g, hg, rfl⟩
  change (a.symm (a g)).val ∈ H at hg
  rw [a.symm_apply_apply] at hg
  exact hg

private theorem le_restrictionExtensionDomain (J : OpenSubgroup Δ) :
    J ≤ constantRestrictionDomain G a (constantExtensionDomain G a J) := by
  intro x hx
  change (a.symm x).val ∈ constantExtensionDomain G a J
  apply (mem_constantExtensionDomain G a J (a.symm x)).mpr
  rw [a.apply_symm_apply]
  exact hx

theorem sameGerm_constantExtension_constantRestriction {H : OpenSubgroup Γ}
    (s : ArithmeticSection π H) :
    SameGerm (constantExtension π G a (constantRestriction π G a s)) s := by
  refine ⟨constantExtensionDomain G a (constantRestrictionDomain G a H),
    le_rfl, extensionRestrictionDomain_le G a H, ?_⟩
  intro g
  apply congrArg s.hom
  apply Subtype.ext
  exact congrArg (fun x : G => x.val) (a.symm_apply_apply
    ⟨g.val, constantExtensionDomain_le G a (constantRestrictionDomain G a H) g.property⟩)

theorem sameGerm_constantRestriction_constantExtension {J : OpenSubgroup Δ}
    (s : ArithmeticSection (reparametrizedArithmetic π G a) J) :
    SameGerm (constantRestriction π G a (constantExtension π G a s)) s := by
  refine ⟨J, le_restrictionExtensionDomain G a J, le_rfl, ?_⟩
  intro g
  apply Subtype.ext
  apply congrArg (fun h : J => (s.hom h).val)
  apply Subtype.ext
  exact a.apply_symm_apply g.val

/-- The exact inverse pair of maps on raw section germs associated with
the specified finite constant subgroup and its arithmetic identification. -/
def constantQuasiSectionEquiv :
    QuasiSection π ≃ QuasiSection (reparametrizedArithmetic π G a) where
  toFun := Quotient.map
    (fun s => ⟨constantRestrictionDomain G a s.1, constantRestriction π G a s.2⟩)
    (fun _ _ h => h.constantRestriction π G a)
  invFun := Quotient.map
    (fun s => ⟨constantExtensionDomain G a s.1, constantExtension π G a s.2⟩)
    (fun _ _ h => h.constantExtension π G a)
  left_inv q := Quotient.inductionOn q fun s =>
    Quotient.sound (sameGerm_constantExtension_constantRestriction π G a s.2)
  right_inv q := Quotient.inductionOn q fun s =>
    Quotient.sound (sameGerm_constantRestriction_constantExtension π G a s.2)

theorem constantQuasiSectionEquiv_apply {H : OpenSubgroup Γ}
    (s : ArithmeticSection π H) :
    constantQuasiSectionEquiv π G a s.quasiSection =
      (constantRestriction π G a s).quasiSection := rfl

theorem constantQuasiSectionEquiv_symm_apply {J : OpenSubgroup Δ}
    (s : ArithmeticSection (reparametrizedArithmetic π G a) J) :
    (constantQuasiSectionEquiv π G a).symm s.quasiSection =
      (constantExtension π G a s).quasiSection := rfl

/-- On a section defined on the chosen constant subgroup, the germ map
agrees with the original full reparametrized section. -/
theorem constantQuasiSectionEquiv_reparametrizedSection (s : ArithmeticSection π G) :
    constantQuasiSectionEquiv π G a s.quasiSection =
      (s.reparametrizedSection a).quasiSection := by
  apply Quotient.sound
  exact ⟨constantRestrictionDomain G a G, le_rfl, le_top, fun _ => rfl⟩

/-- Every germ with a representative in an original subgroup corresponds
to a germ with a representative in its actual arithmetic inverse image.
The inverse direction uses the open image domain, so no extension of a
section to a larger arithmetic domain is assumed. -/
theorem constantQuasiSectionEquiv_mem_subgroupFamily_iff (D : Subgroup P)
    (q : QuasiSection π) :
    (∃ (J : OpenSubgroup Δ)
      (s : ArithmeticSection (reparametrizedArithmetic π G a) J),
      s.quasiSection = constantQuasiSectionEquiv π G a q ∧
      s.hom.toMonoidHom.range ≤ D.comap (arithmeticPreimage π G).toSubgroup.subtype) ↔
    (∃ (H : OpenSubgroup Γ) (s : ArithmeticSection π H),
      s.quasiSection = q ∧ s.hom.toMonoidHom.range ≤ D) := by
  constructor
  · rintro ⟨J, s, hsq, hsD⟩
    refine ⟨constantExtensionDomain G a J, constantExtension π G a s, ?_, ?_⟩
    · exact (congrArg (constantQuasiSectionEquiv π G a).symm hsq).trans
        ((constantQuasiSectionEquiv π G a).symm_apply_apply q)
    · rintro x ⟨g, rfl⟩
      exact hsD ⟨constantExtensionDomainHom G a J g, rfl⟩
  · rintro ⟨H, s, hsq, hsD⟩
    refine ⟨constantRestrictionDomain G a H, constantRestriction π G a s,
      congrArg (constantQuasiSectionEquiv π G a) hsq, ?_⟩
    rintro x ⟨g, rfl⟩
    exact hsD ⟨constantRestrictionDomainHom G a H g, rfl⟩

/-- Marked transport preserves the existence of an actual representative
in a subgroup, with the inverse image taken under that same marked map. -/
theorem transportQuasiSection_mem_subgroupFamily_iff
    {Q : Type*} [Group Q] [TopologicalSpace Q] {π' : Q →ₜ* Γ}
    (e : P ≃ₜ* Q) (he : ∀ x, π' (e x) = π x)
    (D : Subgroup Q) (q : QuasiSection π) :
    (∃ (H : OpenSubgroup Γ) (s : ArithmeticSection π' H),
      s.quasiSection = transportQuasiSection e he q ∧
      s.hom.toMonoidHom.range ≤ D) ↔
    (∃ (H : OpenSubgroup Γ) (s : ArithmeticSection π H),
      s.quasiSection = q ∧ s.hom.toMonoidHom.range ≤ D.comap e.toMonoidHom) := by
  constructor
  · rintro ⟨H, t, htq, htD⟩
    let s := (transportEquiv e he (G := H)).symm t
    have hs : s.transport e he = t := (transportEquiv e he).apply_symm_apply t
    refine ⟨H, s, ?_, ?_⟩
    · apply (transportQuasiSectionEquiv e he).injective
      exact (congrArg quasiSection hs).trans htq
    · rintro x ⟨g, rfl⟩
      change e (s.hom g) ∈ D
      have hvalue : e (s.hom g) = t.hom g :=
        congrArg (fun r : ArithmeticSection π' H => r.hom g) hs
      rw [hvalue]
      exact htD ⟨g, rfl⟩
  · rintro ⟨H, s, hsq, hsD⟩
    refine ⟨H, s.transport e he, congrArg (transportQuasiSection e he) hsq, ?_⟩
    rintro x ⟨g, rfl⟩
    exact hsD ⟨g, rfl⟩

end AnabelianGeometry.FiniteField.ArithmeticSection
