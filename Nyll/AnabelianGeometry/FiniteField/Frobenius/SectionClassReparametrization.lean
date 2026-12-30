/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantFieldSection
public import Nyll.AnabelianGeometry.FiniteField.Frobenius.SectionFrobeniusEquivalence
public import Nyll.ProCGroups.Topologies.OpenSubgroup

/-! # Geometric section classes in the restricted arithmetic group -/

@[expose] public section

open ProCGroups

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u v w

variable {P : Type u} {Γ : Type v} {Γ' : Type w}
  [Group P] [Group Γ] [Group Γ'] [TopologicalSpace P] [TopologicalSpace Γ] [TopologicalSpace Γ']
  (π : P →ₜ* Γ) (G : OpenSubgroup Γ) (e : G ≃ₜ* Γ')

local notation "R" => reparametrizedArithmetic π G e
local notation "G'" => (⊤ : OpenSubgroup Γ')

/-- Reparametrizing with the original open constant subgroup preserves and
reflects geometric conjugacy of actual sections. -/
theorem reparametrizedSection_geometricConjugate_iff (s t : ArithmeticSection π G) :
    (geometricConjugacySetoid R G').r (s.reparametrizedSection e) (t.reparametrizedSection e) ↔
      (geometricConjugacySetoid π G).r s t := by
  constructor
  · rintro ⟨c, hc⟩
    have hR : R c.val = 1 := c.property
    have hπ : π c.val.val = 1 := by
      have h := e.injective (hR.trans (map_one e).symm)
      exact congrArg Subtype.val h
    refine ⟨⟨c.val.val, hπ⟩, fun g => ?_⟩
    have h := congrArg (fun z : arithmeticPreimage π G => z.val) (hc ⟨e g, by trivial⟩)
    change t.hom (e.symm (e g)) =
      c.val.val * s.hom (e.symm (e g)) * c.val.val⁻¹ at h
    rw [e.symm_apply_apply] at h
    exact h
  · rintro ⟨c, hc⟩
    have hm : c.val ∈ arithmeticPreimage π G := by
      change π c.val ∈ G
      have hc₁ : π c.val = 1 := c.property
      rw [hc₁]
      exact G.one_mem
    let c' : arithmeticPreimage π G := ⟨c.val, hm⟩
    have hR : R c' = 1 := by
      have h : restrictedArithmetic π G c' = 1 := Subtype.ext c.property
      change e (restrictedArithmetic π G c') = 1
      rw [h, map_one]
    refine ⟨⟨c', hR⟩, fun g => ?_⟩
    apply Subtype.ext
    exact hc (e.symm g.val)

/-- A section of the reparametrized native group gives a section of the
original arithmetic group over the marked open subgroup. -/
noncomputable def sectionOfReparametrized (s : ArithmeticSection R G') : ArithmeticSection π G where
  hom :=
    let a := ContinuousMonoidHom.ofClass
      (e.trans (OpenSubgroup.topContinuousMulEquiv Γ').symm)
    let i : arithmeticPreimage π G →ₜ* P :=
      ⟨(arithmeticPreimage π G).toSubgroup.subtype, continuous_subtypeVal⟩
    i.comp (s.hom.comp a)
  over g := by
    let z : G' := ⟨e g, by trivial⟩
    have h : e (restrictedArithmetic π G (s.hom z)) = e g := s.over z
    exact congrArg Subtype.val (e.injective h)

/-- Inverting the change of labels retains every actual value in the native
preimage. -/
theorem reparametrizedSection_sectionOfReparametrized (s : ArithmeticSection R G') :
    (sectionOfReparametrized π G e s).reparametrizedSection e = s := by
  apply ArithmeticSection.ext
  ext g
  change (s.hom ⟨e (e.symm g.val), by trivial⟩).val = (s.hom g).val
  exact congrArg (fun z : G' => (s.hom z).val) (Subtype.ext (e.apply_symm_apply g.val))

/-- The original open subgroup and the reparametrized native group have
canonically equivalent sets of geometric section classes. -/
noncomputable def geometricSectionClassesReparametrizationEquiv :
    Quotient (geometricConjugacySetoid π G) ≃ Quotient (geometricConjugacySetoid R G') := by
  let f := Quotient.map (fun s : ArithmeticSection π G => s.reparametrizedSection e)
    (fun s t h => (reparametrizedSection_geometricConjugate_iff π G e s t).mpr h)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y (fun s t h => ?_)
    exact Quotient.sound ((reparametrizedSection_geometricConjugate_iff π G e s t).mp
      (Quotient.exact h))
  · intro x
    refine Quotient.inductionOn x (fun s => ?_)
    refine ⟨Quotient.mk _ (sectionOfReparametrized π G e s), ?_⟩
    exact congrArg (Quotient.mk (geometricConjugacySetoid R G'))
      (reparametrizedSection_sectionOfReparametrized π G e s)

/-- The inverse change of labels sends each native class to the class of
the section it defines over the original open subgroup. -/
theorem geometricSectionClassesReparametrizationEquiv_symm_apply
    (s : ArithmeticSection R G') :
    (geometricSectionClassesReparametrizationEquiv π G e).symm (Quotient.mk _ s) =
      Quotient.mk _ (sectionOfReparametrized π G e s) := by
  apply (geometricSectionClassesReparametrizationEquiv π G e).injective
  rw [Equiv.apply_symm_apply]
  change Quotient.mk _ s = Quotient.mk _ ((sectionOfReparametrized π G e s).reparametrizedSection e)
  exact congrArg (Quotient.mk _) (reparametrizedSection_sectionOfReparametrized π G e s).symm

end AnabelianGeometry.FiniteField.ArithmeticSection
