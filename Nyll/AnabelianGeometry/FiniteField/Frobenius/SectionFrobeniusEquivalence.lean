/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.ArithmeticAbelianizationDisplacement
public import Nyll.AnabelianGeometry.FiniteField.PointSections.QuasiSections
public import Nyll.ProCGroups.Generation.Basic
public import Nyll.ProCGroups.Topologies.ArithmeticInnerCorrectionFiberTransport
public import Nyll.ProCGroups.Topologies.OpenSubgroup

/-! # Section classes and the Frobenius fibre

This is the section-class description in Definition 2.1 and equation
`eq:sections-frobenius` of *Metabelian geometry of hyperbolic curves I*.
Conjugacy on the Frobenius fibre is by the kernel of the marked projection.
-/

public section

open ProCGroups ProCGroups.Generation ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u

variable {P Γ : Type*} [Group P] [TopologicalSpace P] [Group Γ] [TopologicalSpace Γ]

/-- Two families of values are equivalent if one kernel element simultaneously
conjugates every value. -/
@[expose] def geometricConjugacySetoidOfValues
    {A I : Type*} (π : P →ₜ* Γ) (value : A → I → P) : Setoid A where
  r a b := ∃ c : π.toMonoidHom.ker, ∀ i, value b i = c.val * value a i * c.val⁻¹
  iseqv := by
    constructor
    · intro a
      refine ⟨1, fun i => ?_⟩
      change value a i = (1 : P) * value a i * 1⁻¹
      rw [one_mul, inv_one, mul_one]
    · rintro a b ⟨c, h⟩
      refine ⟨c⁻¹, fun i => ?_⟩
      change value a i = c.val⁻¹ * value b i * (c.val⁻¹)⁻¹
      rw [h i]
      simp only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    · rintro a b d ⟨c, hab⟩ ⟨e, hbd⟩
      refine ⟨e * c, fun i => ?_⟩
      change value d i = (e.val * c.val) * value a i * (e.val * c.val)⁻¹
      rw [hbd i, hab i, mul_inv_rev]
      simp only [mul_assoc]

/-- Two sections are equivalent if one element of the geometric kernel
conjugates their values on the whole arithmetic subgroup. -/
@[expose] def geometricConjugacySetoid (π : P →ₜ* Γ) (G : OpenSubgroup Γ) :
    Setoid (ArithmeticSection π G) :=
  geometricConjugacySetoidOfValues π (fun s γ => s.hom γ)

/-- Restriction to a smaller arithmetic subgroup descends to geometric
conjugacy classes. -/
@[expose] def restrictGeometricSectionClasses (π : P →ₜ* Γ)
    {G H : OpenSubgroup Γ} (hHG : H ≤ G) :
    Quotient (geometricConjugacySetoid π G) → Quotient (geometricConjugacySetoid π H) :=
  Quotient.map (fun s => s.restrict H hHG) (fun _ _ ⟨c, h⟩ =>
    ⟨c, fun γ => h ⟨γ.val, hHG γ.property⟩⟩)

variable (k κ : Type u) [Field k] [Fintype k] [Field κ]
  [Algebra k κ] [Algebra.IsAlgebraic k κ] [IsAlgClosed κ]
  (π : P →ₜ* Gal(κ/k))

local notation "Frob" => FiniteField.frobeniusAlgEquivOfAlgebraic k κ
local notation "FrobTop" => (⟨Frob, by trivial⟩ : (⊤ : OpenSubgroup Gal(κ/k)))

local instance : IsTopologicalGroup (⊤ : OpenSubgroup Gal(κ/k)) :=
  inferInstanceAs (IsTopologicalGroup ↥((⊤ : OpenSubgroup Gal(κ/k)).toSubgroup))

/-- Arithmetic Frobenius topologically generates the full open subgroup. -/
theorem frobeniusTop_topologicallyGenerates :
    TopologicallyGenerates ({FrobTop} : Set (⊤ : OpenSubgroup Gal(κ/k))) := by
  let e := (OpenSubgroup.topContinuousMulEquiv (Gal(κ/k))).symm
  have he : e Frob = FrobTop := rfl
  simpa only [Set.image_singleton, he] using topologicallyGenerates_continuousMulEquiv_image e
    (finiteField_frobenius_topologicallyGenerates k κ)

variable [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]

/-- Evaluating a continuous section at arithmetic Frobenius identifies the
sections over the full Galois group with the elements over Frobenius. -/
@[expose]
noncomputable def frobeniusLiftEquiv :
    ArithmeticSection π (⊤ : OpenSubgroup Gal(κ/k)) ≃ {x : P // π x = Frob} := by
  refine Equiv.ofBijective (fun s => ⟨s.hom FrobTop, s.over FrobTop⟩) ⟨?_, ?_⟩
  · intro s t h
    have hst : s.hom = t.hom := by
      apply continuousMonoidHom_ext_of_topologicallyGenerates
        (frobeniusTop_topologicallyGenerates k κ)
      intro g hg
      have heq := Set.mem_singleton_iff.mp hg
      subst g
      exact congrArg Subtype.val h
    cases s
    cases t
    cases hst
    rfl
  · rintro ⟨d, hd⟩
    obtain ⟨s, hs, hF⟩ := exists_finiteField_section_through_frobenius k κ π d hd
    let i := ContinuousMonoidHom.toContinuousMonoidHom
      (OpenSubgroup.topContinuousMulEquiv (Gal(κ/k)))
    exact ⟨⟨s.comp i, fun g => hs g.val⟩, Subtype.ext hF⟩

/-- Geometric conjugacy on the elements over arithmetic Frobenius. -/
@[expose] def frobeniusLiftConjugacySetoid : Setoid {x : P // π x = Frob} :=
  geometricConjugacySetoidOfValues π (fun x (_ : Unit) => x.val)

/-- Evaluation at Frobenius identifies geometric conjugacy classes of
sections with geometric conjugacy classes in the Frobenius fibre. -/
@[expose]
noncomputable def geometricSectionFrobeniusEquiv :
    Quotient (geometricConjugacySetoid π (⊤ : OpenSubgroup Gal(κ/k))) ≃
      Quotient (frobeniusLiftConjugacySetoid k κ π) := by
  refine Quotient.congr (frobeniusLiftEquiv k κ π) (fun s t => ?_)
  constructor
  · rintro ⟨c, h⟩
    exact ⟨c, fun _ => h FrobTop⟩
  · rintro ⟨c, h⟩
    let e := ContinuousMonoidHom.toContinuousMonoidHom (specifiedInnerContinuousMulEquiv c.val)
    have he : t.hom = e.comp s.hom := by
      apply continuousMonoidHom_ext_of_topologicallyGenerates
        (frobeniusTop_topologicallyGenerates k κ)
      intro g hg
      have heq := Set.mem_singleton_iff.mp hg
      subst g
      exact h ()
    exact ⟨c, fun g => DFunLike.congr_fun he g⟩

variable [IsMulCommutative π.toMonoidHom.ker]

local notation "deg" =>
  TopologicalAbelianization.lift
    (ContinuousMonoidHom.comp (LocalClassFieldTheory.residueAbsoluteDegreeIn k κ) π)
local notation "degreeOne" => Multiplicative.ofAdd (1 : ClassFormation.ZHat)

/-- For an abelian geometric kernel, two Frobenius lifts are geometrically
conjugate exactly when they have the same arithmetic abelianization. -/
theorem frobeniusLift_conj_iff_abelianization_eq
    (d e : {x : P // π x = Frob}) : (frobeniusLiftConjugacySetoid k κ π).r d e ↔
      TopologicalAbelianization.mk P d.val = TopologicalAbelianization.mk P e.val := by
  let q := TopologicalAbelianization.mk P
  constructor
  · rintro ⟨c, h⟩
    change q d.val = q e.val
    rw [show e.val = c.val * d.val * c.val⁻¹ from h (), map_mul, map_mul, map_inv,
      mul_inv_cancel_comm]
  · intro h
    let a : π.toMonoidHom.ker := ⟨d.val * e.val⁻¹, by
      change π (d.val * e.val⁻¹) = 1
      rw [map_mul, map_inv, d.property, e.property, mul_inv_cancel]⟩
    have ha : a ∈ (q.comp π.toMonoidHom.ker.subtype).ker := by
      change q (d.val * e.val⁻¹) = 1
      rw [map_mul, map_inv, h, mul_inv_cancel]
    rw [finiteField_abelianization_restrict_kernel_eq_displacement k κ π d.val d.property] at ha
    obtain ⟨c, hc⟩ := ha
    have hval : d.val * c.val * d.val⁻¹ * c.val⁻¹ = d.val * e.val⁻¹ := by
      simpa only [conjugationDifference, MonoidHom.coe_mk, OneHom.coe_mk,
        Subgroup.coe_div, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply,
        MulAut.conj_apply, div_eq_mul_inv]
        using congrArg Subtype.val hc
    refine ⟨c, fun _ => ?_⟩
    change e.val = c.val * d.val * c.val⁻¹
    have hinv := congrArg (fun x : P => (d.val⁻¹ * x)⁻¹) hval
    simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_rev, inv_inv] using hinv.symm

/-- The section-class bijection with the degree-one fibre of the actual
arithmetic abelianization. The map is abelianization of Frobenius evaluation. -/
@[expose]
noncomputable def geometricSectionAbelianizedFrobeniusEquiv :
    Quotient (geometricConjugacySetoid π (⊤ : OpenSubgroup Gal(κ/k))) ≃
      {z : TopologicalAbelianization P // deg z = degreeOne} := by
  let q := TopologicalAbelianization.mk P
  let toFiber (d : {x : P // π x = Frob}) :
      {z : TopologicalAbelianization P // deg z = degreeOne} :=
    ⟨q d.val, by
      change LocalClassFieldTheory.residueAbsoluteDegreeIn k κ (π d.val) = degreeOne
      rw [d.property, LocalClassFieldTheory.residueAbsoluteDegreeIn_frobenius]⟩
  let f := Quotient.lift toFiber (fun d e he =>
    Subtype.ext ((frobeniusLift_conj_iff_abelianization_eq k κ π d e).mp he))
  refine (geometricSectionFrobeniusEquiv k κ π).trans
    (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro x y
    induction x, y using Quotient.inductionOn₂ with
    | _ d e =>
      intro he
      exact Quotient.sound ((frobeniusLift_conj_iff_abelianization_eq k κ π d e).mpr
        (congrArg Subtype.val he))
  · rintro ⟨z, hz⟩
    obtain ⟨d, rfl⟩ := TopologicalAbelianization.surjective_mk P z
    have hd : π d = Frob :=
      LocalClassFieldTheory.eq_frobeniusAlgEquivOfAlgebraic_of_residueAbsoluteDegreeIn k κ
        (π d) hz
    exact ⟨Quotient.mk _ ⟨d, hd⟩, rfl⟩

/-- The degree-one class of a representative is its actual abelianized
Frobenius value. -/
theorem geometricSectionAbelianizedFrobeniusEquiv_apply
    (s : ArithmeticSection π (⊤ : OpenSubgroup Gal(κ/k))) :
    (geometricSectionAbelianizedFrobeniusEquiv k κ π (Quotient.mk _ s)).val =
      TopologicalAbelianization.mk P (s.hom FrobTop) := rfl

end AnabelianGeometry.FiniteField.ArithmeticSection
