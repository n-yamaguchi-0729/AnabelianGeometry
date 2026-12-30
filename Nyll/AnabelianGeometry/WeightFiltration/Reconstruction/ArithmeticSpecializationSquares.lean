/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.KernelRigidity
public import Nyll.ProCGroups.Abelian.AbelianModPower

/-! # Composition and basepoint changes of arithmetic specialization -/

@[expose] public section

open ProCGroups ProCGroups.Abelian AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

variable {G H Gₛ Hₛ Γ Γₛ : Type*}
  [Group G] [Group H] [Group Gₛ] [Group Hₛ] [Group Γ] [Group Γₛ]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Gₛ] [TopologicalSpace Hₛ]
  {p : G →* Γ} {q : H →* Γ} {pₛ : Gₛ →* Γₛ} {qₛ : Hₛ →* Γₛ}

/-- Commutation with the chosen geometric specialization homomorphisms. -/
def IsArithmeticSpecialization
    (s : p.ker →ₜ* pₛ.ker) (t : q.ker →ₜ* qₛ.ker)
    (e : OverQuotientEquiv p q) (eₛ : OverQuotientEquiv pₛ qₛ) : Prop :=
  ∀ x : p.ker, eₛ.val (s x : Gₛ) = (t (kernelContinuousMulEquiv e.val p q e.property x) : Hₛ)

namespace IsArithmeticSpecialization

variable {s : p.ker →ₜ* pₛ.ker} {t : q.ker →ₜ* qₛ.ker}
  {e f : OverQuotientEquiv p q} {eₛ fₛ : OverQuotientEquiv pₛ qₛ}

/-- With center-free residue kernel, the geometric square specifies the entire residue map. -/
theorem unique (he : IsArithmeticSpecialization s t e eₛ) (hf : IsArithmeticSpecialization s t e fₛ)
    (hs : Function.Surjective s) (hcenter : Subgroup.center qₛ.ker = ⊥) :
    eₛ = fₛ := by
  apply eq_of_agreeOnKernel eₛ fₛ hcenter
  intro z
  obtain ⟨x, rfl⟩ := hs z
  exact (he x).trans (hf x).symm

/-- Specialization preserves identity comparisons. -/
protected theorem refl (s : p.ker →ₜ* pₛ.ker) :
    IsArithmeticSpecialization s s (OverQuotientEquiv.refl p) (OverQuotientEquiv.refl pₛ) := by
  intro x
  apply congrArg (fun z : p.ker => (s z : Gₛ))
  exact Subtype.ext rfl

variable {J Jₛ : Type*} [Group J] [Group Jₛ] [TopologicalSpace J] [TopologicalSpace Jₛ]
  {r : J →* Γ} {rₛ : Jₛ →* Γₛ}

/-- Specialization commutes with composition of arithmetic comparisons. -/
protected theorem trans {u : r.ker →ₜ* rₛ.ker}
    {g : OverQuotientEquiv q r} {gₛ : OverQuotientEquiv qₛ rₛ}
    (he : IsArithmeticSpecialization s t e eₛ) (hg : IsArithmeticSpecialization t u g gₛ) :
    IsArithmeticSpecialization s u (e.trans g) (eₛ.trans gₛ) := by
  intro x
  let y := kernelContinuousMulEquiv e.val p q e.property x
  change gₛ.val (eₛ.val (s x : Gₛ)) =
    (u (kernelContinuousMulEquiv (e.trans g).val p r (e.trans g).property x) : Jₛ)
  rw [he x]
  exact (hg y).trans (congrArg (fun z : r.ker => (u z : Jₛ)) (Subtype.ext rfl))

variable {Γ₀ : Type*} [Group Γ₀] {p₀ : J →* Γ₀} {q₀ : Jₛ →* Γ₀}

/-- The geometric specialization squares compose along successive specializations. -/
theorem along {s' : pₛ.ker →ₜ* p₀.ker} {t' : qₛ.ker →ₜ* q₀.ker}
    {e₀ : OverQuotientEquiv p₀ q₀}
    (he : IsArithmeticSpecialization s t e eₛ) (he' : IsArithmeticSpecialization s' t' eₛ e₀) :
    IsArithmeticSpecialization (s'.comp s) (t'.comp t) e e₀ := by
  intro x
  refine (he' (s x)).trans ?_
  apply congrArg (fun z : qₛ.ker => (t' z : Jₛ))
  exact Subtype.ext (he x)

/-- A geometric conjugation specializes to conjugation by the image of its conjugating element. -/
theorem geometricInnerRelated [IsTopologicalGroup Hₛ]
    (he : IsArithmeticSpecialization s t e eₛ) (hf : IsArithmeticSpecialization s t f fₛ)
    (hs : Function.Surjective s) (hcenter : Subgroup.center qₛ.ker = ⊥)
    (h : GeometricInnerRelated e f) : GeometricInnerRelated eₛ fₛ := by
  obtain ⟨c, hc, h⟩ := h
  let z : q.ker := ⟨c, hc⟩
  apply geometricInnerRelated_of_kernel_conjugate eₛ fₛ hcenter (t z : Hₛ) (t z).property
  intro y
  obtain ⟨x, rfl⟩ := hs y
  let yₑ := kernelContinuousMulEquiv e.val p q e.property x
  let y𝒻 := kernelContinuousMulEquiv f.val p q f.property x
  have hz : y𝒻 = z * yₑ * z⁻¹ := Subtype.ext (h x)
  calc
    fₛ.val (s x : Gₛ) = (t y𝒻 : Hₛ) := hf x
    _ = (t z : Hₛ) * (t yₑ : Hₛ) * (t z : Hₛ)⁻¹ := by
      rw [hz, map_mul, map_mul, map_inv]
      rfl
    _ = (t z : Hₛ) * eₛ.val (s x : Gₛ) * (t z : Hₛ)⁻¹ := by rw [he x]

/-- Abelianization preserves the square on the geometric kernels. -/
theorem abelianization [IsTopologicalGroup G] [IsTopologicalGroup H]
    [IsTopologicalGroup Gₛ] [IsTopologicalGroup Hₛ]
    (he : IsArithmeticSpecialization s t e eₛ) :
    let E := TopologicalAbelianization.congr (kernelContinuousMulEquiv e.val p q e.property)
    let Eₛ := TopologicalAbelianization.congr (kernelContinuousMulEquiv eₛ.val pₛ qₛ eₛ.property)
    ∀ x : TopologicalAbelianization p.ker,
      Eₛ (TopologicalAbelianization.map s x) = TopologicalAbelianization.map t (E x) := by
  intro E Eₛ x
  obtain ⟨y, rfl⟩ := TopologicalAbelianization.surjective_mk p.ker x
  exact congrArg (TopologicalAbelianization.mk qₛ.ker) (Subtype.ext (he y))

end IsArithmeticSpecialization

/-- Isomorphisms modulo an invertible integer compose along the specialization chain. -/
theorem abelianModPowerMap_bijective_comp
    {A B C : Type*} [Group A] [Group B] [Group C]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup C]
    (n : ℕ) (s : A →ₜ* B) (t : B →ₜ* C)
    (hs : Function.Bijective (abelianModPowerMap n s))
    (ht : Function.Bijective (abelianModPowerMap n t)) :
    Function.Bijective (abelianModPowerMap n (t.comp s)) := by
  rw [abelianModPowerMap_comp]
  exact ht.comp hs

end AnabelianGeometry.WeightFiltration
