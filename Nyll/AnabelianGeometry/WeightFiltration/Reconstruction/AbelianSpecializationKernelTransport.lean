/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence
public import Nyll.ProCGroups.Abelian.AbelianKernelPrimary
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualEquivalence
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualPrimeExclusion

/-! # The total abelian specialization kernel under fibre comparison -/

@[expose] public section

open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

universe u

/-- Relabelling the actual closed abelian group preserves the primary
specialization kernel on the source quotient. -/
theorem primaryQuotientMap_postcomp_equiv_eq_one_iff
    {A B C : Type u} [CommGroup A] [CommGroup B] [CommGroup C]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup C]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    [CompactSpace C] [T2Space C] [TotallyDisconnectedSpace C]
    (p : ℕ) [Fact p.Prime] (f : A →ₜ* B) (e : B ≃ₜ* C)
    (z : A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A) :
    primaryQuotientMap p ((ContinuousMonoidHom.toContinuousMonoidHom e).comp f) z = 1 ↔
      primaryQuotientMap p f z = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (proCResidualCore (FiniteGroupClass.pGroup p) A) z
  rw [primaryQuotientMap_apply_mk, primaryQuotientMap_apply_mk]
  let E := residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p) e
  change E (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) B) (f a)) = 1 ↔ _
  exact map_eq_one_iff E E.injective

variable {A₁ A₂ B₁ B₂ : Type u} [CommGroup A₁] [CommGroup A₂] [CommGroup B₁] [CommGroup B₂]
  [TopologicalSpace A₁] [TopologicalSpace A₂] [TopologicalSpace B₁] [TopologicalSpace B₂]
  [IsTopologicalGroup A₁] [IsTopologicalGroup B₁]
  [CompactSpace A₁] [CompactSpace B₁] [T2Space A₁] [T2Space B₁]
  [TotallyDisconnectedSpace A₁] [TotallyDisconnectedSpace B₁]

/-- If the strictly local comparison is injective at every prime, the
abelian specialization of the original fibres has trivial kernel. -/
theorem abelianSpecialization_ker_eq_bot_of_primaryComparison
    (f : A₁ →ₜ* B₁) (g : A₂ →ₜ* B₂) (e : A₁ ≃ₜ* A₂) (d : B₁ ≃ₜ* B₂)
    (h : ∀ x, g (e x) = d (f x))
    (hprim : ∀ l : ℕ, ∀ [Fact l.Prime], Function.Injective (primaryQuotientMap l f)) :
    g.ker = ⊥ := by
  have hf := injective_of_primaryQuotientMap_injective f hprim
  apply (MonoidHom.ker_eq_bot_iff g.toMonoidHom).mpr
  intro u v huv
  obtain ⟨x, rfl⟩ := e.surjective u
  obtain ⟨y, rfl⟩ := e.surjective v
  exact congrArg e (hf (d.injective ((h x).symm.trans (huv.trans (h y)))))

/-- If the strictly local comparison is injective at every prime away from the
residue characteristic, the original abelian specialization kernel is pro-p
and vanishes in each prime-to-p quotient. -/
theorem abelianSpecialization_proP_ker_of_primaryComparison
    [IsTopologicalGroup A₂]
    (f : A₁ →ₜ* B₁) (g : A₂ →ₜ* B₂) (e : A₁ ≃ₜ* A₂) (d : B₁ ≃ₜ* B₂)
    (h : ∀ x, g (e x) = d (f x)) (p : ℕ) [Fact p.Prime]
    (hprim : ∀ l : ℕ, ∀ [Fact l.Prime], l ≠ p → Function.Injective (primaryQuotientMap l f)) :
    HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) g.ker ∧
      g.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup ({p}ᶜ : Set ℕ)) A₂ := by
  let m := (ContinuousMonoidHom.toContinuousMonoidHom d.symm).comp g
  have hm : m.toMonoidHom.ker = g.toMonoidHom.ker :=
    MonoidHom.ker_comp_of_injective g.toMonoidHom d.symm.toMonoidHom d.symm.injective
  let E := kernelContinuousMulEquiv e f.toMonoidHom m.toMonoidHom (fun x => by
    change d.symm (g (e x)) = f x
    rw [h, d.symm_apply_apply])
  have hmProP := HasOpenNormalBasisInClass.ofContinuousMulEquiv
    (proP_ker_of_primaryQuotientMap_injective f p hprim) E
  have hProP : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) g.ker :=
    hm ▸ hmProP
  exact ⟨hProP, subgroup_le_sigmaResidualCore_of_proP p (not_not.mpr rfl) g.ker hProP⟩

end AnabelianGeometry.WeightFiltration
