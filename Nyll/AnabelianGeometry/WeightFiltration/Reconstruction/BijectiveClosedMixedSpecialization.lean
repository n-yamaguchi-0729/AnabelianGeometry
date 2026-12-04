/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationFiniteCriterionTransport
public import Nyll.ProCGroups.Abelian.SigmaMixedSpecializationAbelianization
public import Nyll.ProCGroups.Abelian.SigmaMixedMap

/-! # Mixed specialization with a bijective closed fibre comparison -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u

variable {A B S G : Type u}
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]
  [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [CompactSpace S] [T2Space S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (sigma : Set ℕ)

/-- A bijective closed mixed comparison determines the relative lift of
the projection on the closed representatives. -/
def relativeMixedLiftOfBijectiveClosedFibre
    (b : B →ₜ* S) (q : B →ₜ* G)
    (hb : Function.Bijective (MixedAbelianProSigma.map sigma b)) :
    Quotient (G := S) sigma →ₜ* Quotient (G := G) sigma :=
  let m := MixedAbelianProSigma.map sigma b
  let e := ContinuousMulEquiv.ofBijectiveCompactToT2 m.toMonoidHom m.continuous hb
  (MixedAbelianProSigma.map sigma q).comp (ContinuousMonoidHom.toContinuousMonoidHom e.symm)

/-- Compose the relative lift with the pointed generic map. -/
def mixedSpecializationOfBijectiveClosedFibre
    (α : A →ₜ* S) (b : B →ₜ* S) (q : B →ₜ* G)
    (hb : Function.Bijective (MixedAbelianProSigma.map sigma b)) :
    Quotient (G := A) sigma →ₜ* Quotient (G := G) sigma :=
  (relativeMixedLiftOfBijectiveClosedFibre sigma b q hb).comp (MixedAbelianProSigma.map sigma α)

/-- The relative lift has the prescribed value on each closed representative. -/
theorem relativeMixedLiftOfBijectiveClosedFibre_apply_mk
    (b : B →ₜ* S) (q : B →ₜ* G)
    (hb : Function.Bijective (MixedAbelianProSigma.map sigma b)) (v : B) :
    relativeMixedLiftOfBijectiveClosedFibre sigma b q hb (MixedAbelianProSigma.mk sigma (b v)) =
      MixedAbelianProSigma.mk sigma (q v) := by
  let m := MixedAbelianProSigma.map sigma b
  let e := ContinuousMulEquiv.ofBijectiveCompactToT2 m.toMonoidHom m.continuous hb
  have he (z) : e z = m z :=
    ContinuousMulEquiv.ofBijectiveCompactToT2_apply m.toMonoidHom m.continuous hb z
  change MixedAbelianProSigma.map sigma q (e.symm (MixedAbelianProSigma.mk sigma (b v))) = _
  rw [← MixedAbelianProSigma.map_apply_mk sigma b, ← he, e.symm_apply_apply,
    MixedAbelianProSigma.map_apply_mk]

/-- Transport the original pointed closed-fibre triangle to the same
specialization with values in the native mixed quotient. -/
theorem mixedSpecializationOfBijectiveClosedFibre_eq_postcomp
    (α : A →ₜ* S) (b : B →ₜ* S) (q : B →ₜ* G)
    (hb : Function.Bijective (MixedAbelianProSigma.map sigma b))
    (sp₀ : Quotient (G := A) sigma →ₜ* Quotient (G := B) sigma)
    (hsp₀ : (MixedAbelianProSigma.map sigma b).comp sp₀ = MixedAbelianProSigma.map sigma α) :
    mixedSpecializationOfBijectiveClosedFibre sigma α b q hb =
      (MixedAbelianProSigma.map sigma q).comp sp₀ := by
  let m := MixedAbelianProSigma.map sigma b
  let e := ContinuousMulEquiv.ofBijectiveCompactToT2 m.toMonoidHom m.continuous hb
  apply ContinuousMonoidHom.ext
  intro z
  change MixedAbelianProSigma.map sigma q (e.symm (MixedAbelianProSigma.map sigma α z)) =
    MixedAbelianProSigma.map sigma q (sp₀ z)
  have he : e (sp₀ z) = MixedAbelianProSigma.map sigma α z :=
    (ContinuousMulEquiv.ofBijectiveCompactToT2_apply m.toMonoidHom m.continuous hb _).trans
      (DFunLike.congr_fun hsp₀ z)
  rw [← he, e.symm_apply_apply]

/-- For a closed projection which is an isomorphism, the same pointed
mixed map preserves the finite criterion of the generic fibre. -/
theorem mixedSpecializationOfBijectiveClosedFibre_bijective_and_finiteCriterion
    {T : Type u} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
    (a : A →ₜ* T) (b : B →ₜ* S) (Q : B ≃ₜ* G) (e : T ≃ₜ* S)
    (ha : Function.Bijective (MixedAbelianProSigma.map sigma a))
    (hb : Function.Bijective (MixedAbelianProSigma.map sigma b))
    (hc : FiniteSpecializationFactorCriterion (MixedAbelianProSigma.map sigma a)) :
    let α := (ContinuousMonoidHom.toContinuousMonoidHom e).comp a
    let sp := mixedSpecializationOfBijectiveClosedFibre sigma α b
      (ContinuousMonoidHom.toContinuousMonoidHom Q) hb
    Function.Bijective sp ∧ FiniteSpecializationFactorCriterion sp := by
  intro α sp
  let m := MixedAbelianProSigma.map sigma b
  let E := ContinuousMulEquiv.ofBijectiveCompactToT2 m.toMonoidHom m.continuous hb
  let D := (MixedAbelianProSigma.congr sigma e).trans
    (E.symm.trans (MixedAbelianProSigma.congr sigma Q))
  have hSp : sp = (ContinuousMonoidHom.toContinuousMonoidHom D).comp
      (MixedAbelianProSigma.map sigma a) := by
    apply ContinuousMonoidHom.ext
    intro z
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma A) z
    change MixedAbelianProSigma.map sigma (ContinuousMonoidHom.toContinuousMonoidHom Q)
      (E.symm (MixedAbelianProSigma.map sigma α (MixedAbelianProSigma.mk sigma v))) =
      D (MixedAbelianProSigma.map sigma a (MixedAbelianProSigma.mk sigma v))
    rw [MixedAbelianProSigma.map_apply_mk, MixedAbelianProSigma.map_apply_mk]
    change _ = MixedAbelianProSigma.congr sigma Q
      (E.symm (MixedAbelianProSigma.congr sigma e (MixedAbelianProSigma.mk sigma (a v))))
    rw [MixedAbelianProSigma.congr_apply_mk]
    rfl
  rw [hSp]
  exact ⟨D.bijective.comp ha, finiteSpecializationFactorCriterion_postcomp_equiv _ D hc⟩

/-- The full abelianization uses the very same relative lift and generic path. -/
theorem mixedSpecializationOfBijectiveClosedFibre_abelianization
    (α : A →ₜ* S) (b : B →ₜ* S) (q : B →ₜ* G)
    (hb : Function.Bijective (MixedAbelianProSigma.map sigma b))
    (hs : Function.Surjective b) (r : S →ₜ* TopologicalAbelianization G)
    (hr : ∀ v, r (b v) = TopologicalAbelianization.mk G (q v)) :
    let sp := mixedSpecializationOfBijectiveClosedFibre sigma α b q hb
    (TopologicalAbelianization.map sp).comp
        (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)) =
      (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp
        (TopologicalAbelianization.lift (r.comp α)) := by
  intro sp
  let v := relativeMixedLiftOfBijectiveClosedFibre sigma b q hb
  let u := v.comp (MixedAbelianProSigma.mk sigma)
  let m := MixedAbelianProSigma.mk (G := G) sigma
  let mη := MixedAbelianProSigma.mk (G := A) sigma
  have hComp : sp.comp mη = u.comp α :=
    ContinuousMonoidHom.ext fun z => congrArg v (MixedAbelianProSigma.map_apply_mk sigma α z)
  have hAb : (TopologicalAbelianization.mkₜ _).comp u =
      (TopologicalAbelianization.map m).comp r := by
    apply ContinuousMonoidHom.ext
    intro z
    obtain ⟨v, rfl⟩ := hs z
    change TopologicalAbelianization.mk _ (u (b v)) = TopologicalAbelianization.map m (r (b v))
    rw [show u (b v) = m (q v) from relativeMixedLiftOfBijectiveClosedFibre_apply_mk sigma b q hb v,
      hr, TopologicalAbelianization.map_apply_mk]
  exact abelianizationMap_specialization_comp mη m α u sp hComp r hAb

end AnabelianGeometry.WeightFiltration
