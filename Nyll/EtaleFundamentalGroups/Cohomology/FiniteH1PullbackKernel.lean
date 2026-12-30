/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1ProperSpecialization
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualFiniteDescent

/-! # Descent of finite cohomology classes along the original fibre map -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups.Cohomology

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

universe u

/-- A class on a connected scheme descends along a surjective map of
fundamental groups precisely when its character kills the original kernel. -/
theorem exists_constantFiniteH1_lift_iff_ker_le
    {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (A : AddCommGrpCat.{u}) [Finite A]
    (hf : Function.Surjective (FiniteEtale.fundamentalGroupHom f x))
    (a : Sheaf.H ((constantSheaf X.smallEtaleTopology AddCommGrpCat).obj A) 1) :
    let : TopologicalSpace (Multiplicative A) := ⊥
    (∃ b, constantCohomologyPullback f A 1 b = a) ↔
      (FiniteEtale.fundamentalGroupHom f x).toMonoidHom.ker ≤
        (h1Character A x a).toMonoidHom.ker := by
  intro topology
  let φ := FiniteEtale.fundamentalGroupHom f x
  let χ := h1Character A x a
  constructor
  · rintro ⟨b, rfl⟩ g hg
    change h1Character A x (constantCohomologyPullback f A 1 b) g = 1
    rw [← DFunLike.congr_fun (h1Character_schemePullback f A x b) g]
    change h1Character A (x ≫ f) b (φ g) = 1
    rw [show φ g = 1 from hg, map_one]
  · intro h
    let e := QuotientGroup.quotientKerEquivOfSurjective φ.toMonoidHom hf
    have he : Continuous e :=
      (QuotientGroup.isQuotientMap_mk φ.toMonoidHom.ker).continuous_iff.mpr (by
        change Continuous φ
        exact φ.continuous_toFun)
    have hei : Continuous e.symm :=
      Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) he
    let χQ := ProCGroups.QuotientGroup.liftₜ φ.toMonoidHom.ker χ h
    let ψ : Aut (FiniteEtale.fiber (x ≫ f)) →ₜ* Multiplicative A :=
      ⟨χQ.toMonoidHom.comp e.symm.toMonoidHom, χQ.continuous_toFun.comp hei⟩
    obtain ⟨b, hb⟩ := h1Character_surjective A (x ≫ f) ψ
    refine ⟨b, h1Character_injective A x ?_⟩
    rw [← h1Character_schemePullback f A x b, hb]
    apply ContinuousMonoidHom.ext
    intro g
    change χQ (e.symm (e (QuotientGroup.mk' φ.toMonoidHom.ker g))) = χ g
    rw [e.symm_apply_apply]
    exact ProCGroups.QuotientGroup.liftₜ_apply_mk ..

/-- A prime-to-residue-characteristic kernel condition lifts all original
finite constant classes of order prime to the residue characteristic. -/
theorem constantFiniteH1Pullback_surjective_of_primeToResidualKernel
    {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (A : AddCommGrpCat.{u}) [Finite A] {p : ℕ}
    (hcop : Nat.Coprime p (Nat.card A)) (hp : p.Prime)
    (hf : Function.Surjective (FiniteEtale.fundamentalGroupHom f x))
    (hker : (FiniteEtale.fundamentalGroupHom f x).toMonoidHom.ker ≤
      ProCGroups.ProC.proCResidualCore (ProCGroups.FiniteGroupClass.sigmaGroup ({p}ᶜ : Set ℕ))
        (Aut (FiniteEtale.fiber x))) :
    Function.Surjective (constantCohomologyPullback f A 1) := by
  let : TopologicalSpace (Multiplicative A) := ⊥
  let : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
  let S := ({p}ᶜ : Set ℕ)
  let B := ULift.{u + 1} (Multiplicative A)
  let hS := ProCGroups.FiniteGroupClass.sigmaGroup_fullFormation S
  have hA : ProCGroups.FiniteGroupClass.sigmaGroup S B := by
    refine ⟨inferInstance, ?_⟩
    intro q _ hq hqd
    have hqp : q = p := not_not.mp hq
    have hcard : Nat.card B = Nat.card A :=
      Nat.card_congr (Equiv.ulift.trans Multiplicative.toAdd)
    rw [hqp, hcard] at hqd
    exact (hp.coprime_iff_not_dvd.mp hcop) hqd
  intro a
  let χ := h1Character A x a
  let χ₀ : Aut (FiniteEtale.fiber x) →ₜ* B :=
    ⟨MulEquiv.ulift.symm.toMonoidHom.comp χ.toMonoidHom, continuous_uliftUp.comp χ.continuous_toFun⟩
  have hχ := ProCGroups.ProC.proCResidualCore_le_ker_of_continuousMonoidHom_to_proC
    hS.hereditary χ₀ (ProCGroups.ProC.HasOpenNormalBasisInClass.of_finite_discrete
      hS.melnikovFormation.formation.quotientClosed hA)
  apply (exists_constantFiniteH1_lift_iff_ker_le f x A hf a).mpr
  intro g hg
  exact congrArg ULift.down (show χ₀ g = 1 from hχ (hker hg))

end EtaleFundamentalGroups.Cohomology
