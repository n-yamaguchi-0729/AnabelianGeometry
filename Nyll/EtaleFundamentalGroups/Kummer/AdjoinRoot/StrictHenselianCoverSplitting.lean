/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.Residue
public import Nyll.SchemeTheory.FiniteEtale.Algebra.HenselianBaseChange
public import Nyll.SchemeTheory.RingTheory.Henselian.ModuleFinite
public import Mathlib.RingTheory.TensorProduct.Pi

/-! # Splitting the actual finite étale cover over a strictly Henselian chart -/

public section

noncomputable section

open CategoryTheory Polynomial
open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

/-- A finite étale algebra over a strictly Henselian local ring splits into
copies of the base indexed by the points of its closed fibre. The lifted
evaluation reduces to evaluation at the specified point of that fibre. -/
theorem exists_finiteEtale_strictHenselian_algEquiv_pi
    (R A : Type u) [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] [CommRing A] [Algebra R A]
    [Module.Finite R A] [Algebra.Etale R A] :
    let k := IsLocalRing.ResidueField R
    let I := PrimeSpectrum (k ⊗[R] A)
    ∃ e : A ≃ₐ[R] (I → R), ∀ a i,
      algebraMap R k (e a i) = Algebra.FormallyEtale.equivPiOfIsSepClosed k (k ⊗[R] A)
        ((1 : k) ⊗ₜ[R] a) i := by
  classical
  intro k I
  let X := CommAlgCat.FiniteEtale.of R A
  let F := CommAlgCat.FiniteEtale.baseChange R k
  let : F.IsEquivalence := CommAlgCat.FiniteEtale.baseChange_isEquivalence_of_henselian
    (IsLocalRing.maximalIdeal R)
  let : IsArtinianRing (k ⊗[R] A) := inferInstanceAs (IsArtinianRing (F.obj X))
  let : Fintype I := Fintype.ofFinite I
  let Y := CommAlgCat.FiniteEtale.of R (I → R)
  let eClosed := Algebra.FormallyEtale.equivPiOfIsSepClosed k (k ⊗[R] A)
  let eProduct := Algebra.TensorProduct.piScalarRight R k k I
  let eF : F.obj X ≅ F.obj Y := CommAlgCat.FiniteEtale.isoMk (eClosed.trans eProduct.symm)
  let eLift := F.preimageIso eF
  let e := CommAlgCat.algEquivOfIso ((CommAlgCat.finiteEtale R).ι.mapIso eLift)
  refine ⟨e, ?_⟩
  intro a i
  have he : F.map eLift.hom = eF.hom := F.map_preimage eF.hom
  have h := congrArg (fun (f : F.obj X ⟶ F.obj Y) ↦ f.hom.hom ((1 : k) ⊗ₜ[R] a)) he
  change (1 : k) ⊗ₜ[R] e a = eProduct.symm (eClosed ((1 : k) ⊗ₜ[R] a)) at h
  have hval := congrArg (fun z : k ⊗[R] (I → R) ↦ eProduct z i) h
  rw [AlgEquiv.apply_symm_apply] at hval
  have hProduct : eProduct ((1 : k) ⊗ₜ[R] e a) i = algebraMap R k (e a i) := by
    change (Algebra.TensorProduct.piScalarRight R k k I) ((1 : k) ⊗ₜ[R] e a) i = _
    exact (Algebra.TensorProduct.piScalarRight_tmul_apply R k k (ι := I) 1 (e a) i).trans
      (by rw [Algebra.smul_def, mul_one])
  exact hProduct.symm.trans hval

/-- Finite étale algebras on a positive root chart at a strictly Henselian
point split with the same closed-fibre indexing. The root chart itself
is strictly Henselian since it is finite local and preserves the residue field. -/
theorem exists_finiteEtale_strictHenselian_adjoinRoot_algEquiv_pi
    (R A : Type u) [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] [CommRing A]
    (a : R) (ha : a ∈ IsLocalRing.maximalIdeal R) (n : ℕ) (hn : 0 < n) :
    let D := AdjoinRoot (X ^ n - C a)
    let : IsLocalRing D := isLocalRing_adjoinRoot_X_pow_sub_C hn ha
    let : IsSepClosed (IsLocalRing.ResidueField D) :=
      isSepClosed_residueField_adjoinRoot_X_pow_sub_C hn ha
    ∀ [Algebra D A] [Module.Finite D A] [Algebra.Etale D A],
      let k := IsLocalRing.ResidueField D
      let I := PrimeSpectrum (k ⊗[D] A)
      ∃ e : A ≃ₐ[D] (I → D), ∀ x i,
        algebraMap D k (e x i) = Algebra.FormallyEtale.equivPiOfIsSepClosed k (k ⊗[D] A)
          ((1 : k) ⊗ₜ[D] x) i := by
  intro D hD hDsep aDA hFinite hEtale
  let : Module.Finite R D := (monic_X_pow_sub_C a hn.ne').finite_adjoinRoot
  let : HenselianLocalRing D := HenselianLocalRing.of_moduleFinite_of_isLocalRing (R := R)
  exact exists_finiteEtale_strictHenselian_algEquiv_pi D A

end EtaleFundamentalGroups.Kummer
