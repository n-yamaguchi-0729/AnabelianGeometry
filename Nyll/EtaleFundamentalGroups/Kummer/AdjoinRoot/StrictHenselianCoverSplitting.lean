/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.Residue
public import StacksFrontier.RingTheory.Henselian.FiniteEtale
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
  let F := CommAlgCat.FiniteEtale.baseChange.{u, u, u} R k
  let : F.IsEquivalence := CommAlgCat.FiniteEtale.isEquivalence_baseChange_residueField R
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

end EtaleFundamentalGroups.Kummer
