/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointGaloisNaturality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceSemilinearNaturality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.SourceIso
public import Nyll.GaloisCohomology.Topology.FiniteFieldAbelian

/-! # Semilinear pushforward of pointed Galois sections -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe uPointAction

/-- Moving an actual finite-field point by a coefficient automorphism and
a scheme map transports its whole Galois section through the specified
pointed pullback. Commutativity is proved in the original finite-base Galois
group; the coefficient automorphism is not assumed to fix E. -/
theorem exists_repointedFieldPointGaloisHom_semilinear_pushforward
    (k E κ Ω : Type uPointAction) [Field k] [Finite k] [Field E] [Field κ] [Field Ω]
    [Algebra k E] [Algebra E κ] [Algebra k κ] [IsScalarTower k E κ]
    [IsSepClosure k κ] [IsSepClosure E κ] [IsSepClosed κ] [IsSepClosed Ω]
    {X : Scheme.{uPointAction}} [IsIntegral X]
    (θ : X ⟶ X) (P Q : Spec (.of E) ⟶ X) (z : Spec (.of Ω) ⟶ X)
    (γ : Gal(κ/k))
    (hpoint : Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ (ξ E κ ≫ Q) =
      (ξ E κ ≫ P) ≫ θ)
    (sP : fiber (ξ E κ ≫ P) ≅ fiber z)
    (t : pullback θ ⋙ fiber z ≅ fiber z) :
    ∃ sQ : fiber (ξ E κ ≫ Q) ≅ fiber z,
      ∀ σ : Gal(κ/E),
        repointedFieldPointGaloisHom E κ Q z sQ σ =
          autHomOfCompIso (pullback θ) t
            (repointedFieldPointGaloisHom E κ P z sP σ) := by
  let x := ξ E κ ≫ P
  let y := ξ E κ ≫ Q
  let e := Scheme.Spec.mapIso γ.toRingEquiv.toCommRingCatIso.op
  let u := eqToIso (congrArg fiber hpoint.symm) ≪≫ (fiberSourceIso y e).symm
  let v : fiber (x ≫ θ) ≅ fiber (z ≫ θ) :=
    (pullbackFiberIso θ x).symm ≪≫
      Functor.isoWhiskerLeft (pullback θ) sP ≪≫ pullbackFiberIso θ z
  let c := pullbackFiberIso θ z
  let d := c.symm ≪≫ t
  let sQ := u.symm ≪≫ v ≪≫ d
  refine ⟨sQ, ?_⟩
  intro σ
  have hcomm (a : κ) : γ (σ a) = σ (γ a) :=
    congrArg (fun δ : Gal(κ/k) => δ a)
      (GaloisCohomology.galois_mul_comm_of_finite_base k κ γ (σ.restrictScalars k))
  have hu : u.conjAut (fundamentalGroupHom θ x
      (fieldSourceAbsoluteGaloisHom E κ P σ)) = fieldSourceAbsoluteGaloisHom E κ Q σ :=
    fieldSourceAbsoluteGaloisHom_semilinear_naturality E E κ κ θ P Q
      γ.toRingEquiv hpoint σ σ hcomm
  have hinv : u.symm.conjAut (fieldSourceAbsoluteGaloisHom E κ Q σ) =
      fundamentalGroupHom θ x (fieldSourceAbsoluteGaloisHom E κ P σ) := by
    rw [← hu]
    exact u.conjAut.symm_apply_apply _
  change (u.symm ≪≫ v ≪≫ d).conjAut (fieldSourceAbsoluteGaloisHom E κ Q σ) =
    autHomOfCompIso (pullback θ) t
      (sP.conjAut (fieldSourceAbsoluteGaloisHom E κ P σ))
  rw [Iso.trans_conjAut, Iso.trans_conjAut, hinv]
  rw [fundamentalGroupHom_conjAut θ x z sP]
  let b := ((Functor.whiskeringLeft _ _ FintypeCat).obj (pullback θ)).mapAut
    (fiber z) (sP.conjAut (fieldSourceAbsoluteGaloisHom E κ P σ))
  have hc : c ≪≫ d = t := by
    change c ≪≫ (c.symm ≪≫ t) = t
    rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  change d.conjAut (c.conjAut b) = t.conjAut b
  exact (Iso.trans_conjAut c d b).symm.trans (congrArg (fun s => s.conjAut b) hc)

end AlgebraicGeometry.FiniteEtale
