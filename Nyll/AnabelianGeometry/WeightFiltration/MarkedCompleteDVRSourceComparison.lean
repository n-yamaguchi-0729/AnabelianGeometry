/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRAbelianSpecialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativeSpecializationSourceIso
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence

/-! # Abelian specialization on a re-presented geometric fibre -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

universe u

variable {A A' B : Type u} [CommGroup A] [CommGroup A'] [CommGroup B]
  [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace B]
  [IsTopologicalGroup A] [IsTopologicalGroup A']
  [CompactSpace A] [T2Space A']

/-- The abelian specialization of a re-presented geometric source still
surjects, has pro-p kernel, and has no prime-to-p part in its kernel. -/
private theorem abelianSpecialization_primaryKernel_comp_equiv
    (p : ℕ) [Fact p.Prime] (e : A' ≃ₜ* A) (f : A →ₜ* B) (g : A' →ₜ* B)
    (he : ∀ x, g x = f (e x)) (hs : Function.Surjective f)
    (hP : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) f.ker)
    (hK : f.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ) A) :
    Function.Surjective g ∧ HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) g.ker ∧
      g.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ) A' := by
  let sigma := (Set.singleton p)ᶜ
  refine ⟨?_, HasOpenNormalBasisInClass.ofContinuousMulEquiv hP
    (kernelContinuousMulEquiv e g.toMonoidHom f.toMonoidHom (fun x => (he x).symm)).symm, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨e.symm x, (he (e.symm x)).trans (congrArg f (e.apply_symm_apply x))⟩
  · intro x hx
    have hx' : e x ∈ f.ker := (he x).symm.trans hx
    have h := map_proCResidualCore_le_of_continuousMonoidHom
      (FiniteGroupClass.sigmaGroup_fullFormation sigma).hereditary
      (ContinuousMonoidHom.toContinuousMonoidHom e.symm) ⟨e x, hK hx', rfl⟩
    change e.symm (e x) ∈ proCResidualCore (FiniteGroupClass.sigmaGroup sigma) A' at h
    rwa [e.symm_apply_apply] at h

end AnabelianGeometry.WeightFiltration

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.WeightFiltration

variable {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
  (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [HenselianRing R (IsLocalRing.maximalIdeal R)] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Algebra R L] [IsScalarTower R E L]
  (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
  {C W : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
  [ConnectedSpace W]
  (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] [GeometricallyConnected c]
  (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)] [Nonempty I.subscheme]
  (O : C.Opens) [Nonempty O] (hO : (O : Set C) = (I.support : Set C)ᶜ)

local notation "η" => Spec.algebraMap R L
local notation "s" => Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
local notation "Xη" => Limits.pullback η (O.ι ≫ c)
local notation "Xₛ" => Limits.pullback s (O.ι ≫ c)
local notation "gη" => Limits.pullback.snd η (O.ι ≫ c)
local notation "b" => Limits.pullback.snd s (O.ι ≫ c)

include I hO in
/-- The abelian specialization on a geometric presentation is the same
surjection with pro-p kernel after the specified change of source. -/
theorem relativeAbelianSpecialization_primaryKernel_of_sourceIso
    [IsIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
    {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ W) (y : Spec (.of Λ) ⟶ Xₛ)
    (J : W ≅ Xη) (a : W ⟶ (O : Scheme)) (ha : a = J.hom ≫ gη)
    (t : fiber (x ≫ a) ≅ fiber (y ≫ b))
    {Z : Scheme} [IsIntegral Z] (d : Z ⟶ Spec (.of (IsLocalRing.ResidueField R)))
    [SmoothOfRelativeDimension 1 d] (j : Xₛ ⟶ Z) [IsOpenImmersion j] :
    let G := π₁ᵗ(d, j, y)
    let q := tameProjection d j y
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom a x)
    ∀ (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ O.ι) →ₜ* AbelianProPQuotient p G),
      (∀ v, r (fundamentalGroupHom b y v) = TopologicalAbelianization.mk G (q v)) →
      (∀ v, (primaryQuotientPair p (TopologicalAbelianization G) (r v)).1 =
        rₚ (fundamentalGroupHom O.ι (y ≫ b) v)) →
      let A := TopologicalAbelianization (π₁ᵉᵗ(x))
      let f : A →ₜ* TopologicalAbelianization G := TopologicalAbelianization.lift (r.comp α)
      Function.Surjective f ∧ HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) f.ker ∧
        f.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ) A := by
  intro G q α r rₚ hr hp A f
  let : ConnectedSpace (Xη : Scheme) := J.hom.homeomorph.connectedSpace_iff.mp
    (inferInstance : ConnectedSpace W)
  let t' := relativePathOfSourceIso J a gη ha x (y ≫ b) t
  let α' := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t')).comp
    (fundamentalGroupHom gη (x ≫ J.hom))
  let f' := TopologicalAbelianization.lift (r.comp α')
  let e := TopologicalAbelianization.congr (namedModelPointedGroupEquiv J x (x ≫ J.hom) rfl)
  have he (z : A) : f z = f' (e z) :=
    (DFunLike.congr_fun (relativeAbelianLift_comp_sourceIso J a gη ha x (y ≫ b) t r) z).symm
  obtain ⟨hs, hP, hK⟩ := relativeAbelianSpecialization_primaryKernel
    R p c I O hO (x ≫ J.hom) y t' d j r rₚ hr hp
  apply abelianSpecialization_primaryKernel_comp_equiv p e f' f he hs hP
  rw [hK]
  exact inf_le_right

end AnabelianGeometry.WeightFiltration
