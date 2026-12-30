/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.TwoPrimeSetFormation
public import Nyll.ProCGroups.Abelian.SigmaCoverImage
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildGeometricCharacters

/-! # The two-prime-set quotient preserves abelian pro-Σ quotients of covers -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

open ProC FiniteGroupClass EtaleFundamentalGroups.Tame

universe u

private theorem finite_image_mem
    {C : FiniteGroupClass.{u}} (hC : Formation C)
    {A B : Type u} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology B]
    (hA : HasOpenNormalBasisInClass C A)
    (f : A →ₜ* B) (hf : Function.Surjective f) : C B :=
  C.mem_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hf)
    (hA.quotient_mem hC (OpenNormalSubgroup.ker f))

variable (sigma sigma' : Set ℕ)
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- The abelian pro-Σ quotient of H kills the restriction of the residual
kernel for the two-prime-set formation. -/
theorem coverKernel_le_ker
    (hsubset : sigma ⊆ sigma') {H : Subgroup G} [H.Normal]
    (hclosed : IsClosed (H : Set G)) [IsMulCommutative (G ⧸ H)]
    (hquot : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma') (G ⧸ H)) :
    (kernel sigma sigma' G).subgroupOf H ≤ AbelianProSigmaQuotient.kernel sigma H := by
  let : CompactSpace H := hclosed.isClosedEmbedding_subtypeVal.compactSpace
  let B := AbelianProSigmaQuotient.kernel sigma H
  let N := B.map H.subtype
  have hNnormal : N.Normal := by
    constructor
    intro x hx g
    obtain ⟨y, hy, rfl⟩ := hx
    let c := MixedAbelianProP.conjugation H g
    exact ⟨c y, AbelianProSigmaQuotient.map_kernel_le sigma c ⟨y, hy, rfl⟩, rfl⟩
  have hNclosed : IsClosed (N : Set G) := by
    change IsClosed (H.subtype '' (B : Set H))
    exact ((AbelianProSigmaQuotient.kernel_isClosed sigma H).isCompact.image
      continuous_subtypeVal).isClosed
  let : IsClosed (N : Set G) := hNclosed
  let E := G ⧸ N
  let : TotallyDisconnectedSpace E :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal N hNclosed
  have hE : HasOpenNormalBasisInClass (abelianSigmaByAbelianSigma sigma sigma') E := by
    apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
    intro U
    let F := E ⧸ (U : Subgroup E)
    let f : G →ₜ* F := (OpenNormalSubgroup.quotientProj U).comp (ContinuousMonoidHom.quotientMk N)
    have hf : Function.Surjective f :=
      (OpenNormalSubgroup.quotientProj_surjective U).comp (QuotientGroup.mk'_surjective N)
    let L := H.map f.toMonoidHom
    have hHnormal : H.Normal := inferInstance
    have : L.Normal := hHnormal.map f.toMonoidHom hf
    let fH : H →ₜ* L :=
      ⟨(f.toMonoidHom.comp H.subtype).codRestrict L
          (fun y => Subgroup.mem_map_of_mem f.toMonoidHom y.property),
        (f.continuous_toFun.comp continuous_subtypeVal).subtype_mk _⟩
    have hfH : Function.Surjective fH := by
      intro y
      obtain ⟨x, hx, hxy⟩ := y.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    have hB : B ≤ fH.toMonoidHom.ker := by
      intro y hy
      have hNy : (y : G) ∈ N := ⟨y, hy, rfl⟩
      have hNy' : QuotientGroup.mk' N (y : G) = 1 :=
        (QuotientGroup.eq_one_iff (y : G)).2 hNy
      apply MonoidHom.mem_ker.mpr
      apply Subtype.ext
      change OpenNormalSubgroup.quotientProj U (QuotientGroup.mk' N (y : G)) = 1
      rw [hNy', map_one]
    obtain ⟨a, ha⟩ := exists_continuous_factor_of_surjective (AbelianProSigmaQuotient.mk sigma H)
      (AbelianProSigmaQuotient.surjective_mk sigma H) fH hB
    have haSurj : Function.Surjective a := by
      intro y
      obtain ⟨x, rfl⟩ := hfH y
      exact ⟨AbelianProSigmaQuotient.mk sigma H x, DFunLike.congr_fun ha x⟩
    have hL : IsMulCommutative L := haSurj.isMulCommutative
    have hLs : sigmaGroup sigma L :=
      finite_image_mem (sigmaGroup_formation sigma)
        (AbelianProSigmaQuotient.hasOpenNormalBasisInClass sigma H) a haSurj
    let g : G ⧸ H →ₜ* F ⧸ L :=
      QuotientGroup.mapContinuousMonoidHom (N := H) (M := L) f
        (fun y hy => Subgroup.mem_map_of_mem f.toMonoidHom hy)
    have hg : Function.Surjective g := by
      intro q
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective L q
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨QuotientGroup.mk' H x, rfl⟩
    let : DiscreteTopology (F ⧸ L) := QuotientGroup.discreteTopology (isOpen_discrete (L : Set F))
    exact abelianSigmaByAbelianSigma_of_extension sigma sigma' hsubset L hL
      hg.isMulCommutative hLs
      (finite_image_mem (sigmaGroup_formation sigma') hquot g hg)
  have hN := proCResidualCore_le_of_proCQuotient N hNclosed hE
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hN hx
  exact (Subtype.ext hxy : y = x) ▸ hy

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- The actual image of H under the two-prime-set quotient projection. -/
def quotientCoverImage (H : Subgroup G) : Subgroup (Quotient (G := G) sigma sigma') :=
  ((mk sigma sigma').comp (ContinuousMonoidHom.subtype H)).toMonoidHom.range

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- The original quotient projection with the image as codomain. -/
def coverImageMk (H : Subgroup G) : H →ₜ* quotientCoverImage sigma sigma' H :=
  ContinuousMonoidHom.rangeRestrict ((mk sigma sigma').comp (ContinuousMonoidHom.subtype H))

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- The restricted projection is onto the image subgroup. -/
theorem surjective_coverImageMk (H : Subgroup G) :
    Function.Surjective (coverImageMk sigma sigma' H) :=
  ((mk sigma sigma').comp (ContinuousMonoidHom.subtype H)).toMonoidHom.rangeRestrict_surjective

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- This restricted quotient kernel is the intersection with H. -/
theorem ker_coverImageMk (H : Subgroup G) :
    (coverImageMk sigma sigma' H).toMonoidHom.ker = (kernel sigma sigma' G).subgroupOf H := by
  ext x
  change (coverImageMk sigma sigma' H x = 1) ↔ (x : G) ∈ kernel sigma sigma' G
  rw [← QuotientGroup.eq_one_iff (N := kernel sigma sigma' G) (x : G)]
  exact Subtype.ext_iff

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
instance quotientCoverImage_compactSpace (H : Subgroup G) [CompactSpace H] :
    CompactSpace (quotientCoverImage sigma sigma' H) :=
  Function.Surjective.compactSpace (coverImageMk sigma sigma' H).continuous_toFun
    (surjective_coverImageMk sigma sigma' H)

/-- The abelian pro-Σ quotient of a subgroup is continuously isomorphic to that of its image. -/
def abelianProSigmaImageEquiv
    (hsubset : sigma ⊆ sigma') {H : Subgroup G} [H.Normal]
    (hclosed : IsClosed (H : Set G)) [IsMulCommutative (G ⧸ H)]
    (hquot : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma') (G ⧸ H)) :
    AbelianProSigmaQuotient sigma H ≃ₜ*
      AbelianProSigmaQuotient sigma (quotientCoverImage sigma sigma' H) := by
  let : CompactSpace H := hclosed.isClosedEmbedding_subtypeVal.compactSpace
  let p := coverImageMk sigma sigma' H
  have hp := surjective_coverImageMk sigma sigma' H
  have hk : p.toMonoidHom.ker ≤ (AbelianProSigmaQuotient.mk sigma H).toMonoidHom.ker :=
    (ker_coverImageMk sigma sigma' H).le.trans
      (coverKernel_le_ker sigma sigma' hsubset hclosed hquot)
  let hdesc := exists_continuous_factor_of_surjective p hp (AbelianProSigmaQuotient.mk sigma H) hk
  let f := AbelianProSigmaQuotient.map sigma p
  let hAb := AbelianProSigmaQuotient.hasOpenNormalBasisInClass sigma H
  let g := AbelianProSigmaQuotient.lift sigma hdesc.choose hAb
  have hfactor (x : H) : hdesc.choose (p x) = AbelianProSigmaQuotient.mk sigma H x :=
    DFunLike.congr_fun hdesc.choose_spec x
  exact ContinuousMulEquiv.ofHomInv f g
    (by
      intro a
      obtain ⟨x, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma H a
      exact (congrArg g (AbelianProSigmaQuotient.map_apply_mk sigma p x)).trans
        ((AbelianProSigmaQuotient.lift_apply_mk sigma hdesc.choose hAb (p x)).trans (hfactor x)))
    (by
      intro a
      obtain ⟨y, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma _ a
      obtain ⟨x, rfl⟩ := hp y
      exact (congrArg f
        ((AbelianProSigmaQuotient.lift_apply_mk sigma hdesc.choose hAb (p x)).trans
          (hfactor x))).trans (AbelianProSigmaQuotient.map_apply_mk sigma p x))

/-- The equivalence is induced by the original mixed projection on representatives. -/
@[simp] theorem abelianProSigmaImageEquiv_apply_mk
    (hsubset : sigma ⊆ sigma') {H : Subgroup G} [H.Normal]
    (hclosed : IsClosed (H : Set G)) [IsMulCommutative (G ⧸ H)]
    (hquot : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma') (G ⧸ H)) (x : H) :
    abelianProSigmaImageEquiv sigma sigma' hsubset hclosed hquot
        (AbelianProSigmaQuotient.mk sigma H x) =
      AbelianProSigmaQuotient.mk sigma (quotientCoverImage sigma sigma' H)
        (coverImageMk sigma sigma' H x) := rfl

/-- The quotient action on the actual image abelianization. -/
def quotientImageConjugation
    (hsubset : sigma ⊆ sigma') {H : Subgroup G} [H.Normal]
    (hclosed : IsClosed (H : Set G)) [IsMulCommutative (G ⧸ H)]
    (hquot : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma') (G ⧸ H)) :
    G ⧸ H →* MulAut (AbelianProSigmaQuotient sigma (quotientCoverImage sigma sigma' H)) := by
  let : CompactSpace H := hclosed.isClosedEmbedding_subtypeVal.compactSpace
  let e := abelianProSigmaImageEquiv sigma sigma' hsubset hclosed hquot
  exact (MulAut.congr e.toMulEquiv).toMonoidHom.comp (quotientAbelianConjugation sigma H)

/-- The image action is conjugation by the original ambient representative. -/
theorem quotientImageConjugation_apply_mk
    (hsubset : sigma ⊆ sigma') {H : Subgroup G} [H.Normal]
    (hclosed : IsClosed (H : Set G)) [IsMulCommutative (G ⧸ H)]
    (hquot : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma') (G ⧸ H))
    (g : G) (x : H) :
    quotientImageConjugation sigma sigma' hsubset hclosed hquot (QuotientGroup.mk' H g)
        (AbelianProSigmaQuotient.mk sigma (quotientCoverImage sigma sigma' H)
          (coverImageMk sigma sigma' H x)) =
      AbelianProSigmaQuotient.mk sigma (quotientCoverImage sigma sigma' H)
        (coverImageMk sigma sigma' H (MixedAbelianProP.conjugation H g x)) := by
  rw [← abelianProSigmaImageEquiv_apply_mk sigma sigma' hsubset hclosed hquot x,
    ← abelianProSigmaImageEquiv_apply_mk sigma sigma' hsubset hclosed hquot
      (MixedAbelianProP.conjugation H g x)]
  let e := abelianProSigmaImageEquiv sigma sigma' hsubset hclosed hquot
  let : CompactSpace H := hclosed.isClosedEmbedding_subtypeVal.compactSpace
  change e (quotientAbelianConjugation sigma H (QuotientGroup.mk' H g)
    (e.symm (e (AbelianProSigmaQuotient.mk sigma H x)))) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl

/-- The map induced by the original mixed projection is equivariant for conjugation through the
original abelian pro-`sigma'` deck group. -/
theorem abelianProSigmaImageEquiv_equivariant
    (hsubset : sigma ⊆ sigma') {H : Subgroup G} [H.Normal]
    (hclosed : IsClosed (H : Set G)) [IsMulCommutative (G ⧸ H)]
    (hquot : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma') (G ⧸ H))
    (q : G ⧸ H) (a : AbelianProSigmaQuotient sigma H) :
    let : CompactSpace H := hclosed.isClosedEmbedding_subtypeVal.compactSpace
    let e := abelianProSigmaImageEquiv sigma sigma' hsubset hclosed hquot
    e (quotientAbelianConjugation sigma H q a) =
      quotientImageConjugation sigma sigma' hsubset hclosed hquot q (e a) := by
  intro hcompact e
  change _ = e (quotientAbelianConjugation sigma H q (e.symm (e a)))
  rw [ContinuousMulEquiv.symm_apply_apply]

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
