/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.RelativeMixedGenericSquare
public import Mathlib.Tactic.Group
public import Nyll.AnabelianGeometry.WeightFiltration.RelativeAbelianPointedFamily
public import Nyll.AnabelianGeometry.WeightFiltration.RelativeSpecializationEquivariance
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.GeometricTameConjugation

/-! # Naturality of mixed specialization for pointed families -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.PreGaloisCategory
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- The mixed lift intertwines an automorphism of a pointed relative model.
The path on the relative model and its proper compactification comes from
the chosen path on the closed open curve. -/
theorem relativeMixedLift_equivariant_of_pointed_family
    {V X C : Scheme} [ConnectedSpace V] [ConnectedSpace X] (b : V ⟶ X) (j : X ⟶ C)
    (fs : V ≅ V) (f : X ≅ X) (F : C ≅ C)
    (hs : fs.hom ≫ b = b ≫ f.hom) (hp : f.hom ≫ j = j ≫ F.hom)
    {Λ : Type} [Field Λ] [IsSepClosed Λ] (y : Spec (.of Λ) ⟶ V)
    (ts : fiber (y ≫ fs.hom) ≅ fiber y)
    {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (p : ℕ) [Fact p.Prime] (q : π₁ᵉᵗ(y) →ₜ* G) (e : G ≃ₜ* G)
    (hq : ∀ z, e (q z) = q (ts.conjAut (fundamentalGroupHom fs.hom y z)))
    (hProper : Function.Surjective
      ((fundamentalGroupHom j (y ≫ b)).comp (fundamentalGroupHom b y)))
    (hPrimeTo : Function.Surjective
      (AbelianProSigmaQuotient.map (Set.singleton p)ᶜ (fundamentalGroupHom b y)))
    (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
    (hr : ∀ z, r (fundamentalGroupHom b y z) = TopologicalAbelianization.mk G (q z))
    (rₚ : π₁ᵉᵗ((y ≫ b) ≫ j) →ₜ* AbelianProPQuotient p G)
    (hPrimary : ∀ z, (primaryQuotientPair p (TopologicalAbelianization G) (r z)).1 =
      rₚ (fundamentalGroupHom j (y ≫ b) z))
    (sigma : Set ℕ)
    (u : π₁ᵉᵗ(y ≫ b) →ₜ* MixedAbelianProSigma.Quotient (G := G) sigma)
    (hu : u.comp (fundamentalGroupHom b y) = (MixedAbelianProSigma.mk sigma).comp q)
    (hAb : (TopologicalAbelianization.mkₜ _).comp u =
      (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp r)
    (hUnique : ∀ u' : π₁ᵉᵗ(y ≫ b) →ₜ* MixedAbelianProSigma.Quotient (G := G) sigma,
      (u'.comp (fundamentalGroupHom b y) = (MixedAbelianProSigma.mk sigma).comp q ∧
        (TopologicalAbelianization.mkₜ _).comp u' =
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp r) → u' = u) :
    let t := fiberPathOfCommutingSquare b b fs.hom f.hom hs y y ts
    ∀ z, u (t.conjAut (fundamentalGroupHom f.hom (y ≫ b) z)) =
      MixedAbelianProSigma.congr sigma e (u z) := by
  intro t
  let z := y ≫ b
  let tP := fiberPathOfCommutingSquare j j f.hom F.hom hp z z t
  let a := FullOuterEquiv.schemeIsoGroupEquiv y y fs (pullbackFiberIso fs.hom y ≪≫ ts)
  let d := FullOuterEquiv.schemeIsoGroupEquiv z z f (pullbackFiberIso f.hom z ≪≫ t)
  let w := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut tP)).comp
    (fundamentalGroupHom F.hom (z ≫ j))
  have ha (v : π₁ᵉᵗ(y)) : a v = ts.conjAut (fundamentalGroupHom fs.hom y v) := by
    change FullOuterEquiv.schemeIsoGroupEquiv y y fs
      (pullbackFiberIso fs.hom y ≪≫ ts) v = _
    rw [FullOuterEquiv.schemeIsoGroupEquiv_apply]
    simp only [autHomOfCompIso_apply, Iso.trans_conjAut]
    rfl
  have hd (v : π₁ᵉᵗ(z)) : d v = t.conjAut (fundamentalGroupHom f.hom z v) := by
    change FullOuterEquiv.schemeIsoGroupEquiv z z f
      (pullbackFiberIso f.hom z ≪≫ t) v = _
    rw [FullOuterEquiv.schemeIsoGroupEquiv_apply]
    simp only [autHomOfCompIso_apply, Iso.trans_conjAut]
    rfl
  have h₁ (v : π₁ᵉᵗ(y)) : d (fundamentalGroupHom b y v) = fundamentalGroupHom b y (a v) := by
    rw [ha, hd]
    exact fundamentalGroupHom_comp_conjAut_of_commuting_square b b fs.hom f.hom hs y y ts v
  have h₂ (v : π₁ᵉᵗ(z)) : fundamentalGroupHom j z (d v) = w (fundamentalGroupHom j z v) := by
    rw [hd]
    exact (fundamentalGroupHom_comp_conjAut_of_commuting_square j j f.hom F.hom hp z z t v).symm
  have h₃ (v : π₁ᵉᵗ(y)) : e (q v) = q (a v) := (hq v).trans (congrArg q (ha v).symm)
  intro v
  exact (congrArg u (hd v).symm).trans
    (relativeMixedLift_equivariant_of_proper_square p (fundamentalGroupHom b y)
      (fundamentalGroupHom j z) q a d w e h₁ h₂ h₃ hProper hPrimeTo r hr rₚ hPrimary
      sigma u hu hAb hUnique v)

/-- The relative pointed comparison makes the generic specialization commute
with the two induced automorphisms, up to geometric conjugation on the
closed fibre. -/
theorem genericMixedSpecialization_equivariant_up_to_inner
    {U V X : Scheme} [ConnectedSpace U]
    (a : U ⟶ X) (b : V ⟶ X) (fη : U ≅ U) (fs : V ≅ V) (f : X ≅ X)
    (hη : fη.hom ≫ a = a ≫ f.hom) (hs : fs.hom ≫ b = b ≫ f.hom)
    {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V)
    (t : fiber (x ≫ a) ≅ fiber (y ≫ b))
    (tη : fiber (x ≫ fη.hom) ≅ fiber x) (ts : fiber (y ≫ fs.hom) ≅ fiber y)
    {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (sigma : Set ℕ) (e : G ≃ₜ* G)
    (u : π₁ᵉᵗ(y ≫ b) →ₜ* MixedAbelianProSigma.Quotient (G := G) sigma)
    (h : ∀ z, let v := fiberPathOfCommutingSquare b b fs.hom f.hom hs y y ts
      u (v.conjAut (fundamentalGroupHom f.hom (y ≫ b) z)) =
        MixedAbelianProSigma.congr sigma e (u z))
    (sp : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma →ₜ*
      MixedAbelianProSigma.Quotient (G := G) sigma)
    (hsp : ∀ z, sp (MixedAbelianProSigma.mk sigma z) =
      u (t.conjAut (fundamentalGroupHom a x z))) :
    let d := FullOuterEquiv.schemeIsoGroupEquiv x x fη (pullbackFiberIso fη.hom x ≪≫ tη)
    ∃ c, ∀ z, sp (MixedAbelianProSigma.congr sigma d z) =
      c * MixedAbelianProSigma.congr sigma e (sp z) * c⁻¹ := by
  intro d
  let v := fiberPathOfCommutingSquare b b fs.hom f.hom hs y y ts
  obtain ⟨c, hc⟩ := genericMixedSpecialization_natural_up_to_inner_of_relative
    a a fη.hom f.hom hη.symm x x (y ≫ b) (y ≫ b) t t tη v u u
    (ContinuousMonoidHom.toContinuousMonoidHom (MixedAbelianProSigma.congr sigma e))
    h sigma sp sp hsp hsp
  refine ⟨c, ?_⟩
  intro z
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma π₁ᵉᵗ(x)) z
  have hd : d w = tη.conjAut (fundamentalGroupHom fη.hom x w) := by
    change FullOuterEquiv.schemeIsoGroupEquiv x x fη (pullbackFiberIso fη.hom x ≪≫ tη) w = _
    rw [FullOuterEquiv.schemeIsoGroupEquiv_apply]
    simp only [autHomOfCompIso_apply, Iso.trans_conjAut]
    rfl
  change sp (MixedAbelianProSigma.congr sigma d (MixedAbelianProSigma.mk sigma w)) =
    c * MixedAbelianProSigma.congr sigma e (sp (MixedAbelianProSigma.mk sigma w)) * c⁻¹
  rw [MixedAbelianProSigma.congr_apply_mk, hd]
  have hw := hc (MixedAbelianProSigma.mk sigma w)
  rw [MixedAbelianProSigma.map_apply_mk] at hw
  exact hw

/-- The inner conjugation in equivariance of geometric specialization is
absorbed by changing the arithmetic lift of the same residue automorphism. -/
theorem exists_arithmeticLift_of_specialized_conjugation
    {A R P Γ : Type*} [Group A] [Group R] [Group P] [Group Γ]
    (p : P →* Γ) (j : R ≃* p.ker) (s : A →* R)
    (d : MulAut A) (e : MulAut R) (b : P) (c : R)
    (hb : ∀ z, j (e z) = MulAut.conjNormal b (j z))
    (hd : ∀ z, s (d z) = c * e (s z) * c⁻¹) :
    ∃ b' : P, p b' = p b ∧ ∀ z, j (s (d z)) = MulAut.conjNormal b' (j (s z)) := by
  let b' := (j c : P) * b
  refine ⟨b', ?_, ?_⟩
  · change p ((j c : P) * b) = p b
    rw [map_mul, show p (j c : P) = 1 from (j c).property, one_mul]
  · intro z
    apply Subtype.ext
    have h := congrArg Subtype.val (hb (s z))
    change (j (e (s z)) : P) = b * (j (s z) : P) * b⁻¹ at h
    rw [hd, map_mul, map_mul, map_inv]
    change (j c : P) * (j (e (s z)) : P) * (j c : P)⁻¹ =
      b' * (j (s z) : P) * b'⁻¹
    rw [h]
    dsimp only [b']
    group

/-- An arithmetic lift of the closed coefficient automorphism can be chosen
so that its action is the specialization of the given generic action. -/
theorem exists_closedArithmeticLift_intertwining_mixedSpecialization
    {U V X C : Scheme} [ConnectedSpace U] [ConnectedSpace V] [ConnectedSpace X]
    (a : U ⟶ X) (b : V ⟶ X) (j : X ⟶ C)
    (fη : U ≅ U) (fs : V ≅ V) (f : X ≅ X) (F : C ≅ C)
    (hη : fη.hom ≫ a = a ≫ f.hom) (hs : fs.hom ≫ b = b ≫ f.hom)
    (hp : f.hom ≫ j = j ≫ F.hom)
    {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V)
    (t : fiber (x ≫ a) ≅ fiber (y ≫ b))
    (tη : fiber (x ≫ fη.hom) ≅ fiber x) (ts : fiber (y ≫ fs.hom) ≅ fiber y)
    {G P : Type 1} {Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    (π : P →ₜ* Γ) (q : π₁ᵉᵗ(y) →ₜ* G) (d : G ≃ₜ* π.ker)
    (k : π₁ᵉᵗ(y) →ₜ* P) (hd : ∀ v, (d (q v) : P) = k v)
    (z : P) (hz : ∀ v, k (ts.conjAut (fundamentalGroupHom fs.hom y v)) = z * k v * z⁻¹)
    (p : ℕ) [Fact p.Prime]
    (hProper : Function.Surjective ((fundamentalGroupHom j (y ≫ b)).comp (fundamentalGroupHom b y)))
    (hPrimeTo : Function.Surjective
      (AbelianProSigmaQuotient.map (Set.singleton p)ᶜ (fundamentalGroupHom b y)))
    (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
    (hr : ∀ v, r (fundamentalGroupHom b y v) = TopologicalAbelianization.mk G (q v))
    (rₚ : π₁ᵉᵗ((y ≫ b) ≫ j) →ₜ* AbelianProPQuotient p G)
    (hPrimary : ∀ v, (primaryQuotientPair p (TopologicalAbelianization G) (r v)).1 =
      rₚ (fundamentalGroupHom j (y ≫ b) v))
    (sigma : Set ℕ)
    (u : π₁ᵉᵗ(y ≫ b) →ₜ* MixedAbelianProSigma.Quotient (G := G) sigma)
    (hu : u.comp (fundamentalGroupHom b y) = (MixedAbelianProSigma.mk sigma).comp q)
    (hAb : (TopologicalAbelianization.mkₜ _).comp u =
      (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp r)
    (hUnique : ∀ u' : π₁ᵉᵗ(y ≫ b) →ₜ* MixedAbelianProSigma.Quotient (G := G) sigma,
      (u'.comp (fundamentalGroupHom b y) = (MixedAbelianProSigma.mk sigma).comp q ∧
        (TopologicalAbelianization.mkₜ _).comp u' =
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp r) → u' = u)
    (sp : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma →ₜ*
      MixedAbelianProSigma.Quotient (G := G) sigma)
    (hsp : ∀ v, sp (MixedAbelianProSigma.mk sigma v) =
      u (t.conjAut (fundamentalGroupHom a x v))) :
    let E := (MixedAbelianProSigma.congr sigma d).trans (arithmeticGeometricKernelEquiv sigma π)
    let dη := FullOuterEquiv.schemeIsoGroupEquiv x x fη (pullbackFiberIso fη.hom x ≪≫ tη)
    ∃ z' : ArithmeticQuotient sigma π.ker, arithmeticProjection sigma π z' = π z ∧
      ∀ v, E (sp (MixedAbelianProSigma.congr sigma dη v)) = MulAut.conjNormal z' (E (sp v)) := by
  intro E dη
  let ds := FullOuterEquiv.schemeIsoGroupEquiv y y fs (pullbackFiberIso fs.hom y ≪≫ ts)
  have hds (v : π₁ᵉᵗ(y)) : ds v = ts.conjAut (fundamentalGroupHom fs.hom y v) := by
    change FullOuterEquiv.schemeIsoGroupEquiv y y fs (pullbackFiberIso fs.hom y ≪≫ ts) v = _
    rw [FullOuterEquiv.schemeIsoGroupEquiv_apply]
    simp only [autHomOfCompIso_apply, Iso.trans_conjAut]
    rfl
  obtain ⟨e, he, hConj⟩ := exists_geometricConjugation_of_arithmeticKernel π d q k hd ds z
    (fun v => (congrArg k (hds v)).trans (hz v)) sigma
  have heq (v : π₁ᵉᵗ(y)) : e (q v) = q (ts.conjAut (fundamentalGroupHom fs.hom y v)) :=
    (he v).symm.trans (congrArg q (hds v))
  have hRel := relativeMixedLift_equivariant_of_pointed_family b j fs f F hs hp y ts
    p q e heq hProper hPrimeTo r hr rₚ hPrimary sigma u hu hAb hUnique
  obtain ⟨c, hc⟩ := genericMixedSpecialization_equivariant_up_to_inner
    a b fη fs f hη hs x y t tη ts sigma e u hRel sp hsp
  let z₀ := arithmeticMk sigma π.ker z
  let q₀ := arithmeticProjection sigma π
  obtain ⟨z', hz', hAction⟩ := exists_arithmeticLift_of_specialized_conjugation
    q₀.toMonoidHom E.toMulEquiv sp.toMonoidHom
    (MixedAbelianProSigma.congr sigma dη).toMulEquiv (MixedAbelianProSigma.congr sigma e).toMulEquiv
    z₀ c hConj hc
  exact ⟨z', hz', hAction⟩

end AnabelianGeometry.WeightFiltration
