/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GeometricMixedSpecializationKernelEquiv
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationFromFrobeniusActions
public import Nyll.ProCGroups.Abelian.SigmaMixedSpecializationAbelianization
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MixedArithmeticGeometricComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GeometricInertiaKernelComparison
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # Geometric specialization of an original marked mixed map -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u

variable {G G' H H' : Type u} [Group G] [Group G'] [Group H] [Group H']
  [TopologicalSpace G] [TopologicalSpace G'] [TopologicalSpace H] [TopologicalSpace H']
  [IsTopologicalGroup G] [IsTopologicalGroup G'] [IsTopologicalGroup H] [IsTopologicalGroup H']
  [CompactSpace G] [CompactSpace G'] [CompactSpace H] [CompactSpace H']
  [T2Space H] [T2Space H'] (sigma : Set ℕ)

local notation "M[" X "]" => MixedAbelianProSigma.Quotient (G := X) sigma
local notation "Ab[" X "]" => TopologicalAbelianization X
local notation "a[" X "]" => TopologicalAbelianization.map (MixedAbelianProSigma.mk (G := X) sigma)

private def mixedQuotientAbelianEquiv
    (X : Type u) [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] : Ab[X] ≃ₜ* Ab[M[X]] := by
  let : IsClosed (kernel sigma X : Set X) := kernel_isClosed sigma
  let : T2Space M[X] := QuotientGroup.instT2Space
  exact ContinuousMulEquiv.ofBijectiveCompactToT2 (a[X]).toMonoidHom (a[X]).continuous
    (abelianizationMap_mixedQuotient_bijective sigma)

/-- The mixed specialization square induces the full specialization square
on the original abelian groups, retaining the actual map on the closed side. -/
theorem exists_geometricAbelianSpecializationEquiv_of_mixed
    (s : M[G] →ₜ* M[H]) (t : M[G'] →ₜ* M[H'])
    (e : M[G] ≃ₜ* M[G']) (v : M[H] ≃ₜ* M[H'])
    (E : Ab[G] ≃ₜ* Ab[G']) (f : Ab[G] →ₜ* Ab[H]) (g : Ab[G'] →ₜ* Ab[H'])
    (hsq : (TopologicalAbelianization.map s).comp (a[G]) = (a[H]).comp f)
    (htq : (TopologicalAbelianization.map t).comp (a[G']) = (a[H']).comp g)
    (he : ∀ x, TopologicalAbelianization.congr e (a[G] x) = a[G'] (E x))
    (hv : ∀ z, v (s z) = t (e z)) :
    ∃ Eₛ : Ab[H] ≃ₜ* Ab[H'],
      (∀ z, TopologicalAbelianization.congr v (a[H] z) = a[H'] (Eₛ z)) ∧
      ∀ x, Eₛ (f x) = g (E x) := by
  let L := mixedQuotientAbelianEquiv sigma H
  let R := mixedQuotientAbelianEquiv sigma H'
  let V := TopologicalAbelianization.congr v
  let Eₛ := (L.trans V).trans R.symm
  have hE (z : Ab[H]) : V (a[H] z) = a[H'] (Eₛ z) :=
    (R.apply_symm_apply (V (L z))).symm
  have hC (z : Ab[M[G]]) :
      V (TopologicalAbelianization.map s z) =
        TopologicalAbelianization.map t (TopologicalAbelianization.congr e z) := by
    obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk M[G] z
    exact congrArg (TopologicalAbelianization.mk M[H']) (hv x)
  refine ⟨Eₛ, hE, fun x => R.injective ?_⟩
  change a[H'] (Eₛ (f x)) = a[H'] (g (E x))
  calc
    _ = V (a[H] (f x)) := (hE (f x)).symm
    _ = V (TopologicalAbelianization.map s (a[G] x)) :=
      congrArg V (DFunLike.congr_fun hsq x).symm
    _ = TopologicalAbelianization.map t (TopologicalAbelianization.congr e (a[G] x)) :=
      hC (a[G] x)
    _ = TopologicalAbelianization.map t (a[G'] (E x)) :=
      congrArg (TopologicalAbelianization.map t) (he x)
    _ = a[H'] (g (E x)) := DFunLike.congr_fun htq (E x)

/-- In residue characteristic zero the geometric mixed specializations are
bijective. Their comparison and the full abelian square are then obtained
by conjugating the given generic equivalence by the two specialization maps. -/
theorem exists_geometricSpecializationEquivs_of_bijective_mixed
    (s : M[G] →ₜ* M[H]) (t : M[G'] →ₜ* M[H'])
    (hs : Function.Bijective s) (ht : Function.Bijective t)
    (e : M[G] ≃ₜ* M[G']) (E : Ab[G] ≃ₜ* Ab[G'])
    (f : Ab[G] →ₜ* Ab[H]) (g : Ab[G'] →ₜ* Ab[H'])
    (hsq : (TopologicalAbelianization.map s).comp (a[G]) = (a[H]).comp f)
    (htq : (TopologicalAbelianization.map t).comp (a[G']) = (a[H']).comp g)
    (he : ∀ x, TopologicalAbelianization.congr e (a[G] x) = a[G'] (E x)) :
    ∃ (v : M[H] ≃ₜ* M[H']) (A : Ab[H] ≃ₜ* Ab[H']),
      (∀ z, v (s z) = t (e z)) ∧
      (∀ z, TopologicalAbelianization.congr v (a[H] z) = a[H'] (A z)) ∧
      ∀ z, A (f z) = g (E z) := by
  let : IsClosed (kernel sigma H : Set H) := kernel_isClosed sigma
  let : IsClosed (kernel sigma H' : Set H') := kernel_isClosed sigma
  let : T2Space M[H] := QuotientGroup.instT2Space
  let : T2Space M[H'] := QuotientGroup.instT2Space
  let S := ContinuousMulEquiv.ofBijectiveCompactToT2 s.toMonoidHom s.continuous hs
  let T := ContinuousMulEquiv.ofBijectiveCompactToT2 t.toMonoidHom t.continuous ht
  let v := (S.symm.trans e).trans T
  have hv (z : M[G]) : v (s z) = t (e z) := congrArg (fun w => T (e w)) (S.symm_apply_apply z)
  obtain ⟨A, hA, hSquare⟩ := exists_geometricAbelianSpecializationEquiv_of_mixed sigma
    s t e v E f g hsq htq he hv
  exact ⟨v, A, hv, hA, hSquare⟩

end AnabelianGeometry.WeightFiltration

open ProCGroups.Generation
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open ProCGroups.ProC AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

universe u v

variable (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
  {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
  [ConnectedSpace (Limits.pullback (Spec.algebraMap k K) f : Scheme)]
  [ConnectedSpace (Limits.pullback (Spec.algebraMap k K) g : Scheme)]
  {Ω Λ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k K) f)
  (y : Spec (.of Λ) ⟶ Limits.pullback (Spec.algebraMap k K) g)
  (p : ℕ) [Fact p.Prime] (sigma : Set ℕ)

local notation "GX" => π₁ᵉᵗ(x)
local notation "GY" => π₁ᵉᵗ(y)
local notation "P" => arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd (Spec.algebraMap k K) f)
local notation "Q" => arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd (Spec.algebraMap k K) g)
local notation "M[" T "]" => MixedAbelianProSigma.Quotient (G := T) sigma
local notation "Ab[" T "]" => TopologicalAbelianization T
local notation "a[" T "]" => TopologicalAbelianization.map (MixedAbelianProSigma.mk (G := T) sigma)

variable {T T' U U' : Type (u + 1)} [Group T] [Group T'] [Group U] [Group U']
  [TopologicalSpace T] [TopologicalSpace T'] [TopologicalSpace U] [TopologicalSpace U']
  [IsTopologicalGroup T] [IsTopologicalGroup T'] [IsTopologicalGroup U] [IsTopologicalGroup U']
  [CompactSpace T] [CompactSpace T'] [CompactSpace U] [CompactSpace U']
  [T2Space T] [T2Space T'] [T2Space U] [T2Space U']
  [TotallyDisconnectedSpace T] [TotallyDisconnectedSpace T']
  [TotallyDisconnectedSpace U] [TotallyDisconnectedSpace U']

/-- The original marked arithmetic map determines the geometric specialization
comparison once the two actual fibre maps have the native kernel descriptions. -/
theorem exists_geometricMixedSpecialization_of_marked_inertia
    {I : Type v} [Monoid I] (l : I →* Gal(K/k))
    (c : AbelianProPQuotient p GX ≃ₜ* AbelianProPQuotient p T)
    (d : AbelianProPQuotient p GY ≃ₜ* AbelianProPQuotient p T')
    (s : M[GX] →ₜ* M[U]) (t : M[GY] →ₜ* M[U'])
    (hs : Function.Surjective s) (ht : Function.Surjective t)
    (hc : FiniteSpecializationFactorCriterion s) (hd : FiniteSpecializationFactorCriterion t)
    (f₁ : Ab[GX] →ₜ* Ab[U]) (f₂ : Ab[GY] →ₜ* Ab[U'])
    (hsq : (TopologicalAbelianization.map s).comp (a[GX]) = (a[U]).comp f₁)
    (htq : (TopologicalAbelianization.map t).comp (a[GY]) = (a[U']).comp f₂)
    (hk₁ : f₁.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ) Ab[GX])
    (hk₂ : f₂.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ) Ab[GY]) :
    let _ : TotallyDisconnectedSpace Ab[U] :=
      totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator U)
        (Subgroup.isClosed_closedCommutator U)
    let _ : TotallyDisconnectedSpace Ab[U'] :=
      totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator U')
        (Subgroup.isClosed_closedCommutator U')
    let ρ := (geometricPrimaryGaloisRepresentation k K f x p c).comp l
    let τ := (geometricPrimaryGaloisRepresentation k K g y p d).comp l
    (∀ z : GX, primaryQuotientMap p f₁ (AbelianProPQuotient.mk p GX z) = 1 ↔
      inertiaTorsionFreeProjection p ρ (Additive.ofMul (c (AbelianProPQuotient.mk p GX z))) = 0) →
    (∀ z : GY, primaryQuotientMap p f₂ (AbelianProPQuotient.mk p GY z) = 1 ↔
      inertiaTorsionFreeProjection p τ (Additive.ofMul (d (AbelianProPQuotient.mk p GY z))) = 0) →
    let π := P
    let π' := Q
    ∀ (Φ : ArithmeticQuotient sigma π.ker ≃ₜ* ArithmeticQuotient sigma π'.ker)
      (hΦ : ∀ z, arithmeticProjection sigma π' (Φ z) = arithmeticProjection sigma π z),
      ∃ (E : M[GX] ≃ₜ* M[GY]) (V : M[U] ≃ₜ* M[U']) (A : Ab[U] ≃ₜ* Ab[U']),
        (∀ z : M[GX], (geometricMixedArithmeticKernelEquiv k K g y sigma (E z) :
          ArithmeticQuotient sigma π'.ker) =
          Φ (geometricMixedArithmeticKernelEquiv k K f x sigma z :
            ArithmeticQuotient sigma π.ker)) ∧
        (∀ z : M[GX], V (s z) = t (E z)) ∧
        (∀ z : Ab[U], TopologicalAbelianization.congr V (a[U] z) = a[U'] (A z)) ∧
        (∀ z : Ab[GX], A (f₁ z) = f₂ (geometricAbelianEquivOfMixed k K f g x y sigma Φ hΦ z)) := by
  intro hU hU' ρ τ hρ hτ π π' Φ hΦ
  let Eₐ := geometricAbelianEquivOfMixed k K f g x y sigma Φ hΦ
  have hAction := geometricAbelianEquivOfMixed_equivariant k K f g x y sigma Φ hΦ
  let : TotallyDisconnectedSpace Ab[U] := hU
  let : TotallyDisconnectedSpace Ab[U'] := hU'
  have hk := ker_eq_comap_abelianSpecialization_of_geometric_inertia k K f g x y p
    l Eₐ hAction f₁ f₂ hk₁ hk₂ c d hρ hτ
  obtain ⟨E, hE, hEₐ⟩ := exists_geometricMixedEquiv_with_abelianization k K f g x y sigma Φ hΦ
  obtain ⟨V, hV, _⟩ := existsUnique_geometricMixedSpecializationEquiv_of_abelianKernel sigma
    s t hs ht hc hd E Eₐ f₁ f₂ hsq htq hEₐ hk
  obtain ⟨A, hA, hAₐ⟩ := exists_geometricAbelianSpecializationEquiv_of_mixed sigma
    s t E V Eₐ f₁ f₂ hsq htq hEₐ hV
  exact ⟨E, V, A, hE, hV, hA, hAₐ⟩

/-- The two marked specializations induce an arithmetic comparison on the
residue mixed quotients. Its restriction to the residue geometric kernels
induces the stated comparison on the full abelianizations. -/
theorem exists_arithmeticMixedSpecialization_of_marked_inertia
    {I : Type v} [Monoid I] (l : I →* Gal(K/k))
    (c : AbelianProPQuotient p GX ≃ₜ* AbelianProPQuotient p T)
    (d : AbelianProPQuotient p GY ≃ₜ* AbelianProPQuotient p T')
    (s : M[GX] →ₜ* M[U]) (t : M[GY] →ₜ* M[U'])
    (hs : Function.Surjective s) (ht : Function.Surjective t)
    (hc : FiniteSpecializationFactorCriterion s) (hd : FiniteSpecializationFactorCriterion t)
    (f₁ : Ab[GX] →ₜ* Ab[U]) (f₂ : Ab[GY] →ₜ* Ab[U'])
    (hsq : (TopologicalAbelianization.map s).comp (a[GX]) = (a[U]).comp f₁)
    (htq : (TopologicalAbelianization.map t).comp (a[GY]) = (a[U']).comp f₂)
    (hk₁ : f₁.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ) Ab[GX])
    (hk₂ : f₂.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ) Ab[GY]) :
    let _ : TotallyDisconnectedSpace Ab[U] :=
      totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator U)
        (Subgroup.isClosed_closedCommutator U)
    let _ : TotallyDisconnectedSpace Ab[U'] :=
      totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator U')
        (Subgroup.isClosed_closedCommutator U')
    let ρ := (geometricPrimaryGaloisRepresentation k K f x p c).comp l
    let τ := (geometricPrimaryGaloisRepresentation k K g y p d).comp l
    (∀ z : GX, primaryQuotientMap p f₁ (AbelianProPQuotient.mk p GX z) = 1 ↔
      inertiaTorsionFreeProjection p ρ (Additive.ofMul (c (AbelianProPQuotient.mk p GX z))) = 0) →
    (∀ z : GY, primaryQuotientMap p f₂ (AbelianProPQuotient.mk p GY z) = 1 ↔
      inertiaTorsionFreeProjection p τ (Additive.ofMul (d (AbelianProPQuotient.mk p GY z))) = 0) →
    let π := P
    let π' := Q
    ∀ (Φ : ArithmeticQuotient sigma π.ker ≃ₜ* ArithmeticQuotient sigma π'.ker)
      (hΦ : ∀ z, arithmeticProjection sigma π' (Φ z) = arithmeticProjection sigma π z),
      ∀ {P₁ P₂ Γ : Type*} [Group P₁] [Group P₂] [Group Γ]
        [TopologicalSpace P₁] [TopologicalSpace P₂] [TopologicalSpace Γ]
        [IsTopologicalGroup P₁] [IsTopologicalGroup P₂] [IsTopologicalGroup Γ]
        [CompactSpace P₁] [CompactSpace P₂] [T2Space P₂] [T2Space Γ]
        (q₁ : P₁ →ₜ* Γ) (q₂ : P₂ →ₜ* Γ) (_hq₁ : Function.Surjective q₁)
        (_hC₁ : Subgroup.center q₁.ker = ⊥) (_hC₂ : Subgroup.center q₂.ker = ⊥)
        (j₁ : M[U] ≃ₜ* q₁.ker) (j₂ : M[U'] ≃ₜ* q₂.ker)
        (a₁ : ArithmeticQuotient sigma π.ker) (a₂ : ArithmeticQuotient sigma π'.ker)
        (_ha : arithmeticProjection sigma π a₁ = arithmeticProjection sigma π' a₂)
        (b₁ : P₁) (b₂ : P₂) (γ : Γ) (_hγ : TopologicallyGenerates ({γ} : Set Γ))
        (_hb₁ : q₁ b₁ = γ) (_hb₂ : q₂ b₂ = γ)
        (d₁ : MulAut M[GX]) (d₂ : MulAut M[GY]),
      let i₁ := geometricMixedArithmeticKernelEquiv k K f x sigma
      let i₂ := geometricMixedArithmeticKernelEquiv k K g y sigma
      (∀ z, i₁ (d₁ z) = MulAut.conjNormal a₁ (i₁ z)) →
      (∀ z, i₂ (d₂ z) = MulAut.conjNormal a₂ (i₂ z)) →
      (∀ z, j₁ (s (d₁ z)) = MulAut.conjNormal b₁ (j₁ (s z))) →
      (∀ z, j₂ (t (d₂ z)) = MulAut.conjNormal b₂ (j₂ (t z))) →
      ∃ (R : OverQuotientEquiv q₁.toMonoidHom q₂.toMonoidHom)
        (V : M[U] ≃ₜ* M[U']) (A : Ab[U] ≃ₜ* Ab[U']),
        (∀ z : M[U], R.val (j₁ z : P₁) = (j₂ (V z) : P₂)) ∧
        (∀ z : Ab[U], TopologicalAbelianization.congr V (a[U] z) = a[U'] (A z)) ∧
        (∀ z : Ab[GX], A (f₁ z) = f₂ (geometricAbelianEquivOfMixed k K f g x y sigma Φ hΦ z)) := by
  intro hU hU' ρ τ hρ hτ π π' Φ hΦ P₁ P₂ Γ hG₁ hG₂ hGΓ hP₁ hP₂ hΓ hT₁ hT₂ hTΓ hK₁ hK₂ hS₂ hSΓ
    q₁ q₂ hq₁ hC₁ hC₂ j₁ j₂ a₁ a₂ ha b₁ b₂ γ hγ hb₁ hb₂ d₁ d₂ i₁ i₂ hi₁ hi₂ hd₁ hd₂
  obtain ⟨E, V, A, hE, hV, hA, hASquare⟩ :=
    exists_geometricMixedSpecialization_of_marked_inertia k K f g x y p sigma
      l c d s t hs ht hc hd f₁ f₂ hsq htq hk₁ hk₂ hρ hτ Φ hΦ
  let s₁ := j₁.toMonoidHom.comp s.toMonoidHom
  let s₂ := j₂.toMonoidHom.comp t.toMonoidHom
  let V' := (j₁.symm.trans V).trans j₂
  have hV' (z : M[GX]) : V' (s₁ z) = s₂ (E z) := by
    change j₂ (V (j₁.symm (j₁ (s z)))) = j₂ (t (E z))
    rw [j₁.symm_apply_apply, hV]
  have hs₁ : Function.Surjective s₁ := j₁.surjective.comp hs
  obtain ⟨R, hR, _⟩ := existsUnique_arithmeticSpecialization_of_markedComparison
    (arithmeticProjection sigma π).toMonoidHom (arithmeticProjection sigma π').toMonoidHom
    q₁ q₂ hq₁ hC₁ hC₂ Φ.toMulEquiv hΦ i₁.toMulEquiv i₂.toMulEquiv E.toMulEquiv hE s₁ s₂ hs₁ V' hV'
    a₁ a₂ ha b₁ b₂ γ hγ hb₁ hb₂ d₁ d₂ hi₁ hi₂ hd₁ hd₂
  refine ⟨R, V, A, ?_, hA, hASquare⟩
  intro z
  obtain ⟨w, rfl⟩ := hs z
  exact (hR w).trans (congrArg (fun u => (j₂ u : P₂)) (hV w).symm)

end AnabelianGeometry.WeightFiltration
