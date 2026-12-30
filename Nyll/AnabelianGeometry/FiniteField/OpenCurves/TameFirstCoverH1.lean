/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Logic.Function.Conjugate
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.AnabelianGeometry.FiniteField.OpenCurves.TameFirstCoverGeometry
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticCoverKernel
public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryCharacterTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverGroupTransport
public import Nyll.ProCGroups.Abelian.SigmaCoverFrobenius
public import Nyll.ProCGroups.Abelian.FirstCoverFrobeniusTransport
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.SigmaCoverImages
public import Nyll.EtaleFundamentalGroups.Cohomology.SectionCoverCharacters

/-!
# Actual H¹ and Frobenius of a tame first-layer cover

The cover is the actual connected finite étale cover of the inverse image of
an arbitrary open subgroup of the full tame first quotient. Surjectivity onto
the original coefficient Galois group proves geometric connectedness. The
same pointed covering map identifies its arithmetic kernel, and the existing
tame restriction theorem supplies its primary characters. No cohomology
comparison, Frobenius comparison, or normality of the covering subgroup is an
input.
-/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open EtaleFundamentalGroups.Cohomology EtaleCohomology.Classical
open EtaleCohomology (finiteFieldFrobeniusRationalEllAdicCohomology)
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.WeightFiltration
open scoped TensorProduct

namespace AnabelianGeometry.FiniteField

/-- Compose two equivariant linear comparisons using their original maps.
The geometric application supplies both intertwining identities from the
fixed cover and its actual primary character comparison. -/
private theorem linearEquiv_trans_intertwines
    {R : Type*} [Semiring R] {V : Type*} {W : Type*} {Z : Type*}
    [AddCommMonoid V] [AddCommMonoid W] [AddCommMonoid Z]
    [Module R V] [Module R W] [Module R Z]
    (K : V ≃ₗ[R] W) (J : W ≃ₗ[R] Z)
    (F : V →ₗ[R] V) (C : W →ₗ[R] W) (D : Z →ₗ[R] Z)
    (hK : ∀ v : V, K (F v) = C (K v))
    (hJ : J.toLinearMap.comp C = D.comp J.toLinearMap) :
    ∀ v : V, (K.trans J) (F v) = D ((K.trans J) v) := by
  intro v
  calc
    (K.trans J) (F v) = J (K (F v)) :=
      LinearEquiv.trans_apply (e₁₂ := K) (e₂₃ := J) (F v)
    _ = J (C (K v)) := congrArg J (hK v)
    _ = (J.toLinearMap.comp C) (K v) :=
      (LinearMap.comp_apply J.toLinearMap C (K v)).symm
    _ = (D.comp J.toLinearMap) (K v) := LinearMap.congr_fun hJ (K v)
    _ = D (J (K v)) := LinearMap.comp_apply D J.toLinearMap (K v)
    _ = D ((K.trans J) v) :=
      congrArg D (LinearEquiv.trans_apply (e₁₂ := K) (e₂₃ := J) v).symm

/-- Compose the actual arithmetic-kernel comparison with a primary quotient
comparison, retaining the original representatives in the ambient group.
This proof uses abstract groups; the later geometric application supplies
both comparisons from their existing owners. -/
private theorem exists_primaryKernelEquiv_of_representatives
    (ℓ : ℕ) [Fact ℓ.Prime]
    {P R G : Type v}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [T2Space R] [TotallyDisconnectedSpace R]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Type*} {Γ' : Type*} {X : Type*} [Group Γ] [Group Γ']
    (p : P →* Γ) (q : R →* Γ') [CompactSpace q.ker]
    (U : Subgroup P) (e : R ≃ₜ* U)
    (hlabel : ∀ g, q g = 1 ↔ p (e g).val = 1)
    (T : AbelianProPQuotient ℓ (U.comap p.ker.subtype) ≃ₜ* AbelianProPQuotient ℓ G)
    (f : P → X) (inc : G → X)
    (hT : ∀ d : U.comap p.ker.subtype, ∃ v : G, inc v = f d.val.val ∧
      T (AbelianProPQuotient.mk ℓ (U.comap p.ker.subtype) d) =
        AbelianProPQuotient.mk ℓ G v) :
    ∃ Q : AbelianProPQuotient ℓ q.ker ≃ₜ* AbelianProPQuotient ℓ G,
      ∀ d : q.ker, ∃ v : G, inc v = f (e d.val).val ∧
        Q (AbelianProPQuotient.mk ℓ q.ker d) = AbelianProPQuotient.mk ℓ G v := by
  let B := U.comap p.ker.subtype
  let eK : q.ker ≃ₜ* B := arithmeticCoverKernelEquiv p q U e hlabel
  have heK (d : q.ker) : (eK d).val.val = (e d.val).val :=
    arithmeticCoverKernelEquiv_val p q U e hlabel d
  let fK := ContinuousMonoidHom.ofClass eK
  have hfK : fK.toMonoidHom.ker ≤ AbelianProPQuotient.kernel ℓ q.ker := by
    rw [(MonoidHom.ker_eq_bot_iff fK.toMonoidHom).mpr eK.injective]
    exact bot_le
  let P₀ := AbelianProPQuotient.equivOfSurjectiveKernelLe ℓ fK eK.surjective hfK
  refine ⟨P₀.trans T, ?_⟩
  intro d
  obtain ⟨v, hv, hTv⟩ := hT (eK d)
  refine ⟨v, hv.trans (congrArg f (heK d)), ?_⟩
  change T (P₀ (AbelianProPQuotient.mk ℓ q.ker d)) = AbelianProPQuotient.mk ℓ G v
  have hP : P₀ (AbelianProPQuotient.mk ℓ q.ker d) =
      AbelianProPQuotient.mk ℓ B (eK d) :=
    AbelianProPQuotient.equivOfSurjectiveKernelLe_apply_mk ℓ fK eK.surjective hfK d
  rw [hP]
  exact hTv

/-- Reindex the existing pointed-cover stabilizer comparison along a proved
subgroup equality, retaining its literal inclusion in the base group. The
cover and lifted point are fixed inputs; no new cover is selected. -/
private theorem exists_pointedCoverGroupEquiv_of_stabilizer_eq
    {S : Scheme.{u}} [ConnectedSpace S]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (A : FiniteEtale S) (a : Spec (.of Ω) ⟶ A.left)
    (x : Spec (.of Ω) ⟶ S) (hy : a ≫ A.hom = x)
    (N : Subgroup (π₁ᵉᵗ(x)))
    (hS : MulAction.stabilizer (π₁ᵉᵗ(x))
      ((fiberObjEquivHom x A).symm (Over.homMk a hy)) = N) :
    ∃ e : π₁ᵉᵗ(a) ≃ₜ* N,
      ∀ g : π₁ᵉᵗ(a), (e g).val =
        pointedFundamentalGroupHom A.hom a x hy g := by
  let C : MulAction.stabilizer (π₁ᵉᵗ(x))
      ((fiberObjEquivHom x A).symm (Over.homMk a hy)) ≃ₜ* N :=
    { toMulEquiv := MulEquiv.subgroupCongr hS
      continuous_toFun := continuous_subtypeVal.subtype_mk _
      continuous_invFun := continuous_subtypeVal.subtype_mk _ }
  refine ⟨(pointedCoverGroupEquivStabilizer A a x hy).trans C, ?_⟩
  intro g
  change (MulEquiv.subgroupCongr hS
    (pointedCoverGroupEquivStabilizer A a x hy g) : π₁ᵉᵗ(x)) = _
  rw [MulEquiv.subgroupCongr_apply]
  exact pointedCoverGroupEquivStabilizer_coe A a x hy g

/-- Representative compatibility implies rational character naturality for
one fixed primary quotient equivalence. This proof is entirely about abstract
groups; the geometric caller supplies its actual representatives and the
ambient conjugation identity. -/
private theorem primaryCharacter_naturality_of_representatives
    (ℓ : ℕ) [Fact ℓ.Prime]
    {R : Type u} {G : Type v}
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {X : Type*}
    (Q : AbelianProPQuotient ℓ R ≃ₜ* AbelianProPQuotient ℓ G)
    (cR : R →ₜ* R) (cG : G →ₜ* G)
    (f : R → X) (inc : G → X) (hinc : Function.Injective inc)
    (hQmk : ∀ d : R, ∃ z : G, inc z = f d ∧
      Q (AbelianProPQuotient.mk ℓ R d) = AbelianProPQuotient.mk ℓ G z)
    (hcompat : ∀ (d : R) (z : G), inc z = f d → inc (cG z) = f (cR d)) :
    let _moduleR := padicCharacterModule ℓ R
    let _moduleG := padicCharacterModule ℓ G
    let J₀ := primaryPadicCharacterEquiv ℓ Q.symm
    let J := J₀.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _
    J.toLinearMap.comp ((padicCharacterPullback ℓ cR).baseChange ℚ_[ℓ]) =
      ((padicCharacterPullback ℓ cG).baseChange ℚ_[ℓ]).comp J.toLinearMap := by
  intro _moduleR _moduleG J₀ J
  have hQ (v : AbelianProPQuotient ℓ R) :
      Q (AbelianProPQuotient.map ℓ cR v) = AbelianProPQuotient.map ℓ cG (Q v) := by
    have hdexists := AbelianProPQuotient.surjective_mk ℓ R v
    obtain ⟨d, hd⟩ := hdexists
    let d' := cR d
    have hzexists := hQmk d
    let z := Classical.choose hzexists
    have hz := (Classical.choose_spec hzexists).1
    have hQz := (Classical.choose_spec hzexists).2
    have hzexists' := hQmk d'
    let z' := Classical.choose hzexists'
    have hz' := (Classical.choose_spec hzexists').1
    have hQz' := (Classical.choose_spec hzexists').2
    have hconj : z' = cG z := hinc (hz'.trans (hcompat d z hz).symm)
    calc
      Q (AbelianProPQuotient.map ℓ cR v) =
          Q (AbelianProPQuotient.map ℓ cR (AbelianProPQuotient.mk ℓ R d)) :=
        congrArg (fun w => Q (AbelianProPQuotient.map ℓ cR w)) hd.symm
      _ = Q (AbelianProPQuotient.mk ℓ R d') :=
        congrArg Q (AbelianProPQuotient.map_apply_mk (G := R) (H := R) ℓ cR d)
      _ = AbelianProPQuotient.mk ℓ G z' := hQz'
      _ = AbelianProPQuotient.mk ℓ G (cG z) :=
        congrArg (AbelianProPQuotient.mk ℓ G) hconj
      _ = AbelianProPQuotient.map ℓ cG (AbelianProPQuotient.mk ℓ G z) :=
        (AbelianProPQuotient.map_apply_mk (G := G) (H := G) ℓ cG z).symm
      _ = AbelianProPQuotient.map ℓ cG (Q (AbelianProPQuotient.mk ℓ R d)) :=
        congrArg (AbelianProPQuotient.map ℓ cG) hQz.symm
      _ = AbelianProPQuotient.map ℓ cG (Q v) :=
        congrArg (fun w => AbelianProPQuotient.map ℓ cG (Q w)) hd
  have hJ₀ := primaryPadicCharacterEquiv_naturality ℓ Q.symm cG cR (fun v => by
    apply Q.injective
    calc
      Q (Q.symm (AbelianProPQuotient.map ℓ cG v)) =
          AbelianProPQuotient.map ℓ cG v :=
        Q.apply_symm_apply (AbelianProPQuotient.map ℓ cG v)
      _ = AbelianProPQuotient.map ℓ cG (Q (Q.symm v)) :=
        (congrArg (AbelianProPQuotient.map ℓ cG) (Q.apply_symm_apply v)).symm
      _ = Q (AbelianProPQuotient.map ℓ cR (Q.symm v)) :=
        (hQ (Q.symm v)).symm)
  apply TensorProduct.AlgebraTensorModule.ext
  intro qv χ
  change (qv ⊗ₜ[ℤ_[ℓ]] J₀ (padicCharacterPullback ℓ cR χ)) =
    qv ⊗ₜ[ℤ_[ℓ]] (padicCharacterPullback ℓ cG (J₀ χ))
  exact congrArg (fun ψ => qv ⊗ₜ[ℤ_[ℓ]] ψ) (LinearMap.congr_fun hJ₀ χ)

variable (k κ : Type u) [Field k] [Fintype k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U] [IsNormalIntegral U]
  [IsLocallyNoetherian U] [CompactSpace U] [QuasiSeparatedSpace U]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]
  [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) (j ≫ c))]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω]
  [Algebra k Ω] [Algebra κ Ω] [IsScalarTower k κ Ω]
  (xi : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k κ) (j ≫ c))

local notation "b" => Spec.algebraMap k κ
local notation "x" => xi ≫ Limits.pullback.snd b (j ≫ c)
local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) x
local notation "πt" => tameArithmeticProjection k κ c j x
local notation "t" => tameProjection c j x
local notation "Dt" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom πt)

omit [CompactSpace U] [QuasiSeparatedSpace U]
  [ConnectedSpace ↑(Limits.pullback b (j ≫ c))] in
/-- Prove the character and Frobenius comparison for a fixed actual cover,
lifted point and pointed fundamental-group comparison. The public theorem
constructs these inputs from its original open subgroup; this intermediate
statement keeps their geometric definitions outside the character proof. -/
private theorem exists_tameFirstCover_characterFrobenius_of_pointedCover
    (hX : x = U.genericExtensionMorphism Ω)
    (H : OpenSubgroup (ArithmeticFirstQuotient Dt))
    (A : FiniteEtale U) [IsConnected A]
    [CompactSpace A.left] [QuasiSeparatedSpace A.left]
    [hgeoconnected : ConnectedSpace ↑(Limits.pullback b (A.hom ≫ (j ≫ c)))]
    (y : Spec (.of Ω) ⟶ Limits.pullback b (A.hom ≫ (j ≫ c)))
    (hy : (y ≫ Limits.pullback.snd b (A.hom ≫ (j ≫ c))) ≫ A.hom = x)
    (hyκ : y ≫ Limits.pullback.fst b (A.hom ≫ (j ≫ c)) = Spec.algebraMap κ Ω)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k)) :
    let Nt := firstCoverArithmeticSubgroup Dt H
    let N := Nt.comap (t).toMonoidHom (t).continuous_toFun
    let a := y ≫ Limits.pullback.snd b (A.hom ≫ (j ≫ c))
    ∀ (e : π₁ᵉᵗ(a) ≃ₜ* N.toSubgroup)
      (_he : ∀ g : π₁ᵉᵗ(a), (e g).val =
        pointedFundamentalGroupHom A.hom a x hy g),
      let : A.left.Over (Spec (.of k)) := ⟨A.hom ≫ (j ≫ c)⟩
      let G := firstCoverGeometricSubgroup Dt H
      let : Module ℤ_[ℓ] (Additive (G →ₜ* Multiplicative ℤ_[ℓ])) :=
        padicCharacterModule ℓ G
      let V := rationalEllAdicCohomology ℓ (Limits.pullback (A.hom ≫ (j ≫ c)) b) 1
      let W := TensorProduct ℤ_[ℓ] ℚ_[ℓ] (Additive (G →ₜ* Multiplicative ℤ_[ℓ]))
      ∃ E : V ≃ₗ[ℚ_[ℓ]] W,
        ∃ (g : π₁ᵗ(c, j, x)) (hg : arithmeticFirstMk Dt g ∈ H),
          πt g = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ∧
            ∀ a : V, E (finiteFieldFrobeniusRationalEllAdicCohomology k κ A.left ℓ 1 a) =
              ((padicCharacterPullback ℓ
                (originalFirstCoverConjugation Dt H g hg)).baseChange ℚ_[ℓ]) (E a) := by
  intro Nt N a e he overA G moduleG V W
  have : ConnectedSpace A.left := connectedSpace_left_of_isConnected A
  let inclusion := pointedFundamentalGroupHom A.hom a x hy
  let q := arithmeticFundamentalGroupHom k κ (A.hom ≫ (j ≫ c)) a
  have hlabel (g : π₁ᵉᵗ(a)) : q g = 1 ↔ π (e g).val = 1 := by
    have hq : π (e g).val = q g := (congrArg π (he g)).trans
      (arithmeticFundamentalGroupHom_pointed_comp k κ A.hom (j ≫ c) a x hy g)
    exact iff_of_eq (congrArg (fun v : Gal(κ/k) => v = 1) hq.symm)
  let B := N.toSubgroup.comap (π).toMonoidHom.ker.subtype
  let r := tameArithmeticGeometricProjection k κ c j x
  have hG : IsClosed (G : Set Dt) :=
    Nt.isClosed.preimage continuous_subtypeVal
  have : CompactSpace B :=
    (N.isClosed.preimage continuous_subtypeVal).isClosedEmbedding_subtypeVal.compactSpace
  let T : AbelianProPQuotient ℓ B ≃ₜ* AbelianProPQuotient ℓ G :=
    tameArithmeticCoverPrimaryEquiv k κ c j x ℓ hℓ G hG
  have hT (d : B) : ∃ v : G, v.val.val = t d.val.val ∧
      T (AbelianProPQuotient.mk ℓ B d) = AbelianProPQuotient.mk ℓ G v := by
    refine ⟨ContinuousMonoidHom.restrictPreimage r G d, rfl, ?_⟩
    exact tameArithmeticCoverPrimaryEquiv_apply_mk k κ c j x ℓ hℓ G hG d
  have hQexists := exists_primaryKernelEquiv_of_representatives
    ℓ (π).toMonoidHom q.toMonoidHom N.toSubgroup e hlabel T
    t (fun v : G => v.val.val) hT
  obtain ⟨Q, hQmk⟩ := hQexists
  let : Module ℤ_[ℓ] (Additive (q.toMonoidHom.ker →ₜ* Multiplicative ℤ_[ℓ])) :=
    padicCharacterModule ℓ q.toMonoidHom.ker
  have hFexists := exists_finiteEtale_arithmeticFrobenius_characterComparison
    k κ (j ≫ c) A y (hy.trans hX) hyκ ℓ
  obtain ⟨gA, hgA, hFrob⟩ := hFexists
  let g := t (e gA).val
  have hg : arithmeticFirstMk Dt g ∈ H := (e gA).property
  let cA := ContinuousMonoidHom.ofClass
    (Subgroup.conjNormalContinuousMulEquiv q.toMonoidHom.ker gA)
  let cG := originalFirstCoverConjugation Dt H g hg
  let J₀ := primaryPadicCharacterEquiv ℓ Q.symm
  let J := J₀.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _
  have hJ : J.toLinearMap.comp ((padicCharacterPullback ℓ cA).baseChange ℚ_[ℓ]) =
      ((padicCharacterPullback ℓ cG).baseChange ℚ_[ℓ]).comp J.toLinearMap := by
    apply primaryCharacter_naturality_of_representatives ℓ Q cA cG
      (fun d : q.toMonoidHom.ker => t (e d.val).val)
      (fun z : G => z.val.val) (fun _ _ h => Subtype.ext (Subtype.ext h)) hQmk
    intro d z hz
    change g * z.val.val * g⁻¹ = t (e (gA * d.val * gA⁻¹)).val
    calc
      g * z.val.val * g⁻¹ = g * t (e d.val).val * g⁻¹ :=
        congrArg (fun w : π₁ᵗ(c, j, x) => g * w * g⁻¹) hz
      _ = t (e (gA * d.val * gA⁻¹)).val := by
        change t (e gA).val * t (e d.val).val * (t (e gA).val)⁻¹ =
          t (e (gA * d.val * gA⁻¹)).val
        simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
  have : ConnectedSpace ↑(Limits.pullback b (A.left ↘ Spec (.of k))) := by
    change ConnectedSpace ↑(Limits.pullback b (A.hom ≫ (j ≫ c)))
    exact hgeoconnected
  let K := rationalConstantFieldKernelCharacterEquiv k κ A.left y ℓ
  refine ⟨K.trans J, g, hg, ?_, ?_⟩
  · calc
      πt g = π (e gA).val := tameArithmeticProjection_apply_projection k κ c j x _
      _ = π (inclusion gA) := congrArg π (he gA)
      _ = q gA := arithmeticFundamentalGroupHom_pointed_comp k κ A.hom (j ≫ c) a x hy gA
      _ = FiniteField.frobeniusAlgEquivOfAlgebraic k κ := hgA
  · have hcomp := linearEquiv_trans_intertwines K J
      (finiteFieldFrobeniusRationalEllAdicCohomology k κ A.left ℓ 1)
      ((padicCharacterPullback ℓ cA).baseChange ℚ_[ℓ])
      ((padicCharacterPullback ℓ cG).baseChange ℚ_[ℓ]) hFrob hJ
    exact hcomp

/-- The actual first-layer tame cover has the rational character module of
its original tame geometric subgroup. Its actual geometric Frobenius acts
through an arithmetic lift in that same covering subgroup. -/
theorem exists_tameFirstCover_characterFrobenius
    (hX : x = U.genericExtensionMorphism Ω)
    (hκ : xi ≫ Limits.pullback.fst b (j ≫ c) = Spec.algebraMap κ Ω)
    (H : OpenSubgroup (ArithmeticFirstQuotient Dt))
    (hH : Function.Surjective
      ((arithmeticFirstProjection πt).toMonoidHom.comp H.toSubgroup.subtype))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k)) :
    let Nt := firstCoverArithmeticSubgroup Dt H
    let N := Nt.comap (t).toMonoidHom (t).continuous_toFun
    let A := openSubgroupCover (fiber x) N
    let : A.left.Over (Spec (.of k)) := ⟨A.hom ≫ (j ≫ c)⟩
    let G := firstCoverGeometricSubgroup Dt H
    let : Module ℤ_[ℓ] (Additive (G →ₜ* Multiplicative ℤ_[ℓ])) :=
      padicCharacterModule ℓ G
    let V := rationalEllAdicCohomology ℓ (Limits.pullback (A.hom ≫ (j ≫ c)) b) 1
    let W := TensorProduct ℤ_[ℓ] ℚ_[ℓ] (Additive (G →ₜ* Multiplicative ℤ_[ℓ]))
    ∃ E : V ≃ₗ[ℚ_[ℓ]] W,
      ∃ (g : π₁ᵗ(c, j, x)) (hg : arithmeticFirstMk Dt g ∈ H),
        πt g = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ∧
          ∀ a : V, E (finiteFieldFrobeniusRationalEllAdicCohomology k κ A.left ℓ 1 a) =
            ((padicCharacterPullback ℓ
              (originalFirstCoverConjugation Dt H g hg)).baseChange ℚ_[ℓ]) (E a) := by
  intro Nt N A overA G moduleG V W
  let point := openSubgroupCoverPoint (fiber x) N
  have hgeoconnected : ConnectedSpace ↑(Limits.pullback b (A.hom ≫ (j ≫ c))) :=
    connectedSpace_tameFirstCover k κ c j xi H hH
  have : CompactSpace ((Functor.fromPUnit U).obj A.right) :=
    inferInstanceAs (CompactSpace U)
  have : QuasiSeparatedSpace ((Functor.fromPUnit U).obj A.right) :=
    inferInstanceAs (QuasiSeparatedSpace U)
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : QuasiSeparatedSpace A.left := quasiSeparatedSpace_of_quasiSeparated A.hom
  have : ConnectedSpace A.left := connectedSpace_left_of_isConnected A
  let z := actualFiberPointLift x A point
  have hz : z ≫ A.hom = x := actualFiberPointLift_comp x A point
  let y : Spec (.of Ω) ⟶ Limits.pullback b (A.hom ≫ (j ≫ c)) :=
    Limits.pullback.lift (xi ≫ Limits.pullback.fst b (j ≫ c)) z (by
      rw [Category.assoc, Limits.pullback.condition]
      change xi ≫ Limits.pullback.snd b (j ≫ c) ≫ (j ≫ c) = z ≫ A.hom ≫ (j ≫ c)
      rw [← Category.assoc, ← hz, Category.assoc])
  have hysnd : y ≫ Limits.pullback.snd b (A.hom ≫ (j ≫ c)) = z :=
    Limits.pullback.lift_snd _ _ _
  have hyκ : y ≫ Limits.pullback.fst b (A.hom ≫ (j ≫ c)) =
      xi ≫ Limits.pullback.fst b (j ≫ c) := Limits.pullback.lift_fst _ _ _
  let a := y ≫ Limits.pullback.snd b (A.hom ≫ (j ≫ c))
  have hy : a ≫ A.hom = x := by
    change (y ≫ Limits.pullback.snd b (A.hom ≫ (j ≫ c))) ≫ A.hom = x
    rw [hysnd]
    exact hz
  have hpoint : (fiberObjEquivHom x A).symm (Over.homMk a hy) = point := by
    apply (fiberObjEquivHom x A).injective
    rw [Equiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    exact hysnd
  have hS : MulAction.stabilizer (π₁ᵉᵗ(x))
      ((fiberObjEquivHom x A).symm (Over.homMk a hy)) = N.toSubgroup := by
    rw [hpoint]
    exact openSubgroupCoverPoint_stabilizer (fiber x) N
  have hex :=
    exists_pointedCoverGroupEquiv_of_stabilizer_eq A a x hy N.toSubgroup hS
  obtain ⟨e, he⟩ := hex
  exact exists_tameFirstCover_characterFrobenius_of_pointedCover
    k κ c j xi hX H A y hy (hyκ.trans hκ) ℓ hℓ e he

end AnabelianGeometry.FiniteField

namespace AnabelianGeometry.FiniteField

section OriginalMarkedTameFirstCoverComparison

variable (k κ : Type u) [Field k] [Fintype k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C₁ U₁ C₂ U₂ : Scheme.{u}}
  [IsIntegral C₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsLocallyNoetherian U₁] [CompactSpace U₁] [QuasiSeparatedSpace U₁]
  [IsIntegral C₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  [IsLocallyNoetherian U₂] [CompactSpace U₂] [QuasiSeparatedSpace U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₁]
  (j₁ : U₁ ⟶ C₁) [IsOpenImmersion j₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₂]
  (j₂ : U₂ ⟶ C₂) [IsOpenImmersion j₂]
  [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁))]
  [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂))]
  {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂]
  [Algebra k Ω₁] [Algebra κ Ω₁] [IsScalarTower k κ Ω₁]
  [Algebra k Ω₂] [Algebra κ Ω₂] [IsScalarTower k κ Ω₂]
  (xi₁ : Spec (.of Ω₁) ⟶ Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁))
  (xi₂ : Spec (.of Ω₂) ⟶ Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂))

local notation "b" => Spec.algebraMap k κ
local notation "x₁" => xi₁ ≫ Limits.pullback.snd b (j₁ ≫ c₁)
local notation "x₂" => xi₂ ≫ Limits.pullback.snd b (j₂ ≫ c₂)
local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁
local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂
local notation "D₁" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁)
local notation "D₂" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂)

/-- The given marked mixed isomorphism identifies the actual rational H¹
and geometric Frobenius of the corresponding original connected tame
first-layer covers. Both covers, their H¹ comparisons, and the arithmetic
lifts are constructed from the original open subgroup and the same Φ. -/
theorem exists_original_tameFirstCover_h1_frobenius_comparison
    (hX₁ : x₁ = U₁.genericExtensionMorphism Ω₁)
    (hX₂ : x₂ = U₂.genericExtensionMorphism Ω₂)
    (hκ₁ : xi₁ ≫ Limits.pullback.fst b (j₁ ≫ c₁) = Spec.algebraMap κ Ω₁)
    (hκ₂ : xi₂ ≫ Limits.pullback.fst b (j₂ ≫ c₂) = Spec.algebraMap κ Ω₂)
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma D₁ ≃ₜ* ArithmeticQuotient sigma D₂)
    (hΦ : ∀ g, arithmeticProjection sigma π₂ (Φ g) = arithmeticProjection sigma π₁ g)
    (H : OpenSubgroup (ArithmeticFirstQuotient D₁))
    (hH : Function.Surjective
      ((arithmeticFirstProjection π₁).toMonoidHom.comp H.toSubgroup.subtype))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓsigma : ℓ ∈ sigma) (hℓ : IsUnit (ℓ : k)) :
    let H₂ := transportFirstOpenSubgroup sigma π₁ π₂ Φ hΦ H
    let N₁ := (firstCoverArithmeticSubgroup D₁ H).comap
      (tameProjection c₁ j₁ x₁).toMonoidHom (tameProjection c₁ j₁ x₁).continuous_toFun
    let N₂ := (firstCoverArithmeticSubgroup D₂ H₂).comap
      (tameProjection c₂ j₂ x₂).toMonoidHom (tameProjection c₂ j₂ x₂).continuous_toFun
    let A₁ := openSubgroupCover (fiber x₁) N₁
    let A₂ := openSubgroupCover (fiber x₂) N₂
    let : A₁.left.Over (Spec (.of k)) := ⟨A₁.hom ≫ (j₁ ≫ c₁)⟩
    let : A₂.left.Over (Spec (.of k)) := ⟨A₂.hom ≫ (j₂ ≫ c₂)⟩
    ∃ E : rationalEllAdicCohomology ℓ (Limits.pullback (A₂.hom ≫ (j₂ ≫ c₂)) b) 1 ≃ₗ[ℚ_[ℓ]]
        rationalEllAdicCohomology ℓ (Limits.pullback (A₁.hom ≫ (j₁ ≫ c₁)) b) 1,
      ∀ a, E (finiteFieldFrobeniusRationalEllAdicCohomology k κ A₂.left ℓ 1 a) =
        finiteFieldFrobeniusRationalEllAdicCohomology k κ A₁.left ℓ 1 (E a) := by
  intro H₂ N₁ N₂ A₁ A₂ over₁ over₂
  let Ψ := firstEquivOfMarked sigma π₁ π₂ Φ hΦ
  have hH₂ : Function.Surjective
      ((arithmeticFirstProjection π₂).toMonoidHom.comp H₂.toSubgroup.subtype) := by
    intro γ
    obtain ⟨q, hq⟩ := hH γ
    have hmem : Ψ q.val ∈ H₂ := by
      change Ψ.symm (Ψ q.val) ∈ H
      rw [ContinuousMulEquiv.symm_apply_apply]
      exact q.property
    refine ⟨⟨Ψ q.val, hmem⟩, ?_⟩
    exact (firstEquivOfMarked_over_base sigma π₁ π₂ Φ hΦ q.val).trans hq
  obtain ⟨E₁, g₁, hg₁, hF₁, hE₁⟩ :=
    exists_tameFirstCover_characterFrobenius k κ c₁ j₁ xi₁ hX₁ hκ₁ H hH ℓ hℓ
  obtain ⟨E₂, g₂, hg₂, hF₂, hE₂⟩ :=
    exists_tameFirstCover_characterFrobenius k κ c₂ j₂ xi₂ hX₂ hκ₂ H₂ hH₂ ℓ hℓ
  let G₁ := firstCoverGeometricSubgroup D₁ H
  let G₂ := firstCoverGeometricSubgroup D₂ H₂
  let : Module ℤ_[ℓ] (Additive (G₁ →ₜ* Multiplicative ℤ_[ℓ])) := padicCharacterModule ℓ G₁
  let : Module ℤ_[ℓ] (Additive (G₂ →ₜ* Multiplicative ℤ_[ℓ])) := padicCharacterModule ℓ G₂
  let C₀ := firstCoverPadicCharacterEquivOfMarked sigma π₁ π₂ Φ hΦ ℓ hℓsigma H
  let C := C₀.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _
  let F₁ := (padicCharacterPullback ℓ
    (originalFirstCoverConjugation D₁ H g₁ hg₁)).baseChange ℚ_[ℓ]
  have hC := firstCoverRationalCharacterEquivOfMarked_conjugation
    sigma π₁ π₂ Φ hΦ ℓ hℓsigma H g₁ g₂ hg₁ hg₂ (hF₂.trans hF₁.symm)
  let F₂ := (padicCharacterPullback ℓ
    (originalFirstCoverConjugation D₂ H₂ g₂ hg₂)).baseChange ℚ_[ℓ]
  have hCF (v) : C (F₂ v) = F₁ (C v) := LinearMap.congr_fun hC v
  have hE₁inv := Function.Semiconj.inverse_left hE₁
    E₁.symm_apply_apply E₁.apply_symm_apply
  exact ⟨(E₂.trans C).trans E₁.symm,
    Function.Semiconj.trans (Function.Semiconj.trans hE₂ hCF) hE₁inv⟩

end OriginalMarkedTameFirstCoverComparison

end AnabelianGeometry.FiniteField
