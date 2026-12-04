/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.GaloisH1Descent
public import Nyll.EtaleFundamentalGroups.Cohomology.CyclicDeckH1Reduction

/-!
# Transfer bounds for fixed-prime deck faithfulness

The unnormalized transfer constructs a descended multiple of every actual deck-invariant
finite H1 class, without requiring that the fixed coefficient prime be coprime to the cover
degree. The cyclic intermediate reduction is also provided for one specified coefficient
group. These are the geometric transfer inputs for the fixed-prime cardinality argument;
they do not assert Sigma-faithfulness without the remaining cardinality comparison.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open ClassFieldTower.Cohomology

namespace EtaleFundamentalGroups.Cohomology

variable {S : Scheme.{u}} [ConnectedSpace S] (A : FiniteEtale S)
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
variable (xi : Spec (.of Ω) ⟶ A.left)
variable [IsGalois (C := FiniteEtale S) A] [ConnectedSpace A.left]
variable (B : AddCommGrpCat.{u}) [Finite B]

/-- Multiplication by the actual Galois-cover index makes every deck-invariant finite
H1 class descend. The finite coefficient order and covering index need not be coprime. -/
theorem exists_constantH1Pullback_eq_index_nsmul_of_deckInvariant
    (c : Sheaf.H.{u} ((constantSheaf A.left.smallEtaleTopology AddCommGrpCat.{u}).obj B) 1)
    (hinv : ∀ σ : Aut A, constantCohomologyPullback σ.asIso.hom.left B 1 c = c) :
    ∃ b : Sheaf.H.{u} ((constantSheaf S.smallEtaleTopology AddCommGrpCat.{u}).obj B) 1,
      constantCohomologyPullback A.hom B 1 b =
        (pointedCoverOpenSubgroup A xi).toSubgroup.index • c := by
  let : TopologicalSpace (Multiplicative B) := ⊥
  have : DiscreteTopology (Multiplicative B) := ⟨rfl⟩
  let G := Aut (FiniteEtale.fiber (xi ≫ A.hom))
  let H : OpenSubgroup G := pointedCoverOpenSubgroup A xi
  have : H.toSubgroup.Normal :=
    stabilizer_normal_of_isGalois (C := FiniteEtale S)
      (FiniteEtale.fiber (X := S) (xi ≫ A.hom)) A
      (FiniteEtale.liftedFiberPoint A xi)
  let e : Aut (FiniteEtale.fiber xi) ≃ₜ* H :=
    FiniteEtale.fundamentalGroupEquivStabilizerOfLift A xi
  let χ := h1Character B xi c
  let es : H →ₜ* Aut (FiniteEtale.fiber xi) :=
    { __ := e.symm.toMonoidHom
      continuous_toFun := e.symm.continuous }
  let φ : H →ₜ* Multiplicative B := χ.comp es
  have hφ : ∀ (g : G) (h : H), φ (MulAut.conjNormal g h) = φ h := by
    intro g h
    let σ : Aut A :=
      (galoisObjectQuotientMonoidHom (C := FiniteEtale S) (FiniteEtale.fiber (xi ≫ A.hom)) G A
        (FiniteEtale.liftedFiberPoint A xi) g⁻¹).unop
    have hσ : (FiniteEtale.fiber (xi ≫ A.hom)).map σ.asIso.hom
        (FiniteEtale.liftedFiberPoint A xi) =
        g⁻¹ • FiniteEtale.liftedFiberPoint A xi :=
      galoisObjectQuotientMonoidHom_evaluation (C := FiniteEtale S)
        (FiniteEtale.fiber (xi ≫ A.hom)) G A (FiniteEtale.liftedFiberPoint A xi) g⁻¹
    let t := FiniteEtale.deckPointedGeometricFiberIso A xi σ g⁻¹ hσ
    let d := autHomOfCompIso (FiniteEtale.pullback σ.asIso.hom.left) t
    let a := e.symm h
    have ha : FiniteEtale.fundamentalGroupHom A.hom xi a = (h : G) :=
      (FiniteEtale.fundamentalGroupEquivStabilizerOfLift_coe A xi a).symm.trans
        (congrArg (fun k : H => (k : G)) (e.apply_symm_apply h))
    have hd : e (d a) = MulAut.conjNormal g h := by
      apply Subtype.ext
      change (FiniteEtale.fundamentalGroupEquivStabilizerOfLift A xi (d a) : G) =
        g * (h : G) * g⁻¹
      rw [FiniteEtale.fundamentalGroupEquivStabilizerOfLift_coe]
      have ht := FiniteEtale.fundamentalGroupHom_deckPointed A xi σ g⁻¹ hσ a
      change FiniteEtale.fundamentalGroupHom A.hom xi (d a) = _ at ht
      exact ht.trans (by rw [inv_inv, ha])
    have hp : χ (d a) = χ a := by
      have hn := congrArg
        (fun ψ : Aut (FiniteEtale.fiber xi) →ₜ* Multiplicative B => ψ a)
        (h1Character_pointedSchemePullback σ.asIso.hom.left B xi xi t c)
      exact hn.trans (congrArg (fun z => h1Character B xi z a) (hinv σ))
    change χ (e.symm (MulAut.conjNormal g h)) = χ (e.symm h)
    rw [← hd, e.symm_apply_apply]
    exact hp
  have : H.toSubgroup.FiniteIndex := by
    have : Finite (G ⧸ H.toSubgroup) :=
      Finite.of_equiv (MulAction.orbit G (FiniteEtale.liftedFiberPoint A xi))
        (MulAction.orbitEquivQuotientStabilizer G (FiniteEtale.liftedFiberPoint A xi))
    exact Subgroup.finiteIndex_of_finite_quotient
  let ψ := openSubgroupTransfer H φ
  obtain ⟨b, hb⟩ := h1Character_surjective (X := S) B (xi ≫ A.hom) ψ
  refine ⟨b, ?_⟩
  apply h1Character_injective B xi
  apply ContinuousMonoidHom.ext
  intro a
  have hn := congrArg
    (fun ρ : Aut (FiniteEtale.fiber xi) →ₜ* Multiplicative B => ρ a)
    (h1Character_schemePullback (X := A.left) (Y := S) A.hom B xi b)
  calc
    h1Character B xi (constantCohomologyPullback A.hom B 1 b) a =
        h1Character (X := S) B (xi ≫ A.hom) b
          (FiniteEtale.fundamentalGroupHom A.hom xi a) := hn.symm
    _ = ψ (FiniteEtale.fundamentalGroupHom A.hom xi a) :=
      congrArg (fun ρ => ρ (FiniteEtale.fundamentalGroupHom A.hom xi a)) hb
    _ = ψ (e a : G) := congrArg ψ
      (FiniteEtale.fundamentalGroupEquivStabilizerOfLift_coe A xi a).symm
    _ = φ (e a) ^ H.toSubgroup.index :=
      transfer_subtype_eq_pow_of_conjInvariant H.toSubgroup φ.toMonoidHom hφ (e a)
    _ = χ a ^ H.toSubgroup.index :=
      congrArg (fun z => z ^ H.toSubgroup.index) (congrArg χ (e.symm_apply_apply a))
    _ = h1Character B xi (H.toSubgroup.index • c) a := by
      let χadd : Sheaf.H.{u}
          ((constantSheaf A.left.smallEtaleTopology AddCommGrpCat.{u}).obj B) 1 →+
          Additive (Aut (FiniteEtale.fiber xi) →ₜ* Multiplicative B) :=
        h1CharacterAddHom B xi
      have hs := congrArg
        (fun z : Additive (Aut (FiniteEtale.fiber xi) →ₜ* Multiplicative B) => z.toMul a)
        (map_nsmul χadd H.toSubgroup.index c)
      change h1Character B xi (H.toSubgroup.index • c) a =
        (χ ^ H.toSubgroup.index) a at hs
      rw [ContinuousMonoidHom.pow_apply] at hs
      exact hs.symm


end EtaleFundamentalGroups.Cohomology

namespace EtaleFundamentalGroups.Cohomology

/-- A nonidentity deck transformation acting trivially on one specified finite coefficient
system gives a nontrivial cyclic intermediate cover with wholly trivial action on that system. -/
theorem exists_cyclicIntermediate_of_finiteH1Trivial
    {S : Scheme} [ConnectedSpace S] (A : FiniteEtale S) [IsGalois A]
    [ConnectedSpace A.left]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (geom : Spec (.of Ω) ⟶ A.left)
    (σ : Aut A) (hσne : σ ≠ 1)
    (C : AddCommGrpCat.{0}) [Finite C]
    (hσ : ∀ c,
      constantCohomologyPullback σ.asIso.hom.left C 1 c = c) :
    ∃ (B : FiniteEtale S) (_ : ConnectedSpace B.left) (f : A ⟶ B),
      CategoryTheory.PreGaloisCategory.IsGalois (C := FiniteEtale B.left) (FiniteEtale.mk f.left) ∧
      (∃ ρ : Aut (FiniteEtale.mk f.left), ρ ≠ 1) ∧
      (∀ (τ : Aut (FiniteEtale.mk f.left)) c,
        constantCohomologyPullback τ.asIso.hom.left C 1 c = c) := by
  obtain ⟨B, hB, f, hG, hdeck, hrel⟩ :=
    FiniteEtale.exists_intermediate_finiteEtale_of_deckSubgroup A geom
      (Subgroup.zpowers (MulOpposite.op σ))
  have hf : σ.asIso.hom ≫ f = f :=
    (hdeck σ).mpr (Subgroup.mem_zpowers (MulOpposite.op σ))
  let e : A.left ≅ A.left :=
    (FiniteEtale.forget S ⋙ Over.forget S).mapIso σ.asIso
  have hef : e.hom ≫ f.left = f.left :=
    congrArg (fun k : A ⟶ B => k.left) hf
  let ρ : Aut (FiniteEtale.mk f.left) :=
    Aut.of (MorphismProperty.Over.isoMk e hef)
  have hρ : ρ ≠ 1 := by
    intro h
    apply hσne
    apply Aut.ext
    apply Iso.ext
    apply MorphismProperty.Over.Hom.ext
    exact congrArg (fun t : Aut (FiniteEtale.mk f.left) => t.asIso.hom.left) h
  refine ⟨B, hB, f, hG, ⟨ρ, hρ⟩, ?_⟩
  intro τ c
  obtain ⟨τ', heq, hτ'⟩ := hrel τ
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hτ'
  have hm' := congrArg MulOpposite.unop hm
  simp only [MulOpposite.unop_zpow, MulOpposite.unop_op] at hm'
  have hmem : τ' ∈ Subgroup.zpowers σ := by
    rw [← hm']
    exact Subgroup.zpow_mem (Subgroup.zpowers σ) (Subgroup.mem_zpowers σ) m
  rw [← heq]
  exact constantFiniteH1Pullback_eq_self_of_mem_deck_zpowers A geom C σ τ' hσ hmem c

end EtaleFundamentalGroups.Cohomology
