/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupFundamentalGroup
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantFieldInclusionFiberPoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverInjectivity
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Nyll.ProCGroups.Topologies.QuotientMaps

/-! # Realization of a specified open group over the original constant extension -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits ProCGroups

namespace MulAction

/-- A surjection of the stabilizer onto the arithmetic image makes the
geometric kernel transitive on the entire covering fibre. -/
theorem isPretransitive_ker_of_stabilizer_map
    {P Γ S : Type*} [Group P] [Group Γ] [MulAction P S] [IsPretransitive P S]
    (π : P →* Γ) (x : S) (hx : (stabilizer P x).map π = π.range) :
    IsPretransitive π.ker S := by
  have reaches (y : S) : ∃ g : π.ker, g • x = y := by
    obtain ⟨g, hg⟩ := exists_smul_eq P x y
    obtain ⟨h, hh, he⟩ : π g ∈ (stabilizer P x).map π := by
      rw [hx]
      exact ⟨g, rfl⟩
    let t : π.ker := ⟨g * h⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]⟩
    refine ⟨t, ?_⟩
    change (g * h⁻¹) • x = y
    rw [mul_smul, mem_stabilizer_iff.mp ((stabilizer P x).inv_mem hh)]
    exact hg
  constructor
  intro y z
  obtain ⟨g, hg⟩ := reaches y
  obtain ⟨h, hh⟩ := reaches z
  exact ⟨h * g⁻¹, by rw [← hg, mul_smul, inv_smul_smul, hh]⟩

end MulAction

namespace AlgebraicGeometry.FiniteEtale

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
  [IsSepClosed κ] (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X : Scheme.{u}} [ConnectedSpace X]
  (f : X ⟶ Spec (.of k))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)

local notation "bE" => Spec.map (CommRingCat.ofHom (algebraMap k E))
local notation "X_E" => Limits.pullback bE f
local notation "aE" => Limits.pullback.snd bE f
local notation "xE" => arithmeticConstantFieldLift k E κ f x
local notation "hxE" => arithmeticConstantFieldLift_comp k E κ f x
local notation "pE" => pointedFundamentalGroupHom aE xE x hxE
local notation "q" => arithmeticFundamentalGroupHom k κ f x

variable [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f)]

/-- The original open subgroup over a finite constant extension is realized by
a connected cover of that very extension at the canonical lifted point. -/
theorem exists_pointed_openCover_over_constantField
    (U : OpenSubgroup π₁ᵉᵗ(x))
    (hU : U.toSubgroup ≤ E.fixingSubgroup.comap (ContinuousMonoidHom.toMonoidHom q)) :
    ∃ (W : FiniteEtale X_E) (_ : ConnectedSpace W.left)
      (y : Spec (.of Ω) ⟶ W.left) (_hy : y ≫ W.hom = xE)
      (hyX : y ≫ W.hom ≫ aE = x)
      (e : π₁ᵉᵗ(y) ≃ₜ* U.toSubgroup),
      ∀ g : π₁ᵉᵗ(y), (e g).val = pointedFundamentalGroupHom (W.hom ≫ aE) y x hyX g := by
  let : ConnectedSpace ((pullback f).obj (originalConstantFieldCover k E)).left :=
    inferInstanceAs (ConnectedSpace ↑(Limits.pullback bE f))
  let p := pE
  let V : OpenSubgroup π₁ᵉᵗ(xE) :=
    ⟨U.toSubgroup.comap p.toMonoidHom, U.isOpen.preimage p.continuous⟩
  have hU' : U.toSubgroup ≤ p.toMonoidHom.range :=
    (arithmeticConstantFieldLift_range_eq_comap_fixingSubgroup k κ E f x).symm ▸ hU
  have hp : Function.Injective p :=
    pointedFundamentalGroupHom_injective ((pullback f).obj (originalConstantFieldCover k E))
      xE x hxE
  let pV := ContinuousMonoidHom.restrictPreimage p U.toSubgroup
  have hbij : Function.Bijective pV := by
    constructor
    · intro a b hab
      exact Subtype.ext (hp (congrArg (fun z : U.toSubgroup => z.val) hab))
    · intro b
      obtain ⟨a, ha⟩ := hU' b.property
      exact ⟨⟨a, show p a ∈ U from ha.symm ▸ b.property⟩, Subtype.ext ha⟩
  let : CompactSpace V.toSubgroup := V.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  let EV : V.toSubgroup ≃ₜ* U.toSubgroup :=
    ContinuousMulEquiv.ofBijectiveCompactToT2 pV.toMonoidHom pV.continuous hbij
  obtain ⟨W, hW, y, hy, e, he⟩ :=
    exists_connectedCover_lift_fundamentalGroup_equiv_openSubgroup xE V
  have hyX : y ≫ W.hom ≫ aE = x :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ aE) hy).trans hxE)
  refine ⟨W, hW, y, hy, hyX, e.trans EV, fun g => ?_⟩
  change p ((e g).val) = pointedFundamentalGroupHom (W.hom ≫ aE) y x hyX g
  have hh : (e g).val = pointedFundamentalGroupHom W.hom y xE hy g :=
    (he g).trans (pointedFundamentalGroupHom_apply W.hom y xE hy g).symm
  rw [hh]
  exact DFunLike.congr_fun (pointedFundamentalGroupHom_comp W.hom aE y xE x hy hxE) g

end AlgebraicGeometry.FiniteEtale
