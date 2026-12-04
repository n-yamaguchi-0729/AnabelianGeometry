/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.KummerTheory.GeometricCyclicDeckAbsolute
public import Nyll.EtaleFundamentalGroups.GaloisCovers.RetainedFunctionFieldDeck
public import Nyll.AnabelianGeometry.CuspidalInertia.CuspOrbitNaturality

/-! # The native deck quotient of a retained geometric cover -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups
open EtaleFundamentalGroups.Inertia AnabelianGeometry.KummerTheory

namespace AnabelianGeometry.CuspidalInertia

/-- A geometric Galois cover cut out by a subgroup of the retained group
has its native deck quotient with that exact kernel. -/
theorem exists_coverCuspDeckQuotient
    {Y : Scheme} [IsIntegral Y] [IsNormalIntegral Y] [IsLocallyNoetherian Y]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ Y) (W : FiniteEtale Y) (hW : IsGalois W)
    (w : (fiber y).obj W)
    {G : Type*} [Group G] (m : π₁ᵉᵗ(y) →* G) (hm : Function.Surjective m)
    (H : Subgroup G) (hH : MulAction.stabilizer π₁ᵉᵗ(y) w = H.comap m) :
    let : IsGalois W := hW
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra Y.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    ∃ q : G →* Gal(W.left.functionField/Y.functionField),
      Function.Surjective q ∧ q.ker = H ∧
      q.comp m = finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom y W hW w := by
  intro galois integral algebra
  let d := finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom y W hW w
  have hd : d.ker = H.comap m :=
    (finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom_ker y W hW w).trans hH
  have hkill : m.ker ≤ d.ker := by
    intro x hx
    rw [hd]
    change m x ∈ H
    exact (MonoidHom.mem_ker.mp hx).symm ▸ H.one_mem
  let q := m.liftOfSurjective hm ⟨d, hkill⟩
  have hqm : q.comp m = d := m.liftOfRightInverse_comp _ _ _
  have hsurj : Function.Surjective q := by
    intro a
    obtain ⟨x, rfl⟩ := finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom_surjective y W hW w a
    exact ⟨m x, DFunLike.congr_fun hqm x⟩
  refine ⟨q, hsurj, ?_, hqm⟩
  ext a
  obtain ⟨x, rfl⟩ := hm a
  change q (m x) = 1 ↔ m x ∈ H
  have hqx : q (m x) = d x := DFunLike.congr_fun hqm x
  rw [hqx]
  change x ∈ d.ker ↔ x ∈ H.comap m
  rw [hd]

/-- The native deck quotient, computed in the field embedding of the
chosen geometric point, restricts the same absolute Galois elements. -/
theorem coverCuspDeckQuotient_absolute
    {Y : Scheme} [IsIntegral Y] [IsNormalIntegral Y] [IsLocallyNoetherian Y]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] [Algebra Y.functionField Ω]
    [IsSepClosure Y.functionField Ω]
    (W : FiniteEtale Y) (hW : IsGalois W)
    (w : (fiber (Y.genericExtensionMorphism Ω)).obj W)
    {G : Type*} [Group G] (m : π₁ᵉᵗ(Y.genericExtensionMorphism Ω) →* G) :
    let : IsGalois W := hW
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let F := Y.functionField
    let L := W.left.functionField
    let : Algebra F L := finiteEtaleFunctionFieldAlgebra W
    let : _root_.IsGalois F L := isGalois_functionField_of_isGalois_finiteEtale W hW
    let j := finiteEtaleFiberPointFunctionFieldAlgHom W w
    let : Algebra L Ω := j.toRingHom.toAlgebra
    let : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq'
      (RingHom.ext fun a => (j.commutes a).symm)
    ∀ (q : G →* Gal(L/F)),
      q.comp m =
        finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom (Y.genericExtensionMorphism Ω) W hW w →
      ∀ σ : Gal(Ω/F), q (m (absoluteGenericGaloisToFundamentalGroup Y Ω σ)) =
        AlgEquiv.restrictNormalHom (F := F) (K₁ := Ω) L σ := by
  intro hG hInt F L fFL gFL j jL jFL q hq σ
  let t := absoluteGenericGaloisToFundamentalGroup Y Ω σ
  have h : q (m t) = finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom
      (Y.genericExtensionMorphism Ω) W hW w t := DFunLike.congr_fun hq t
  ext a
  apply j.injective
  calc
    j (q (m t) a) = j (finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom
        (Y.genericExtensionMorphism Ω) W hW w t a) :=
      congrArg (fun b : Gal(L/F) => j (b a)) h
    _ = σ (j a) := pointedFunctionFieldDeck_absolute_apply W hW w σ a
    _ = j (AlgEquiv.restrictNormalHom (F := F) (K₁ := Ω) L σ a) :=
      (AlgEquiv.restrictNormal_commutes σ L a).symm

/-- Matching the actual kernels gives the unique comparison of the two
deck quotients, computed on every original retained element. -/
theorem existsUnique_coverCuspDeckEquiv
    {G : Type*} {J : Type*} {D : Type*} {D' : Type*}
    [Group G] [Group J] [Group D] [Group D']
    (φ : G ≃* J) (q : G →* D) (r : J →* D')
    (hq : Function.Surjective q) (hr : Function.Surjective r)
    (h : q.ker.map φ.toMonoidHom = r.ker) :
    ∃! f : D ≃* D', ∀ g, f (q g) = r (φ g) := by
  have hker : (r.comp φ.toMonoidHom).ker = q.ker := by
    rw [← MonoidHom.comap_ker, ← h, Subgroup.comap_map_eq_self_of_injective φ.injective]
  let f₀ := q.liftOfSurjective hq ⟨r.comp φ.toMonoidHom, hker.ge⟩
  have hf : ∀ g, f₀ (q g) = r (φ g) := fun g => q.liftOfRightInverse_comp_apply _ _ _ g
  have hi : Function.Injective f₀ := by
    apply (MonoidHom.ker_eq_bot_iff f₀).mp
    apply le_antisymm ?_ bot_le
    intro d hd
    obtain ⟨g, rfl⟩ := hq d
    have hg : g ∈ (r.comp φ.toMonoidHom).ker := (hf g).symm.trans hd
    exact MonoidHom.mem_ker.mp (hker ▸ hg)
  have hs : Function.Surjective f₀ := by
    intro d
    obtain ⟨a, rfl⟩ := hr d
    obtain ⟨g, rfl⟩ := φ.surjective a
    exact ⟨q g, hf g⟩
  refine ⟨MulEquiv.ofBijective f₀ ⟨hi, hs⟩, hf, ?_⟩
  intro g hg
  apply MulEquiv.ext
  intro x
  obtain ⟨a, rfl⟩ := hq x
  exact (hg a).trans (hf a).symm

/-- The cover cusp correspondence intertwines the actual deck actions
once the deck quotients are computed on the geometric lifts. -/
theorem cuspCoverBoundaryEquiv_deck
    {G J T U D D' B B' : Type*}
    [Group G] [Group J] [Group D] [Group D']
    [MulAction G T] [MulAction J U] [MulAction D B] [MulAction D' B']
    (φ : G ≃* J) (τ : T ≃ U) (he : ∀ (a : G) (x : T), τ (a • x) = φ a • τ x)
    (q : G →* D) (r : J →* D') (hq : Function.Surjective q)
    (δ : D ≃* D') (hδ : ∀ a, δ (q a) = r (φ a))
    (b : T → B) (hs : Function.Surjective b) (b' : U → B')
    (f : B ≃ B') (hf : ∀ t : T, f (b t) = b' (τ t))
    (hb : ∀ (a : G) (t : T), q a • b t = b (a • t))
    (hb' : ∀ (a : J) (t : U), r a • b' t = b' (a • t)) :
    ∀ (d : D) (x : B), f (d • x) = δ d • f x := by
  intro d x
  obtain ⟨a, rfl⟩ := hq d
  obtain ⟨t, rfl⟩ := hs x
  rw [hb, hf, hf, hδ, hb', he]

end AnabelianGeometry.CuspidalInertia
