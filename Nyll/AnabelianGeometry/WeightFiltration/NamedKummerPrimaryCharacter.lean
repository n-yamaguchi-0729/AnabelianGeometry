/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.FiniteBoundaryValueRigidity
public import Nyll.AnabelianGeometry.WeightFiltration.NamedKummerFiniteResidue
public import Nyll.ProCGroups.ProC.PrimaryBoundaryCharacterTransport

/-!
# Geometric comparison of the original finite Kummer characters

The original named cover has its literal divisor orders as boundary values.
Transport by the primary abelian comparison scales matching boundary values
by the common p-adic unit, and genus-zero rigidity gives the same equality
on the entire original geometric character.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve SchemeTheory
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Cohomology
open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] proCResidualCore_isClosed

local instance namedKummerAbelianTDS
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (TopologicalAbelianization G) :=
  totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)

variable
    {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F]
    (M : CurveModel K F)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra F X.functionField]
    (hfield : algebraMap F X.functionField = (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra X.functionField Ω] [Algebra F Ω]
    [IsScalarTower F X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω] [IsSepClosure F Ω]
    [∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower v.val.toValuationSubring F Ω]
    [Algebra K Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower K v.val.toValuationSubring Ω]
    (Q : ∀ v : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
    [∀ v, (Q v).IsMaximal]

local notation "ξ₀" => Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫
  X.fromSpecStalk (genericPoint X)
local notation "B₀" => TopologicalAbelianization (Aut (FiniteEtale.fiber ξ₀))

omit [Algebra.EssFiniteType K F] [IsCurveOver K F] in
/-- The value of the original named Kummer character on a boundary element
is the common root raised to its original function order modulo the exponent. -/
theorem namedKummer_character_boundary_value
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : K))
    (w : Pic0.openKummerUnits K F (M.openBoundaryPlaces j) n)
    (v : M.openBoundaryPlaces j) (t : (primeToRootsSystem K K).inverseLimit) :
    let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
    let : TopologicalSpace (rootsOfUnity (n : ℕ) K) := ⊥
    let A := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K))
    let y := CurveModel.OpenKummer.kummerEtaleClass M (M.openBoundaryPlaces j) n w j hj
      (M.place_not_mem_openBoundaryPlaces j) hn ξ₀
    h1AbelianCharacter A ξ₀ y (boundaryPlaceInertiaHom M j hj hfield Q v t) =
      (show rootsOfUnity (n : ℕ) K from (primeToRootsSystem K K).projection ⟨n.val, hn⟩ t) ^
        ((v.val.ord (w.val : F) : ZMod (n : ℕ))).val := by
  intro nz topo A y
  have h := boundaryPlaceInertiaHom_h1Value M j hj hfield Q n hn v y t
  change h1AbelianCharacter A ξ₀ y (boundaryPlaceInertiaHom M j hj hfield Q v t) =
    (show rootsOfUnity (n : ℕ) K from (primeToRootsSystem K K).projection ⟨n.val, hn⟩ t) ^
      (finiteResidue M n j hj hn ξ₀ y v).val at h
  have hr : finiteResidue M n j hj hn ξ₀ y v = (v.val.ord (w.val : F) : ZMod (n : ℕ)) :=
    finiteResidue_namedKummer_apply M n j hj hn ξ₀ w v
  rw [hr] at h
  exact h

/-- A comparison on original primary inertia parameters transports the entire finite named
Kummer character whenever the corresponding orders agree. -/
theorem namedKummer_character_primary_transport
    (p : ℕ) [Fact p.Prime] (m : ℕ) (n : ℕ+) (hm : (n : ℕ) = p ^ m)
    (hn : IsUnit ((n : ℕ) : K)) (hg : genusFF K F = 0)
    (w : Pic0.openKummerUnits K F (M.openBoundaryPlaces j) n)
    {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C]
    [CompactSpace C] [T2Space C] [TotallyDisconnectedSpace C]
    (c : M.openBoundaryPlaces j → (primeToRootsSystem K K).inverseLimit →ₜ* C)
    (α : (B₀ ⧸ proCResidualCore (FiniteGroupClass.pGroup p) B₀) ≃ₜ*
      (C ⧸ proCResidualCore (FiniteGroupClass.pGroup p) C))
    (e : Multiplicative ℤ_[p] ≃ₜ*
      ((primeToRootsSystem K K).inverseLimit ⧸ proCResidualCore (FiniteGroupClass.pGroup p)
        (primeToRootsSystem K K).inverseLimit))
    (u : ℤ_[p])
    (hu : ∀ (v : M.openBoundaryPlaces j) (a : ℤ_[p]),
      α (primaryQuotientMap p (boundaryPlaceInertiaHom M j hj hfield Q v)
        (e (Multiplicative.ofAdd a))) =
      primaryQuotientMap p (c v) (e (Multiplicative.ofAdd (u * a)))) :
    let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
    let : TopologicalSpace (rootsOfUnity (n : ℕ) K) := ⊥
    let : DiscreteTopology (rootsOfUnity (n : ℕ) K) := ⟨rfl⟩
    let A := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K))
    let y := CurveModel.OpenKummer.kummerEtaleClass M (M.openBoundaryPlaces j) n w j hj
      (M.place_not_mem_openBoundaryPlaces j) hn ξ₀
    let hkill : ∀ z : rootsOfUnity (n : ℕ) K, z ^ p ^ m = 1 := fun z =>
      Subtype.ext (hm ▸ (mem_rootsOfUnity (n : ℕ) z.val).mp z.property)
    ∀ χ : C →ₜ* rootsOfUnity (n : ℕ) K,
      (∀ v t, χ (c v t) =
        (show rootsOfUnity (n : ℕ) K from (primeToRootsSystem K K).projection ⟨n.val, hn⟩ t) ^
          ((v.val.ord (w.val : F) : ZMod (n : ℕ))).val) →
      ∀ a : B₀,
        finitePrimaryCharacter p χ m hkill
            (α (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) B₀) a)) =
          h1AbelianCharacter A ξ₀ y a ^ (u.toZModPow m).val := by
  intro nz topo disc A y hkill χ hvalues
  let χ₀ := ((finitePrimaryCharacter p χ m hkill).comp
    (ContinuousMonoidHom.toContinuousMonoidHom α)).comp
      (ContinuousMonoidHom.quotientMk (proCResidualCore (FiniteGroupClass.pGroup p) B₀))
  let b := boundaryPlaceInertiaHom M j hj hfield Q
  let r := (u.toZModPow m).val
  have hb (v : M.openBoundaryPlaces j) (t : (primeToRootsSystem K K).inverseLimit) :
      χ₀ (b v t) = h1AbelianCharacter A ξ₀ y (b v t) ^ r := by
    change finitePrimaryCharacter p χ m hkill
        (α (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) B₀) (b v t))) = _
    have h := primaryBoundary_character_transport_eq_pow p (b v) (c v)
      α.toMulEquiv e u (hu v) χ m hkill t
    exact h.trans (congrArg (· ^ r) ((hvalues v t).trans
      (namedKummer_character_boundary_value M j hj hfield Q n hn w v t).symm))
  have hchar := character_eq_of_boundary_power_values M j hj hfield Q n hn hg y r χ₀ hb
  intro a
  change χ₀ a = _
  rw [hchar]
  let f : FiniteKummerH1 K X n →+ Additive (B₀ →ₜ* rootsOfUnity (n : ℕ) K) :=
    h1AbelianCharacterAddHom A ξ₀
  change (f (r • y)).toMul a = ((f y).toMul a) ^ r
  simpa only [toMul_nsmul, ContinuousMonoidHom.pow_apply] using
    congrArg (fun g : Additive (B₀ →ₜ* rootsOfUnity (n : ℕ) K) => g.toMul a) (map_nsmul f r y)

end AnabelianGeometry.WeightFiltration
