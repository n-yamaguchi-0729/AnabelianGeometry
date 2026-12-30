/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.TameGeometricOuterCharZero
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-! # Mixed outer isomorphisms and the tame and étale comparisons -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups.Tame ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

section Group

universe u v

variable {P Q : Type u} {Γ : Type v}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
  [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  (sigma : Set ℕ) (p : P →ₜ* Γ) (q : Q →ₜ* Γ)

omit [IsTopologicalGroup P] [CompactSpace P] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Γ] in
private theorem OverQuotientEquiv.map_kernel
    (e : OverQuotientEquiv p.toMonoidHom q.toMonoidHom) :
    p.ker.map e.val.toMulEquiv.toMonoidHom = q.ker := by
  have h : p.ker = q.ker.comap e.val.toMulEquiv.toMonoidHom := by
    ext z
    change p z = 1 ↔ q (e.val z) = 1
    have hz : q (e.val z) = p z := e.property z
    exact Iff.of_eq (congrArg (· = 1) hz.symm)
  rw [h, Subgroup.map_comap_eq_self_of_surjective e.val.surjective]

/-- The actual arithmetic equivalence induces the mixed arithmetic equivalence. -/
def OverQuotientEquiv.mixed
    (e : OverQuotientEquiv p.toMonoidHom q.toMonoidHom) :
    OverQuotientEquiv (arithmeticProjection sigma p).toMonoidHom
      (arithmeticProjection sigma q).toMonoidHom := by
  let : CompactSpace p.ker :=
    (ProCGroups.ContinuousMonoidHom.isClosed_ker p).isClosedEmbedding_subtypeVal.compactSpace
  let : CompactSpace q.ker :=
    (ProCGroups.ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace
  exact ⟨arithmeticCongr sigma p.ker q.ker e.val (e.map_kernel p q),
    arithmeticCongr_over_base sigma p q e.val (e.map_kernel p q) e.property⟩

/-- Passage to the mixed quotient preserves the actual geometric conjugator. -/
theorem GeometricInnerRelated.mixed
    {e f : OverQuotientEquiv p.toMonoidHom q.toMonoidHom} (h : GeometricInnerRelated e f) :
    GeometricInnerRelated (e.mixed sigma p q) (f.mixed sigma p q) := by
  obtain ⟨a, ha, h⟩ := h
  let m := arithmeticMk sigma q.ker
  refine ⟨m a, ha, ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel sigma p.ker) z
  change m (f.val x) = m a * m (e.val x) * (m a)⁻¹
  rw [h x, map_mul, map_mul, map_inv]

/-- The canonical map from full geometric outer classes to mixed geometric outer classes. -/
def OuterEquiv.mixed : OuterEquiv p.toMonoidHom q.toMonoidHom →
    OuterEquiv (arithmeticProjection sigma p).toMonoidHom
      (arithmeticProjection sigma q).toMonoidHom :=
  Quotient.map (OverQuotientEquiv.mixed sigma p q)
    (fun _ _ h => GeometricInnerRelated.mixed sigma p q h)

end Group

section Schemes

universe w

variable (k : Type w) [Field k] [CharZero k]
  {C D X Y : Scheme.{w}} [IsIntegral C] [IsIntegral D] [IsIntegral X] [IsIntegral Y]
  (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
  (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
  {Ω Λ : Type w} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y) (sigma : Set ℕ)

local notation "K" => AlgebraicClosure k
local notation "p" => arithmeticFundamentalGroupHom k K (j ≫ c) x
local notation "q" => arithmeticFundamentalGroupHom k K (i ≫ d) y
local notation "pT" => tameArithmeticProjection k K c j x
local notation "qT" => tameArithmeticProjection k K d i y

/-- The actual étale and tame mixed outer isomorphism spaces agree in characteristic zero. -/
def etaleTameMixedOuterEquivOfCharZero :
    OuterEquiv (arithmeticProjection sigma p).toMonoidHom
      (arithmeticProjection sigma q).toMonoidHom ≃
    OuterEquiv (arithmeticProjection sigma pT).toMonoidHom
      (arithmeticProjection sigma qT).toMonoidHom :=
  OuterEquiv.transport
    (OuterEquiv.mk ((etaleToTameOverEquivOfCharZero k K c j x).mixed sigma p pT))
    (OuterEquiv.mk ((etaleToTameOverEquivOfCharZero k K d i y).mixed sigma q qT))

end Schemes

end AnabelianGeometry.ArithmeticIsomorphisms
