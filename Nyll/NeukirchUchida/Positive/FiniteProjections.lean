/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ProjectedValue
public import Nyll.NeukirchUchida.Positive.OrbitSlices
public import Nyll.NeukirchUchida.Positive.ProjectedLevels

/-! # Projecting every finite level with the same coefficient action -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField IsLocalRing KummerMap GaloisCohomology Filter
open Horizontal (GenericFamily)
open scoped Horizontal

universe u v w z

variable {K : Type u} {L : Type v} {A : Type w} {B : Type z}
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K] [Infinite L]
    [Algebra (ZMod p) A] [CharP A p] [IsAlgClosed A]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} (ih : RealizationAt.{u, v, w, z} p d)
    (hK : Algebra.trdeg (ZMod p) K = ↑(d + 1)) (hL : Algebra.trdeg (ZMod p) L = ↑(d + 1))

local notation "C" => algebraicClosure (ZMod p) A
local notation "inclC" => algebraMap (algebraicClosure (ZMod p) A) A

variable [IsAlgClosed (algebraicClosure (ZMod p) A)]
    {b : algebraicClosure (ZMod p) A →+* B}
    (h : Horizontal.Aligned φ (algebraMap (algebraicClosure (ZMod p) A) A) b)

variable {l : Ultrafilter (ℕ × algebraicClosure (ZMod p) A)}
    {U : (ℕ × algebraicClosure (ZMod p) A) → ValuationSubring A}
    (P : ∀ (g : RingAut A) j, DivisorMatch φ ((U j).comap g.toRingHom) p d)
    (hU : ∀ j, IsDivisorial (ZMod p) ((U j).comap (algebraMap K A)))
    (hu : GenericFamily l.toFilter U) (hw : ∀ g, GenericFamily l.toFilter (fun j ↦ (P g j).W))

include ih hK hL h hU hu hw in
/-- Varying the finite level and its rational coordinates never changes
the chosen map on residue fields. The constant extension accommodates
all translates without increasing the projection degree. -/
theorem projected_levels_of_orbit (e : C ≃+* C)
    (he : ∀ᶠ j in l, SameFrobeniusOrbit p ((P 1 j).weight inclC b) e) :
    ProjectedLevels p φ l U (fun j ↦ (P 1 j).W)
      (fun j ↦ adjustedEmbedding (U j) 1 (P 1 j) inclC b e) := by
  intro H M _ _ _ _ _ _ _ _ _ k _ s _ hs x hx
  obtain ⟨H', N, _, _, _, _, _, _, _, _, _, k', _, _, t, _, w₀, ht, -, hD,
    -, hwe, hb, hf, hcl, hd, hn, hbase, hfix⟩ :=
    exists_enlarged_projection (p := p) h H hs
  let R := adjoin k' t
  obtain ⟨E, hE, I, hi, o, g, σ, -, hle, hsize, ho, -, hgw, hσ, hnorm⟩ :=
    exists_projection_conjugates R N A _ hd hn hbase
  obtain ⟨j, hj⟩ := hx.exists
  have hne (c : C) : (x : B) ≠ b c :=
    sub_ne_zero.mp (hj.sub_embedding_ne_zero (k := ZMod p) b c)
  exact projected_value_of_orbit ih hK hL h H' ht g σ hσ hnorm P hU hu hw w₀
    hwe hb hgw o ho hle hsize e he _ hfix (hD x.property) (fun c _ ↦ hne c)

end Nyll.NeukirchUchida.Positive
