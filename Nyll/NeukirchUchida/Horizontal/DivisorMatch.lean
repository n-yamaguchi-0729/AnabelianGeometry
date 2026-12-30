/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.DivisorTransport
public import Nyll.NeukirchUchida.Horizontal.ResidueQuotient
public import Nyll.NeukirchUchida.Outer

/-! # Reconstructing residues one dimension lower -/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing Nyll.NeukirchUchida.Cyclotomic WithZero

universe u v w z

/-- The induction statement in a fixed dimension, for all choices of fields
and algebraic closures in the four indicated universes. -/
def PointedAt (d : ℕ) : Prop :=
  ∀ (K : Type u) (L : Type v) (A : Type w) (B : Type z)
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    [CharZero K] [CharZero L] [Algebra.EssFiniteType ℚ K] [Algebra.EssFiniteType ℚ L]
    [IsAlgClosure K A] [IsAlgClosure L B], Algebra.trdeg ℚ K = d →
      Algebra.trdeg ℚ L = d → Pointed K L A B

variable {K : Type u} {L : Type v} {A : Type w} {B : Type z}
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]

/-- The data obtained at a divisor by combining recognition of decomposition
and inertia with pointed reconstruction in the residue fields. -/
structure DivisorMatch (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (U : ValuationSubring A) (d : ℕ) where
  /-- The corresponding prolongation. -/
  W : ValuationSubring B
  /-- The image valuation has rank one. -/
  coatom : IsCoatom W
  /-- Integral coordinates of its value group on the base. -/
  basis : ValueBasis (W.comap (algebraMap L B)) 1
  /-- Residue characteristic zero. -/
  char : CharZero (ResidueField (W.comap (algebraMap L B)))
  /-- Transcendence degree at the image divisor. -/
  degree : letI := char
           Algebra.trdeg ℚ (ResidueField (W.comap (algebraMap L B))) = d
  /-- The decomposition groups agree. -/
  decomp : MatchesDecomposition φ U W
  /-- Inertia is carried into inertia. -/
  inertia : SendsInertia φ U W
  /-- Inertia is also carried back. -/
  reverse : SendsInertia φ.symm W U
  /-- Identification on the residue closures. -/
  e : ResidueField W ≃+* ResidueField U
  /-- Identification on the base residues. -/
  base : ResidueField (W.comap (algebraMap L B)) ≃+* ResidueField (U.comap (algebraMap K A))
  /-- Compatibility with inclusion of the base residues. -/
  commutes : ∀ x, e (algebraMap _ (ResidueField W) x) =
    algebraMap _ (ResidueField U) (base x)
  /-- The prescribed action on residue closures. -/
  action : ∀ g x, e (residueAction L W (decomp.equiv g) x) = residueAction K U g (e x)

variable [CharZero K] [CharZero L] [Algebra.EssFiniteType ℚ K] [Algebra.EssFiniteType ℚ L]
    [IsAlgClosure K A] [IsAlgClosure L B]
    {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {i : Ω →+* A} {j : Ω →+* B}
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {U : ValuationSubring A} {d : ℕ}

/-- The induction hypothesis applies to the quotient of the two decomposition
groups by their inertia groups. -/
theorem Aligned.match_divisor (h : Aligned φ i j) (h₄ : ∀ g : Gal(B/L), Fixes g 4)
    (ih : PointedAt.{u,v,w,z} d) (hK : Algebra.trdeg ℚ K = ↑(d + 1))
    (hL : Algebra.trdeg ℚ L = ↑(d + 1)) {v : Valuation K ℤᵐ⁰}
    (hv : IsHorizontalDivisor v) (he : U.comap (algebraMap K A) = v.valuationSubring) :
    Nonempty (DivisorMatch φ U d) := by
  obtain ⟨W, hw, hd, ⟨b⟩, hcW, hfW, heW⟩ := h.divisor h₄ hv he hK hL
  obtain ⟨hcU, hfU, heU⟩ := hv.restriction he hK
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have := isAlgClosure_residueField K U
  have := isAlgClosure_residueField L W
  have : CharZero (ResidueField U) := charZero_of_injective_algebraMap
    (algebraMap (ResidueField (U.comap (algebraMap K A))) (ResidueField U)).injective
  have : CharZero (ResidueField W) := charZero_of_injective_algebraMap
    (algebraMap (ResidueField (W.comap (algebraMap L B))) (ResidueField W)).injective
  have hi := hd.inertia h
  obtain ⟨e, ⟨⟨τ, hτ⟩, hg⟩, -⟩ :=
    ih _ _ _ _ heU heW (residueTransport K U L W hd.equiv hi)
  refine ⟨⟨W, hw, b, hcW, heW, hd, hd.sendsInertia h, hd.symm.sendsInertia h.symm, e, τ,
    hτ, fun g x ↦ ?_⟩⟩
  rw [← residueTransport_apply K U L W hd.equiv hi, hg, e.apply_symm_apply]

end Nyll.NeukirchUchida.Horizontal
